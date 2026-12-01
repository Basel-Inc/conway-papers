import Lean

/-!
# Audit of one approved constant

`lean --run Audit.lean <module> <constant>` prints one JSON line.

`research approve-target` runs it after the lane build, on the constant it has
just appended to a lemma module: a target `Conway.Targets.<id>` or a shared
definition `Conway.Shared.<id>`. Unless the line says `ok`, the append is undone
and the approval refused.

1. Imports `<module>` from the search path without running any of its code
   (environment extensions are not loaded).
2. Requires the constant to be a definition of that module.
3. Collects the axioms it depends on by walking the declarations under it, and
   allows only `propext`, `Classical.choice` and `Quot.sound`.
4. Scans its type and value for arithmetic on two numeric literals that loses
   its value: `a / b` elaborated in `Nat` or `Int` where `b` does not divide
   `a`, and `a - b` in `Nat` with `a < b`. A binder without a type makes
   `3 / 20` a natural number, which is `0`; one approved target was false for
   exactly this reason.

This is a check on what is approved. It changes nothing about what the proof
checker (`Check.lean`) trusts.
-/

open Lean

def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def jsonLine (status : String) (fields : List (String × Json)) : String :=
  (Json.mkObj (("status", Json.str status) :: fields)).compress

/-- Axioms reachable from `root`, walking constant bodies with an explicit worklist. -/
def collectAxioms (env : Environment) (root : Name) : Except String (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut axioms : NameSet := {}
  while h : 0 < todo.size do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | return .error s!"unknown constant {c}"
    let push (acc : Array Name) (e : Expr) := e.getUsedConstants.foldl (·.push ·) acc
    todo := push todo ci.type
    match ci with
    | .axiomInfo _ => axioms := axioms.insert c
    | .defnInfo v => todo := push todo v.value
    | .thmInfo v => todo := push todo v.value
    | .opaqueInfo v => todo := push todo v.value
    | .inductInfo v => todo := v.ctors.foldl (·.push ·) todo
    | _ => pure ()
  return .ok (axioms.toArray.qsort Name.lt)

/-- The value of a numeric literal, written raw or as `OfNat.ofNat _ n _`. -/
def natLiteral? (e : Expr) : Option Nat :=
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else none

/-- `Nat` and `Int`: the types in which `/` rounds. -/
def roundingType? (type : Expr) : Option String :=
  if type.isConstOf ``Nat then some "Nat" else if type.isConstOf ``Int then some "Int" else none

/-- Arithmetic on two numeric literals that loses its value: `a / b` in `Nat` or `Int`
where `b` does not divide `a` (`3 / 20` is `0`), and `a - b` in `Nat` with `a < b`
(`2 - 5` is `0`). A subterm that occurs several times is visited once. -/
partial def literalTraps (e : Expr) : StateM (Std.HashSet Expr × Array String) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, found) => (seen.insert e, found)
  if e.isAppOfArity ``HDiv.hDiv 6 then
    let args := e.getAppArgs
    if let some type := roundingType? args[0]! then
      match natLiteral? args[4]!, natLiteral? args[5]! with
      | some a, some b =>
        if b == 0 || a % b != 0 then
          modify fun (seen, found) => (seen, found.push s!"{a} / {b} is {a / b} in {type}")
      | _, _ => pure ()
  if e.isAppOfArity ``HSub.hSub 6 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Nat then
      match natLiteral? args[4]!, natLiteral? args[5]! with
      | some a, some b =>
        if a < b then
          modify fun (seen, found) => (seen, found.push s!"{a} - {b} is 0 in Nat")
      | _, _ => pure ()
  match e with
  | .app f a => literalTraps f; literalTraps a
  | .lam _ t b _ => literalTraps t; literalTraps b
  | .forallE _ t b _ => literalTraps t; literalTraps b
  | .letE _ t v b _ => literalTraps t; literalTraps v; literalTraps b
  | .mdata _ b => literalTraps b
  | .proj _ _ b => literalTraps b
  | _ => pure ()

/-- The traps in a constant's type and value. -/
def literalTrapsOf (ci : ConstantInfo) : Array String :=
  let scan : StateM (Std.HashSet Expr × Array String) Unit := do
    literalTraps ci.type
    if let some value := ci.value? then literalTraps value
  (scan.run ({}, #[])).2.2

def audit (moduleName constantName : String) : IO String := do
  let module := moduleName.toName
  let name := constantName.toName
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := module }]
  let (_, s) ← (importModulesCore imports).run
  let env ← finalizeImport s imports {} 0 (leakEnv := true) (loadExts := false)
  let some ci := env.find? name | return jsonLine "refused" [("error", s!"{name} is not defined")]
  let source := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!
  unless source == some module do
    return jsonLine "refused" [("error", s!"{name} is not defined in {module}")]
  unless ci matches .defnInfo _ do
    return jsonLine "refused" [("error", s!"{name} is not a definition")]
  match collectAxioms env name with
  | .error e => return jsonLine "refused" [("error", e)]
  | .ok axioms =>
    let extra := axioms.filter (!allowedAxioms.contains ·)
    let axiomsJson := Json.arr (axioms.map (Json.str ·.toString))
    unless extra.isEmpty do
      return jsonLine "refused" [("error", s!"{name} depends on disallowed axioms {extra.toList}"), ("axioms", axiomsJson)]
    let traps := literalTrapsOf ci
    let trapsJson := Json.arr (traps.map Json.str)
    unless traps.isEmpty do
      return jsonLine "refused" [("error", s!"{name} has arithmetic on numeric literals that loses its value: {", ".intercalate traps.toList}. In Nat and Int `/` rounds down, and in Nat `-` stops at 0. Give the literals their type, as in (3 / 20 : Real), or write the value that is meant"),
        ("axioms", axiomsJson), ("traps", trapsJson)]
    return jsonLine "ok" [("constant", Json.str name.toString), ("axioms", axiomsJson), ("traps", trapsJson)]

def main (args : List String) : IO UInt32 := do
  match args with
  | [moduleName, constantName] =>
    let line ← try audit moduleName constantName
      catch e => pure (jsonLine "refused" [("error", toString e)])
    IO.println line
    return 0
  | _ =>
    IO.eprintln "usage: lean --run Audit.lean <module> <constant>"
    return 2
