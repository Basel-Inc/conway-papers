import Lean

/-!
# Proof-lane checker

`lean --run Check.lean <Proof.olean> <target id>` prints one JSON line.

1. Reads the submission's module data without running any of its code
   (environment extensions are not loaded).
2. Imports the modules it names from the trusted search path only.
3. Requires `Conway.Targets.<id>` to come from a trusted module: a task's
   fixed targets (`ConwayLane.Targets`, `ConwayLane.Quant.Targets`,
   `ConwayLane.Attn.Targets`, `ConwayLane.Nla.Targets`) or its approved lemma
   targets (`ConwayLane.Lemmas`, `ConwayLane.Quant.Lemmas`,
   `ConwayLane.Attn.Lemmas`, `ConwayLane.Nla.Lemmas`, and
   `ConwayLane.NlaV.Lemmas`, the Conway V module, which imports the one
   before it, and `ConwayLane.Sheaf.Lemmas`, the Sheafmannian campaign's
   module, which imports definitions only, and `ConwayLane.Deletion.Lemmas`,
   the deletion-channel campaign's module, and `ConwayLane.DoubleCopy.Lemmas`,
   the double-copy campaign's, which import Mathlib only).
4. Replays every constant of the submission through the kernel, so a forged
   `.olean` cannot smuggle in unchecked declarations.
5. Requires `Conway.Proofs.<id>` to be a theorem whose type is the target
   constant, or `A1 → … → Ak → target` where every `Ai` is the constant of
   another trusted target (as in step 3) and no arrow is dependent. The
   second form is a conditional proof: the verdict is `conditional_proof`
   and lists the targets it cites, and the harness counts the target as
   verified only once every cited target has a verified proof of its own.
   A hypothesis that is anything else, such as a declaration of the
   submission, is rejected.
6. Collects the axioms it depends on by walking the replayed declarations
   (not the axiom data stored in the `.olean`), and allows only `propext`,
   `Classical.choice` and `Quot.sound`.
7. Reports a fingerprint of the statement of the target and of each cited
   target, so the harness can tell whether the statement one proof assumed
   is the statement another proof established.
-/

open Lean

def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def trustedModules : Array Name :=
  #[`ConwayLane.Targets, `ConwayLane.Lemmas, `ConwayLane.Quant.Targets, `ConwayLane.Quant.Lemmas,
    `ConwayLane.Attn.Targets, `ConwayLane.Attn.Lemmas, `ConwayLane.Nla.Targets, `ConwayLane.Nla.Lemmas,
    `ConwayLane.NlaV.Lemmas, `ConwayLane.Sheaf.Lemmas, `ConwayLane.Deletion.Lemmas,
    `ConwayLane.DoubleCopy.Lemmas]

def jsonLine (status : String) (fields : List (String × Json)) : String :=
  (Json.mkObj (("status", Json.str status) :: fields)).compress

/-- Axioms reachable from `root`, walking constant bodies with an explicit worklist. -/
def collectAxioms (env : Kernel.Environment) (root : Name) : Except String (Array Name) := Id.run do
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

/-- The module an imported constant is defined in. -/
def moduleOf? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!

/-- `none` when `name` is a target of a trusted module: an imported definition
of type `Prop`. Otherwise the reason it is not. A declaration of the submission
is never imported, so it can never pass. -/
def notTrusted (env : Environment) (name : Name) : Option String :=
  match env.find? name, moduleOf? env name with
  | none, _ => some s!"the submission does not import the target {name}"
  | _, none => some s!"{name} is not an imported constant"
  | some ci, some source =>
    if !trustedModules.contains source then some s!"{name} comes from {source}, not a trusted target module"
    else if !(ci matches .defnInfo _) then some s!"{name} is not a definition"
    else if !(ci.levelParams.isEmpty && ci.type == .sort .zero) then some s!"{name} is not a proposition"
    else none

/-- The id of `Conway.Targets.<id>`. -/
def targetId? (name : Name) : Option String :=
  match name with
  | .str namespaceName id => if namespaceName == `Conway.Targets then some id else none
  | _ => none

/-- Splits `A1 → … → Ak → B` into the `Ai` and `B`, peeling non-dependent arrows only. -/
partial def arrows (type : Expr) (hypotheses : Array Expr := #[]) : Array Expr × Expr :=
  match type with
  | .forallE _ domain body _ =>
    if body.hasLooseBVars then (hypotheses, type) else arrows body (hypotheses.push domain)
  | _ => (hypotheses, type)

/-- The expressions that fix what a constant means. A theorem's proof does not. -/
def meaning : ConstantInfo → Array Expr
  | .defnInfo v => #[v.type, v.value]
  | .opaqueInfo v => #[v.type, v.value]
  | ci => #[ci.type]

/-- A fingerprint of a trusted target's statement: its definition and, through
it, every definition of the lane (a `ConwayLane` module) it depends on. It
changes when the target's statement or a lane definition under it is edited,
and not when other targets are added. It identifies a statement between two
checks; it is not a cryptographic hash. -/
def statementFingerprint (env : Environment) (target : Name) : String := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[target]
  while h : 0 < todo.size do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    let some source := moduleOf? env c | continue
    unless (`ConwayLane).isPrefixOf source do continue
    let some ci := env.find? c | continue
    seen := seen.insert c
    for e in meaning ci do
      todo := e.getUsedConstants.foldl (·.push ·) todo
    if let .inductInfo v := ci then
      todo := v.ctors.foldl (·.push ·) todo
  let mut fingerprint : UInt64 := 1469598103934665603
  for c in seen.toArray.qsort Name.lt do
    let some ci := env.find? c | continue
    fingerprint := mixHash fingerprint (hash c)
    for e in meaning ci do
      fingerprint := mixHash fingerprint e.hash
  return toString fingerprint.toNat

def check (oleanPath : System.FilePath) (id : String) : IO String := do
  let target := Name.mkStr `Conway.Targets id
  let proof := Name.mkStr `Conway.Proofs id
  initSearchPath (← findSysroot)
  let (mod, _region) ← readModuleData oleanPath
  let imports := mod.imports
  let (_, s) ← (importModulesCore imports).run
  let env ← finalizeImport s imports {} 0 (leakEnv := true) (loadExts := false)
  if let some reason := notTrusted env target then
    return jsonLine "rejected" [("error", reason)]
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in mod.constNames, ci in mod.constants do
    newConstants := newConstants.insert name ci
  let kenv ← try env.toKernelEnv.replay newConstants
    catch e => return jsonLine "rejected" [("error", s!"kernel replay failed: {e}")]
  let some ci := kenv.find? proof | return jsonLine "rejected" [("error", s!"no theorem {proof}")]
  unless ci matches .thmInfo _ do
    return jsonLine "rejected" [("error", s!"{proof} is not a theorem")]
  let (hypotheses, conclusion) := arrows ci.type
  unless ci.levelParams.isEmpty && conclusion == mkConst target do
    return jsonLine "rejected" [("error", s!"{proof} does not have type {target}, nor A1 -> ... -> Ak -> {target} for other trusted targets Ai")]
  -- A conditional proof may assume trusted targets only. They are looked up
  -- among the imports (`env`), never among the submission's own declarations.
  let mut cited : Array Name := #[]
  for hypothesis in hypotheses do
    let .const name [] := hypothesis
      | return jsonLine "rejected" [("error", s!"a hypothesis of {proof} is not the constant of a trusted target")]
    if name == target then
      return jsonLine "rejected" [("error", s!"{proof} assumes its own target {target}")]
    if (targetId? name).isNone then
      return jsonLine "rejected" [("error", s!"the hypothesis {name} of {proof} is not a target (Conway.Targets.<id>)")]
    if let some reason := notTrusted env name then
      return jsonLine "rejected" [("error", s!"a hypothesis of {proof} is not a trusted target: {reason}")]
    unless cited.contains name do
      cited := cited.push name
  match collectAxioms kenv proof with
  | .error e => return jsonLine "rejected" [("error", e)]
  | .ok axioms =>
    let extra := axioms.filter (!allowedAxioms.contains ·)
    let axiomsJson := Json.arr (axioms.map (Json.str ·.toString))
    unless extra.isEmpty do
      return jsonLine "rejected" [("error", s!"uses disallowed axioms {extra.toList}"), ("axioms", axiomsJson)]
    let fields : List (String × Json) := [("target", Json.str target.toString), ("theorem", Json.str proof.toString),
      ("statement", Json.str (statementFingerprint env target)),
      ("axioms", axiomsJson), ("constants", Json.num newConstants.size),
      ("imports", Json.arr (imports.map (Json.str ·.module.toString)))]
    if cited.isEmpty then
      return jsonLine "verified_proof" fields
    let cites := cited.map fun name => Json.mkObj
      [("id", Json.str ((targetId? name).getD name.toString)), ("statement", Json.str (statementFingerprint env name))]
    return jsonLine "conditional_proof" (fields ++ [("cites", Json.arr cites)])

def main (args : List String) : IO UInt32 := do
  match args with
  | [oleanPath, id] =>
    let line ← try check oleanPath id
      catch e => pure (jsonLine "rejected" [("error", toString e)])
    IO.println line
    return 0
  | _ =>
    IO.eprintln "usage: lean --run Check.lean <Proof.olean> <target id>"
    return 2
