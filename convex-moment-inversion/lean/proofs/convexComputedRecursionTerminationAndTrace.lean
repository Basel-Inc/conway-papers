import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 3000000
open scoped BigOperators

namespace LemmaChosenRecursion

variable {State Output Query Transaction : Type}

def loop (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (initial : State) :
    Option (Output × List State × List Query × List Transaction) :=
  Nat.rec (motive := fun _ => State → Option
      (Output × List State × List Query × List Transaction))
    (fun _ => none)
    (fun _ previous state =>
      let stage := step state
      match stage.1 with
      | Sum.inr terminal => some (terminal,[state],[stage.2.1],stage.2.2)
      | Sum.inl next =>
        match previous next with
        | none => none
        | some result => some (result.1,state :: result.2.1,
            stage.2.1 :: result.2.2.1,stage.2.2 ++ result.2.2.2))
    fuel initial

@[simp] lemma loop_zero (step : State → (State ⊕ Output) × Query × List Transaction)
    (state : State) : loop step 0 state = none := rfl

lemma loop_succ (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (state : State) :
    loop step (fuel+1) state =
      match (step state).1 with
      | Sum.inr terminal => some (terminal,[state],[(step state).2.1],(step state).2.2)
      | Sum.inl next =>
        match loop step fuel next with
        | none => none
        | some result => some (result.1,state :: result.2.1,
            (step state).2.1 :: result.2.2.1,(step state).2.2 ++ result.2.2.2) := rfl

lemma failure_prefix (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (initial : State) (hf : loop step fuel initial = none) :
    ∃ states : Fin (fuel+1) → State,
      states 0 = initial ∧
      ∀ i : Fin fuel, (step (states i.castSucc)).1 = Sum.inl (states i.succ) := by
  induction fuel generalizing initial with
  | zero =>
    exact ⟨fun _ => initial,rfl,fun i => Fin.elim0 i⟩
  | succ fuel ih =>
    cases hs : (step initial).1 with
    | inr terminal => simp only [loop_succ,hs] at hf; contradiction
    | inl next =>
      have hprev : loop step fuel next = none := by
        cases hp : loop step fuel next with
        | none => rfl
        | some result => simp only [loop_succ,hs,hp] at hf; contradiction
      obtain ⟨states,hzero,hsteps⟩ := ih next hprev
      refine ⟨Fin.cons initial states,rfl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hzero] using hs
      · simpa using hsteps j

lemma successful_execution
    (step : State → (State ⊕ Output) × Query × List Transaction)
    (bound : ℕ) (hbound : ∀ state, (step state).2.2.length ≤ bound)
    (fuel : ℕ) (initial : State) (hn : loop step fuel initial ≠ none) :
    ∃ (T : ℕ) (states : Fin (T+1) → State) (queries : Fin (T+1) → Query)
        (terminal : Output) (transactions : List Transaction),
      loop step fuel initial = some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
      T < fuel ∧ states 0 = initial ∧
      (∀ i : Fin T, (step (states i.castSucc)).1 = Sum.inl (states i.succ)) ∧
      (step (states (Fin.last T))).1 = Sum.inr terminal ∧
      (∀ i, (step (states i)).2.1 = queries i) ∧
      transactions.length ≤ fuel*bound ∧
      transactions = (List.ofFn (fun i => (step (states i)).2.2)).flatten := by
  induction fuel generalizing initial with
  | zero => exact False.elim (hn rfl)
  | succ fuel ih =>
    cases hs : (step initial).1 with
    | inr terminal =>
      refine ⟨0,(fun _ => initial),(fun _ => (step initial).2.1),terminal,
        (step initial).2.2,?_,by omega,rfl,(fun i => Fin.elim0 i),hs,(fun _ => rfl),?_,?_⟩
      · rw [loop_succ,hs]
        simp
      · exact (hbound initial).trans (by nlinarith)
      · simp
    | inl next =>
      have hprev : loop step fuel next ≠ none := by
        intro hp
        apply hn
        simp only [loop_succ,hs,hp]
      obtain ⟨T,states,queries,terminal,transactions,hcall,hT,hzero,hsteps,hterminal,hqueries,htx,htxEq⟩ :=
        ih next hprev
      refine ⟨T+1,Fin.cons initial states,Fin.cons (step initial).2.1 queries,terminal,
        (step initial).2.2 ++ transactions,?_,by omega,rfl,?_,?_,?_,?_,?_⟩
      · simp only [loop_succ,hs,hcall,List.ofFn_cons]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hzero] using hs
        · simpa using hsteps j
      · simpa using hterminal
      · intro i
        refine Fin.cases rfl (fun j => ?_) i
        simpa using hqueries j
      · rw [List.length_append]
        calc
          _ ≤ bound+fuel*bound := Nat.add_le_add (hbound initial) htx
          _ = (fuel+1)*bound := by ring
      · have heq : (fun i : Fin (T+2) => (step ((Fin.cons initial states : Fin (T+2) → State) i)).2.2) =
            Fin.cons (step initial).2.2 (fun i => (step (states i)).2.2) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          rfl
        rw [heq,List.ofFn_cons,List.flatten_cons,← htxEq]

#print axioms failure_prefix
#print axioms successful_execution

abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
  Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ

lemma concrete_loop (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (fuel : ℕ) (state : Finset (Fin N) × (Fin d → ℚ)) :
    loop (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E) fuel state =
      Conway.Shared.convexComputedRecursionData N d S p v lambda I O E fuel state := by
  simp (config := { zetaHave := true }) only [loop,Conway.Shared.convexComputedRecursionData]
  let St := Finset (Fin N) × (Fin d → ℚ)
  let Res := (Fin d → ℚ) × List St × List (List (List Bool)) ×
    List (Fin 3 × (List Bool × List Bool × ℕ))
  apply congrArg (fun update : ℕ → (St → Option Res) → St → Option Res =>
    Nat.rec (motive := fun _ => St → Option Res) (fun _ => none) update fuel state)
  funext n previous state
  cases hs : (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).1 with
  | inr terminal => rfl
  | inl next =>
    dsimp only
    cases previous next <;> rfl

#print axioms concrete_loop

end LemmaChosenRecursion

theorem Conway.Proofs.convexComputedRecursionTerminationAndTrace
    (prefixContract : Conway.Targets.convexRecursivePrefixInvariants)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount) :
    Conway.Targets.convexComputedRecursionTerminationAndTrace := by
  intro N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero hI hO hE
  let objectiveOracle := fun n q precision h weights shift => (O n q precision h weights shift).1
  let probabilityOracle := fun n q precision h weights shift z => (E n q precision h weights shift z).2.2.1
  let Step := Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
  let stage := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E
  let initial : Finset (Fin N) × (Fin d → ℚ) := (∅,0)
  have hstage := stages N d S p v lambda I O E hS hNpos hN hd hlambda hzero hI hO hE
  have hs (state : Finset (Fin N) × (Fin d → ℚ)) :
      Step state (stage state).2.1 (stage state).1 := (hstage state).1
  have hcount (state : Finset (Fin N) × (Fin d → ℚ)) :
      (stage state).2.2.length ≤ 3*N+2*d+6 := (hstage state).2.1
  have hnot : LemmaChosenRecursion.loop stage (d+1) initial ≠ none := by
    intro hfail
    obtain ⟨states,hstart,hsteps⟩ := LemmaChosenRecursion.failure_prefix stage (d+1) initial hfail
    let queries : Fin (d+1) → List (List Bool) := fun i => (stage (states i.castSucc)).2.1
    have hrel (i : Fin (d+1)) : Step (states i.castSucc) (queries i) (Sum.inl (states i.succ)) := by
      have hh := hs (states i.castSucc)
      rw [hsteps i] at hh
      exact hh
    have hh := prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQ hQb ha hv hlambda hlambdaBounds hzero hO hE
      (d+1) states queries hstart hrel
    have hbad : d+1 ≤ d := hh.1
    omega
  obtain ⟨T,states,queries,terminal,transactions,hcall,hT,hstart,hsteps,hterminal,hqueries,htx,htxEq⟩ :=
    LemmaChosenRecursion.successful_execution stage (3*N+2*d+6) hcount (d+1) initial hnot
  refine ⟨T,states,queries,terminal,transactions,?_,by omega,hstart,?_,?_,htx⟩
  · rw [← LemmaChosenRecursion.concrete_loop N d S p v lambda I O E]
    exact hcall
  · intro i
    have hh := hs (states i.castSucc)
    rw [hsteps i,hqueries i.castSucc] at hh
    exact hh
  · have hh := hs (states (Fin.last T))
    rw [hterminal,hqueries (Fin.last T)] at hh
    exact hh

#print axioms Conway.Proofs.convexComputedRecursionTerminationAndTrace
