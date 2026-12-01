import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 2000000
namespace LemmaBitComposition

abbrev Bank (R : ℕ) := Fin (R + 1) → List Bool
abbrev Configuration (R : ℕ) := (ℕ × Bank R) ⊕ List Bool
abbrev Program (R : ℕ) := List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
  (Fin (R + 1) × ℕ × ℕ × ℕ)))

def transition {R : ℕ} (program : Program R) : Configuration R → Configuration R :=
  fun config => match config with
  | Sum.inr bits => Sum.inr bits
  | Sum.inl (pc, bank) =>
    match (program[pc]?).join with
    | none => Sum.inr (bank 0)
    | some (Sum.inl (i, bit, next)) =>
      Sum.inl (next, Function.update bank i (bit :: bank i))
    | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
      match bank i with
      | [] => Sum.inl (emptyTarget, bank)
      | false :: rest => Sum.inl (zeroTarget, Function.update bank i rest)
      | true :: rest => Sum.inl (oneTarget, Function.update bank i rest)

def initial (R : ℕ) (input : List Bool) : Configuration R :=
  Sum.inl (0, fun i => if i = 0 then input else [])

lemma runs_unfold {R : ℕ} (program : Program R) (input output : List Bool) (n : ℕ) :
    Conway.Shared.convexBitRuns R program input output n ↔
      (transition program)^[n] (initial R input) = Sum.inr output := Iff.rfl

@[simp] lemma transition_halted {R : ℕ} (program : Program R) (output : List Bool) :
    transition program (Sum.inr output) = Sum.inr output := rfl

@[simp] lemma iterate_halted {R : ℕ} (program : Program R) (output : List Bool) (n : ℕ) :
    (transition program)^[n] (Sum.inr output) = Sum.inr output := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply, transition_halted] using ih

lemma runs_mono {R : ℕ} {program : Program R} {input output : List Bool} {n m : ℕ}
    (run : Conway.Shared.convexBitRuns R program input output n) (hnm : n ≤ m) :
    Conway.Shared.convexBitRuns R program input output m := by
  rw [runs_unfold] at run ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm n k, Function.iterate_add_apply, run]
  exact iterate_halted program output k

lemma runs_positive {R : ℕ} {program : Program R} {input output : List Bool} {n : ℕ}
    (run : Conway.Shared.convexBitRuns R program input output n) : 0 < n := by
  cases n with
  | zero => simp only [runs_unfold, Function.iterate_zero_apply, initial, reduceCtorEq] at run
  | succ n => omega

lemma first_halt {R : ℕ} {program : Program R} {input output : List Bool} {n : ℕ}
    (run : Conway.Shared.convexBitRuns R program input output n) :
    ∃ m : ℕ, m ≤ n ∧ Conway.Shared.convexBitRuns R program input output m ∧
      ∀ j : ℕ, j < m → ∃ pc bank,
        (transition program)^[j] (initial R input) = Sum.inl (pc, bank) := by
  classical
  have hex : ∃ m : ℕ, ∃ out : List Bool,
      (transition program)^[m] (initial R input) = Sum.inr out :=
    ⟨n, output, (runs_unfold program input output n).mp run⟩
  let m := Nat.find hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨output, (runs_unfold program input output n).mp run⟩
  obtain ⟨found, hfound⟩ := Nat.find_spec hex
  have hfirst : Conway.Shared.convexBitRuns R program input found m :=
    (runs_unfold program input found m).mpr hfound
  have heq : found = output := by
    have h1 := (runs_unfold program input found n).mp (runs_mono hfirst hmn)
    have h2 := (runs_unfold program input output n).mp run
    exact Sum.inr.inj (h1.symm.trans h2)
  subst found
  refine ⟨m, hmn, hfirst, ?_⟩
  intro j hj
  cases hs : (transition program)^[j] (initial R input) with
  | inl state => exact ⟨state.1, state.2, rfl⟩
  | inr bits => exact False.elim ((Nat.find_min hex hj) ⟨bits, hs⟩)

def firstBank (R₁ R₂ : ℕ) (i : Fin (R₁ + 1)) : Fin (R₁ + R₂ + 2) :=
  ⟨i.val, by omega⟩

def secondBank (R₁ R₂ : ℕ) (i : Fin (R₂ + 1)) : Fin (R₁ + R₂ + 2) :=
  ⟨if i.val = 0 then 0 else R₁ + i.val, by split_ifs <;> omega⟩

def dummyBank (R₁ R₂ : ℕ) : Fin (R₁ + R₂ + 2) := ⟨R₁ + R₂ + 1, by omega⟩

def firstLabel (length pc : ℕ) := if pc < length then pc else length

def bridge (R₁ R₂ length : ℕ) : Option ((Fin (R₁ + R₂ + 2) × Bool × ℕ) ⊕
    (Fin (R₁ + R₂ + 2) × ℕ × ℕ × ℕ)) :=
  some (Sum.inr (dummyBank R₁ R₂, length + 1, length + 1, length + 1))

def liftFirst (R₁ R₂ length : ℕ) : Option ((Fin (R₁ + 1) × Bool × ℕ) ⊕
    (Fin (R₁ + 1) × ℕ × ℕ × ℕ)) →
    Option ((Fin (R₁ + R₂ + 2) × Bool × ℕ) ⊕
      (Fin (R₁ + R₂ + 2) × ℕ × ℕ × ℕ)) := fun op => match op with
  | none => bridge R₁ R₂ length
  | some (Sum.inl (i, bit, next)) =>
    some (Sum.inl (firstBank R₁ R₂ i, bit, firstLabel length next))
  | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
    some (Sum.inr (firstBank R₁ R₂ i, firstLabel length emptyTarget,
      firstLabel length zeroTarget, firstLabel length oneTarget))

def liftSecond (R₁ R₂ offset : ℕ) : Option ((Fin (R₂ + 1) × Bool × ℕ) ⊕
    (Fin (R₂ + 1) × ℕ × ℕ × ℕ)) →
    Option ((Fin (R₁ + R₂ + 2) × Bool × ℕ) ⊕
      (Fin (R₁ + R₂ + 2) × ℕ × ℕ × ℕ)) := fun op => match op with
  | none => none
  | some (Sum.inl (i, bit, next)) => some (Sum.inl (secondBank R₁ R₂ i, bit, offset + next))
  | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
    some (Sum.inr (secondBank R₁ R₂ i, offset + emptyTarget, offset + zeroTarget, offset + oneTarget))

def compose {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) : Program (R₁ + R₂ + 1) :=
  P₁.map (liftFirst R₁ R₂ P₁.length) ++ [bridge R₁ R₂ P₁.length] ++
    P₂.map (liftSecond R₁ R₂ (P₁.length + 1))

lemma compose_length {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) :
    (compose P₁ P₂).length ≤ P₁.length + P₂.length + 1 := by
  simp only [compose, List.length_append, List.length_map, List.length_singleton]
  omega

lemma first_ne_dummy (R₁ R₂ : ℕ) (i : Fin (R₁ + 1)) :
    firstBank R₁ R₂ i ≠ dummyBank R₁ R₂ := by
  intro h; have := congrArg Fin.val h; dsimp [firstBank, dummyBank] at this; omega

lemma second_ne_dummy (R₁ R₂ : ℕ) (i : Fin (R₂ + 1)) :
    secondBank R₁ R₂ i ≠ dummyBank R₁ R₂ := by
  intro h; have := congrArg Fin.val h
  dsimp [secondBank, dummyBank] at this
  split_ifs at this <;> omega

lemma firstBank_injective (R₁ R₂ : ℕ) : Function.Injective (firstBank R₁ R₂) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin (R₁ + R₂ + 2) => x.val) h
  simpa only [firstBank] using hv

lemma secondBank_injective (R₁ R₂ : ℕ) : Function.Injective (secondBank R₁ R₂) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp [secondBank] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

lemma first_second_disjoint (R₁ R₂ : ℕ) (i : Fin (R₁ + 1))
    (j : Fin (R₂ + 1)) (hj : j ≠ 0) : firstBank R₁ R₂ i ≠ secondBank R₁ R₂ j := by
  intro h
  have hv := congrArg Fin.val h
  have hjval : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
  dsimp [firstBank, secondBank] at hv
  simp only [if_neg hjval] at hv
  omega

def phaseOneBank (R₁ R₂ : ℕ) (bank : Bank R₁) : Bank (R₁ + R₂ + 1) :=
  fun i => if h : i.val < R₁ + 1 then bank ⟨i.val, h⟩ else []

lemma phaseOne_first (R₁ R₂ : ℕ) (bank : Bank R₁) (i : Fin (R₁ + 1)) :
    phaseOneBank R₁ R₂ bank (firstBank R₁ R₂ i) = bank i := by
  simp [phaseOneBank, firstBank, i.isLt]

lemma phaseOne_second (R₁ R₂ : ℕ) (bank : Bank R₁) (j : Fin (R₂ + 1))
    (hj : j ≠ 0) : phaseOneBank R₁ R₂ bank (secondBank R₁ R₂ j) = [] := by
  have hjval : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
  have hb : ¬R₁ + j.val < R₁ + 1 := by omega
  simp [phaseOneBank, secondBank, hjval, hb]

lemma phaseOne_dummy (R₁ R₂ : ℕ) (bank : Bank R₁) :
    phaseOneBank R₁ R₂ bank (dummyBank R₁ R₂) = [] := by
  have hb : ¬R₁ + R₂ + 1 < R₁ + 1 := by omega
  simp [phaseOneBank, dummyBank, hb]

lemma phaseOne_update (R₁ R₂ : ℕ) (bank : Bank R₁) (i : Fin (R₁ + 1))
    (bits : List Bool) :
    phaseOneBank R₁ R₂ (Function.update bank i bits) =
      Function.update (phaseOneBank R₁ R₂ bank) (firstBank R₁ R₂ i) bits := by
  funext j
  by_cases hj : j = firstBank R₁ R₂ i
  · subst j
    simp [phaseOne_first]
  · rw [Function.update_of_ne hj]
    by_cases hv : j.val < R₁ + 1
    · have hne : (⟨j.val, hv⟩ : Fin (R₁ + 1)) ≠ i := by
        intro h
        apply hj
        apply Fin.ext
        have hh := congrArg (fun x : Fin (R₁ + 1) => x.val) h
        simpa only [firstBank] using hh
      simp [phaseOneBank, hv, hne]
    · simp [phaseOneBank, hv]

lemma fetch_first {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) (pc : ℕ) :
    ((compose P₁ P₂)[firstLabel P₁.length pc]?).join =
      liftFirst R₁ R₂ P₁.length ((P₁[pc]?).join) := by
  by_cases hp : pc < P₁.length
  · have ha : pc < (P₁.map (liftFirst R₁ R₂ P₁.length) ++ [bridge R₁ R₂ P₁.length]).length := by simp; omega
    have hb : pc < (P₁.map (liftFirst R₁ R₂ P₁.length)).length := by simpa using hp
    simp only [firstLabel, if_pos hp, compose]
    rw [List.getElem?_append_left ha, List.getElem?_append_left hb,
      List.getElem?_map, List.getElem?_eq_getElem hp]
    rfl
  · have hnone : P₁[pc]? = none := List.getElem?_eq_none (by omega)
    simp [firstLabel, hp, compose, List.getElem?_append, hnone, liftFirst]

lemma fetch_second {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) (pc : ℕ) :
    ((compose P₁ P₂)[P₁.length + 1 + pc]?).join =
      liftSecond R₁ R₂ (P₁.length + 1) ((P₂[pc]?).join) := by
  have ha : (P₁.map (liftFirst R₁ R₂ P₁.length) ++ [bridge R₁ R₂ P₁.length]).length ≤
      P₁.length + 1 + pc := by simp
  simp only [compose, List.getElem?_append_right ha, List.length_append,
    List.length_map, List.length_singleton, Nat.add_sub_cancel_left, List.getElem?_map]
  cases ho : P₂[pc]? with
  | none => rfl
  | some op => cases op <;> rfl

lemma first_step {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) (pc : ℕ) (bank : Bank R₁) :
    transition (compose P₁ P₂)
      (Sum.inl (firstLabel P₁.length pc, phaseOneBank R₁ R₂ bank)) =
      match transition P₁ (Sum.inl (pc, bank)) with
      | Sum.inl (next, bank') => Sum.inl (firstLabel P₁.length next, phaseOneBank R₁ R₂ bank')
      | Sum.inr _ => Sum.inl (P₁.length + 1, phaseOneBank R₁ R₂ bank) := by
  simp only [transition, fetch_first]
  cases ho : (P₁[pc]?).join with
  | none => simp [liftFirst, bridge, phaseOne_dummy]
  | some op =>
    cases op with
    | inl push =>
      rcases push with ⟨i, bit, next⟩
      simp [liftFirst, phaseOne_first, phaseOne_update]
    | inr pop =>
      rcases pop with ⟨i, e, z, o⟩
      cases hs : bank i with
      | nil => simp [liftFirst, phaseOne_first, hs]
      | cons bit rest => cases bit <;> simp [liftFirst, phaseOne_first, hs, phaseOne_update]

def SecondRel (R₁ R₂ offset : ℕ) : Configuration R₂ → Configuration (R₁ + R₂ + 1) → Prop :=
  fun source target => match source with
  | Sum.inr output => target = Sum.inr output
  | Sum.inl (pc, bank) => ∃ global, target = Sum.inl (offset + pc, global) ∧
      ∀ i : Fin (R₂ + 1), global (secondBank R₁ R₂ i) = bank i

lemma secondRead_update (R₁ R₂ : ℕ) (global : Bank (R₁ + R₂ + 1)) (bank : Bank R₂)
    (hread : ∀ i, global (secondBank R₁ R₂ i) = bank i) (i : Fin (R₂ + 1)) (bits : List Bool) :
    ∀ j, (Function.update global (secondBank R₁ R₂ i) bits) (secondBank R₁ R₂ j) =
      (Function.update bank i bits) j := by
  intro j
  by_cases hj : j = i
  · subst j; simp
  · have hji : secondBank R₁ R₂ j ≠ secondBank R₁ R₂ i :=
      fun h => hj (secondBank_injective R₁ R₂ h)
    simp [Function.update_of_ne hj, Function.update_of_ne hji, hread]

lemma second_step {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂)
    (source : Configuration R₂) (target : Configuration (R₁ + R₂ + 1))
    (h : SecondRel R₁ R₂ (P₁.length + 1) source target) :
    SecondRel R₁ R₂ (P₁.length + 1) (transition P₂ source)
      (transition (compose P₁ P₂) target) := by
  cases source with
  | inr output =>
    change target = Sum.inr output at h
    subst target
    rfl
  | inl state =>
    rcases state with ⟨pc, bank⟩
    rcases h with ⟨global, rfl, hread⟩
    simp only [transition, fetch_second]
    cases ho : (P₂[pc]?).join with
    | none =>
      have hzero : global 0 = bank 0 := by simpa [secondBank] using hread 0
      simpa [SecondRel, liftSecond] using congrArg (Sum.inr : List Bool → Configuration (R₁ + R₂ + 1)) hzero
    | some op =>
      cases op with
      | inl push =>
        rcases push with ⟨i, bit, next⟩
        simp only [liftSecond, hread]
        exact ⟨_, rfl, secondRead_update R₁ R₂ global bank hread i (bit :: bank i)⟩
      | inr pop =>
        rcases pop with ⟨i, e, z, o⟩
        simp only [liftSecond, hread]
        cases hs : bank i with
        | nil => exact ⟨global, rfl, hread⟩
        | cons bit rest =>
          cases bit <;> exact ⟨_, rfl, secondRead_update R₁ R₂ global bank hread i rest⟩

lemma second_iterate {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂)
    (source : Configuration R₂) (target : Configuration (R₁ + R₂ + 1))
    (h : SecondRel R₁ R₂ (P₁.length + 1) source target) (n : ℕ) :
    SecondRel R₁ R₂ (P₁.length + 1)
      ((transition P₂)^[n] source) ((transition (compose P₁ P₂))^[n] target) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact second_step P₁ P₂ _ _ ih

def FirstRel (R₁ R₂ length : ℕ) : Configuration R₁ → Configuration (R₁ + R₂ + 1) → Prop :=
  fun source target => match source with
  | Sum.inl (pc, bank) => target = Sum.inl (firstLabel length pc, phaseOneBank R₁ R₂ bank)
  | Sum.inr output => ∃ bank : Bank R₁, output = bank 0 ∧
      target = Sum.inl (length + 1, phaseOneBank R₁ R₂ bank)

lemma halt_value {R : ℕ} (P : Program R) (pc : ℕ) (bank : Bank R) (output : List Bool)
    (h : transition P (Sum.inl (pc, bank)) = Sum.inr output) : output = bank 0 := by
  simp only [transition] at h
  cases ho : (P[pc]?).join with
  | none => simpa [ho] using h.symm
  | some op =>
    cases op with
    | inl push => simp [ho] at h
    | inr pop =>
      rcases pop with ⟨i, e, z, o⟩
      cases hs : bank i with
      | nil => simp [ho, hs] at h
      | cons bit rest => cases bit <;> simp [ho, hs] at h

lemma first_relation_step {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂)
    (pc : ℕ) (bank : Bank R₁) (target : Configuration (R₁ + R₂ + 1))
    (h : FirstRel R₁ R₂ P₁.length (Sum.inl (pc, bank)) target) :
    FirstRel R₁ R₂ P₁.length (transition P₁ (Sum.inl (pc, bank)))
      (transition (compose P₁ P₂) target) := by
  change target = Sum.inl (firstLabel P₁.length pc, phaseOneBank R₁ R₂ bank) at h
  subst target
  rw [first_step]
  cases hs : transition P₁ (Sum.inl (pc, bank)) with
  | inl state => rfl
  | inr output => exact ⟨bank, halt_value P₁ pc bank output hs, rfl⟩

lemma phaseOne_initial_bank (R₁ R₂ : ℕ) (input : List Bool) :
    phaseOneBank R₁ R₂ (fun i => if i = 0 then input else []) =
      (fun i : Fin (R₁ + R₂ + 2) => if i = 0 then input else []) := by
  funext i
  by_cases hi : i = 0
  · subst i; simp [phaseOneBank]
  · by_cases hv : i.val < R₁ + 1
    · have hzero : (⟨i.val, hv⟩ : Fin (R₁ + 1)) ≠ 0 := by
        intro h
        apply hi
        apply Fin.ext
        exact congrArg (fun x : Fin (R₁ + 1) => x.val) h
      simp [phaseOneBank, hv, hzero, hi]
    · simp [phaseOneBank, hv, hi]

lemma first_initial {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂) (input : List Bool) :
    FirstRel R₁ R₂ P₁.length (initial R₁ input) (initial (R₁ + R₂ + 1) input) := by
  change Sum.inl (0, fun i => if i = 0 then input else []) =
    Sum.inl (firstLabel P₁.length 0, phaseOneBank R₁ R₂ (fun i => if i = 0 then input else []))
  have hl : firstLabel P₁.length 0 = 0 := by unfold firstLabel; split_ifs <;> omega
  rw [hl, phaseOne_initial_bank]

lemma first_prefix {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂)
    (input : List Bool) (m : ℕ)
    (hbefore : ∀ j : ℕ, j < m → ∃ pc bank,
      (transition P₁)^[j] (initial R₁ input) = Sum.inl (pc, bank)) :
    FirstRel R₁ R₂ P₁.length ((transition P₁)^[m] (initial R₁ input))
      ((transition (compose P₁ P₂))^[m] (initial (R₁ + R₂ + 1) input)) := by
  have h : ∀ n : ℕ, n ≤ m →
      FirstRel R₁ R₂ P₁.length ((transition P₁)^[n] (initial R₁ input))
        ((transition (compose P₁ P₂))^[n] (initial (R₁ + R₂ + 1) input)) := by
    intro n
    induction n with
    | zero => intro _; exact first_initial P₁ P₂ input
    | succ n ih =>
      intro hn
      obtain ⟨pc, bank, hs⟩ := hbefore n (by omega)
      have hh := ih (by omega)
      have hnext := first_relation_step P₁ P₂ pc bank _ (by simpa only [hs] using hh)
      simpa only [Function.iterate_succ_apply', hs] using hnext
  exact h m le_rfl

lemma first_to_second {R₁ R₂ : ℕ} (P₁ : Program R₁) (P₂ : Program R₂)
    (bank : Bank R₁) (middle : List Bool) (hmiddle : middle = bank 0) :
    SecondRel R₁ R₂ (P₁.length + 1) (initial R₂ middle)
      (Sum.inl (P₁.length + 1, phaseOneBank R₁ R₂ bank)) := by
  refine ⟨_, rfl, ?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    simp [secondBank, phaseOneBank, hmiddle]
  · simpa only [if_neg hi] using phaseOne_second R₁ R₂ bank i hi

#print axioms first_prefix
#print axioms first_to_second
#print axioms second_step
#print axioms second_iterate
#print axioms first_relation_step
#print axioms fetch_first
#print axioms fetch_second
#print axioms first_step
#print axioms runs_mono
#print axioms first_halt
#print axioms compose_length
#print axioms phaseOne_second
#print axioms phaseOne_update

end LemmaBitComposition

open LemmaBitComposition

theorem Conway.Proofs.convexBitProgramComposition : Conway.Targets.convexBitProgramComposition := by
  intro R₁ R₂ P₁ P₂
  refine ⟨compose P₁ P₂, compose_length P₁ P₂, ?_⟩
  intro input middle output s₁ s₂ h₁ h₂
  obtain ⟨m, hm, hfirst, hbefore⟩ := first_halt h₁
  have prefixRel := first_prefix P₁ P₂ input m hbefore
  rw [(runs_unfold P₁ input middle m).mp hfirst] at prefixRel
  rcases prefixRel with ⟨bank, hmiddle, hcombined⟩
  have entry := first_to_second P₁ P₂ bank middle hmiddle
  rw [← hcombined] at entry
  have ending := second_iterate P₁ P₂ _ _ entry s₂
  rw [(runs_unfold P₂ middle output s₂).mp h₂] at ending
  change (transition (compose P₁ P₂))^[s₂]
    ((transition (compose P₁ P₂))^[m] (initial (R₁ + R₂ + 1) input)) = Sum.inr output at ending
  have run : Conway.Shared.convexBitRuns (R₁ + R₂ + 1) (compose P₁ P₂) input output (m + s₂) := by
    rw [runs_unfold, Nat.add_comm m s₂, Function.iterate_add_apply]
    exact ending
  exact runs_mono run (Nat.add_le_add_right hm s₂)

#print axioms Conway.Proofs.convexBitProgramComposition
