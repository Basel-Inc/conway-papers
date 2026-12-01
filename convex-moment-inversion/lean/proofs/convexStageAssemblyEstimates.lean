import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 2000000
open scoped BigOperators
namespace LemmaStage

def Clause01 : Prop :=
(∀ (T d : ℕ) (epsilon : ℝ)
      (root : Fin (T + 1) → EuclideanSpace ℝ (Fin d))
      (increment : Fin T → EuclideanSpace ℝ (Fin d))
      (terminal : EuclideanSpace ℝ (Fin d)),
    0 < d → T ≤ d → 0 ≤ epsilon →
    (∀ i : Fin T,
      ‖root i.castSucc - (increment i + root i.succ)‖ ≤
        epsilon / (8 * (d : ℝ))) →
    ‖terminal - root (Fin.last T)‖ ≤ epsilon / (8 * (d : ℝ)) →
    ‖(Finset.sum Finset.univ increment + terminal) - root 0‖ ≤ epsilon / 4)

def Clause02 : Prop :=
(∀ (S d q F Dk D₀ D₁ : ℕ)
      (k : Fin d → Fin q → ℤ)
      (p₀ p₁ : Matrix (Fin d) (Fin d) ℤ) (z : Fin q → ℤ),
    2 ≤ S → d ≤ S → q ≤ S →
    0 < Dk → 0 < D₀ → 0 < D₁ →
    Dk ≤ 2 ^ (4 * S ^ 2) → D₀ ≤ 2 ^ (8 * S ^ 2) → D₁ ≤ 2 ^ (8 * S ^ 2) →
    let increment : Fin d → ℚ := fun i =>
      Finset.sum Finset.univ (fun j : Fin d =>
        (((p₀ i j : ℚ) / (D₀ : ℚ)) - ((p₁ i j : ℚ) / (D₁ : ℚ))) *
          Finset.sum Finset.univ (fun l : Fin q =>
            ((k j l : ℚ) / (Dk : ℚ)) * ((z l : ℚ) / (2 : ℚ) ^ F)))
    ∃ (E : ℕ) (n : Fin d → ℤ),
      0 < E ∧ E ≤ 2 ^ (20 * S ^ 2) ∧
      ∀ i : Fin d, increment i = (n i : ℚ) / ((2 ^ F * E : ℕ) : ℚ))

def Clause03 : Prop :=
(∀ S : ℕ, 2 ≤ S →
    1000 * S ^ 3 + 100 * S ^ 2 + 10 * S + 10 ≤ 1000 * (S + 1) ^ 4)

lemma endpointAccuracy : Clause01 := by
  classical
  intro T d epsilon root increment terminal hd hTd he hstep hterminal
  let gap : Fin T → EuclideanSpace ℝ (Fin d) :=
    fun i => increment i + root i.succ - root i.castSucc
  have htel : (∑ i : Fin T, root i.castSucc) + root (Fin.last T) =
      root 0 + ∑ i : Fin T, root i.succ :=
    (Fin.sum_univ_castSucc root).symm.trans (Fin.sum_univ_succ root)
  have hroot : (∑ i : Fin T, root i.succ) - (∑ i : Fin T, root i.castSucc) =
      root (Fin.last T) - root 0 := by
    calc
      _ = ((root 0 + ∑ i : Fin T, root i.succ) -
          ((∑ i : Fin T, root i.castSucc) + root (Fin.last T))) +
            (root (Fin.last T) - root 0) := by abel
      _ = _ := by rw [htel]; abel
  have hgap : (∑ i : Fin T, gap i) =
      (∑ i : Fin T, increment i) + (root (Fin.last T) - root 0) := by
    calc
      _ = (∑ i : Fin T, increment i) +
          ((∑ i : Fin T, root i.succ) - (∑ i : Fin T, root i.castSucc)) := by
        simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        abel
      _ = _ := by rw [hroot]
  have hgapnorm (i : Fin T) : ‖gap i‖ ≤ epsilon / (8 * (d : ℝ)) := by
    calc
      _ = ‖root i.castSucc - (increment i + root i.succ)‖ := norm_sub_rev _ _
      _ ≤ _ := hstep i
  have hnorm : ‖∑ i : Fin T, gap i‖ ≤ (T : ℝ) * (epsilon / (8 * (d : ℝ))) := by
    calc
      _ ≤ ∑ i : Fin T, ‖gap i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin T, epsilon / (8 * (d : ℝ)) :=
        Finset.sum_le_sum (fun i _ => hgapnorm i)
      _ = _ := by simp
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT : (T : ℝ) ≤ d := by exact_mod_cast hTd
  calc
    _ = ‖(∑ i : Fin T, gap i) + (terminal - root (Fin.last T))‖ := by
      rw [hgap]; congr 1; abel
    _ ≤ ‖∑ i : Fin T, gap i‖ + ‖terminal - root (Fin.last T)‖ := norm_add_le _ _
    _ ≤ (T : ℝ) * (epsilon / (8 * (d : ℝ))) + epsilon / (8 * (d : ℝ)) :=
      add_le_add hnorm hterminal
    _ ≤ (2 * (d : ℝ)) * (epsilon / (8 * (d : ℝ))) := by
      have hc : 0 ≤ epsilon / (8 * (d : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show (T : ℝ) + 1 ≤ 2 * d by linarith) hc]
    _ = epsilon / 4 := by field_simp; ring

lemma projectedIncrement : Clause02 := by
  classical
  intro S d q F Dk D0 D1 k p0 p1 z hS hd hq hk0 h00 h10 hk h0 h1
  dsimp only
  let E : ℕ := Dk * D0 * D1
  let a : Fin d → ℤ := fun i => ∑ j : Fin d,
    (p0 i j * (D1 : ℤ) - p1 i j * (D0 : ℤ)) * ∑ l : Fin q, k j l * z l
  have hE : 0 < E := Nat.mul_pos (Nat.mul_pos hk0 h00) h10
  have hEb : E ≤ 2 ^ (20 * S ^ 2) := by
    calc
      _ ≤ 2 ^ (4 * S ^ 2) * 2 ^ (8 * S ^ 2) * 2 ^ (8 * S ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hk h0) h1
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hDk : (Dk : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hD0 : (D0 : ℚ) ≠ 0 := by exact_mod_cast h00.ne'
  have hD1 : (D1 : ℚ) ≠ 0 := by exact_mod_cast h10.ne'
  have hpow : (2 : ℚ) ^ F ≠ 0 := by positivity
  refine ⟨E, a, hE, hEb, ?_⟩
  intro i
  have hinner (j : Fin d) :
      (∑ l : Fin q, ((k j l : ℚ) / (Dk : ℚ)) * ((z l : ℚ) / (2 : ℚ) ^ F)) =
        ((∑ l : Fin q, k j l * z l : ℤ) : ℚ) / ((Dk : ℚ) * (2 : ℚ) ^ F) := by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    field_simp
  have hterm (j : Fin d) :
      (((p0 i j : ℚ) / (D0 : ℚ)) - ((p1 i j : ℚ) / (D1 : ℚ))) *
          (∑ l : Fin q, ((k j l : ℚ) / (Dk : ℚ)) * ((z l : ℚ) / (2 : ℚ) ^ F)) =
        (((p0 i j * (D1 : ℤ) - p1 i j * (D0 : ℤ)) *
          ∑ l : Fin q, k j l * z l : ℤ) : ℚ) / ((2 ^ F * E : ℕ) : ℚ) := by
    rw [hinner]
    dsimp [E]
    push_cast
    field_simp
  calc
    _ = ∑ j : Fin d, (((p0 i j * (D1 : ℤ) - p1 i j * (D0 : ℤ)) *
          ∑ l : Fin q, k j l * z l : ℤ) : ℚ) / ((2 ^ F * E : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := by rw [← Finset.sum_div]; dsimp [a]; push_cast; rfl

lemma exponentDominance : Clause03 := by
  intro S hS
  nlinarith [Nat.zero_le (S ^ 4), Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]

#print axioms endpointAccuracy
#print axioms projectedIncrement
#print axioms exponentDominance

end LemmaStage

theorem Conway.Proofs.convexStageAssemblyEstimates :
  Conway.Targets.convexStageAssemblyEstimates :=
  ⟨LemmaStage.endpointAccuracy, LemmaStage.projectedIncrement, LemmaStage.exponentDominance⟩

#print axioms Conway.Proofs.convexStageAssemblyEstimates
