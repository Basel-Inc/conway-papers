import ConwayLane.Nla.Lemmas

open scoped BigOperators

namespace LemmaSensitivity

lemma positiveExpSecant (a b : ℝ) :
    ∃ w : ℝ, 0 < w ∧ Real.exp b - Real.exp a = w * (b - a) := by
  by_cases h : b = a
  · refine ⟨1, by norm_num, ?_⟩
    simp [h]
  · refine ⟨(Real.exp b - Real.exp a) / (b - a), ?_, ?_⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · exact div_pos_of_neg_of_neg
          (sub_neg.mpr (Real.exp_lt_exp.mpr hlt)) (sub_neg.mpr hlt)
      · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hgt)) (sub_pos.mpr hgt)
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm

lemma finiteExpMassPositive {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    0 < ∑ i : Fin N, Real.exp (s i) := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos (s i)) Finset.univ_nonempty

lemma normalizedFiniteExp {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    (∀ i : Fin N, 0 < Real.exp (s i - Real.log (∑ j : Fin N, Real.exp (s j)))) ∧
      (∑ i : Fin N, Real.exp (s i - Real.log (∑ j : Fin N, Real.exp (s j)))) = 1 := by
  have hZ := finiteExpMassPositive hN s
  refine ⟨fun i => Real.exp_pos _, ?_⟩
  simp_rw [Real.exp_sub, Real.exp_log hZ]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

lemma normalizeZeroMoment {N : ℕ} (hN : 0 < N) (s h : Fin N → ℝ)
    (hm : (∑ i : Fin N, h i * Real.exp (s i)) = 0) :
    (∑ i : Fin N,
      h i * Real.exp (s i - Real.log (∑ j : Fin N, Real.exp (s j)))) = 0 := by
  have hZ := finiteExpMassPositive hN s
  simp_rw [Real.exp_sub, Real.exp_log hZ, ← mul_div_assoc]
  rw [← Finset.sum_div, hm]
  simp

lemma parameterSubvectorNorm {d : ℕ} (theta : Fin (d + 1) → ℝ) :
    ‖fun k : Fin d => theta k.succ‖ ≤ ‖theta‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg theta)).2
  intro k
  exact norm_le_pi_norm theta k.succ

end LemmaSensitivity

#print axioms LemmaSensitivity.positiveExpSecant
#print axioms LemmaSensitivity.normalizedFiniteExp
#print axioms LemmaSensitivity.normalizeZeroMoment
#print axioms LemmaSensitivity.parameterSubvectorNorm

namespace LemmaSensitivity

def WeightedInterpolation : Prop :=
  ∀ (N d : ℕ) (h : Fin N → Fin d → ℝ) (B : ℝ),
    0 ≤ B →
    let X : Fin N → Fin (d + 1) → ℝ :=
      fun i k => Fin.cases (1 : ℝ) (fun r : Fin d => h i r) k
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun ι i k => X (ι i) k
    (∃ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0) →
    (∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤ B) →
    ∀ (w y : Fin N → ℝ) (theta : Fin (d + 1) → ℝ),
      (∀ i : Fin N, 0 < w i) →
      (∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun i : Fin N => w i * X i k *
          (Finset.sum Finset.univ
            (fun l : Fin (d + 1) => X i l * theta l) - y i)) = 0) →
      ‖theta‖ ≤ B * ‖y‖

lemma fromWeightedInterpolation (H : WeightedInterpolation) :
    Conway.Targets.convexCoefficientSensitivity := by
  classical
  unfold Conway.Targets.convexCoefficientSensitivity
  intro N d h B hB hinterior
  dsimp only
  intro hex hinv ell₀ ell₁ z₀ z₁ hm₀ hm₁
  have hN : 0 < N := by
    rcases hex with ⟨ι, hι⟩
    exact lt_of_le_of_lt (Nat.zero_le (ι 0).val) (ι 0).isLt
  let a₀ : Fin N → ℝ := fun i => ell₀ i + ∑ k : Fin d, h i k * z₀ k
  let a₁ : Fin N → ℝ := fun i => ell₁ i + ∑ k : Fin d, h i k * z₁ k
  let s₀ : Fin N → ℝ := fun i => a₀ i - Real.log (∑ j : Fin N, Real.exp (a₀ j))
  let s₁ : Fin N → ℝ := fun i => a₁ i - Real.log (∑ j : Fin N, Real.exp (a₁ j))
  have hp₀ : (∑ i : Fin N, Real.exp (s₀ i)) = 1 := (normalizedFiniteExp hN a₀).2
  have hp₁ : (∑ i : Fin N, Real.exp (s₁ i)) = 1 := (normalizedFiniteExp hN a₁).2
  have hmean₀ (k : Fin d) : (∑ i : Fin N, h i k * Real.exp (s₀ i)) = 0 :=
    normalizeZeroMoment hN a₀ (fun i => h i k) (hm₀ k)
  have hmean₁ (k : Fin d) : (∑ i : Fin N, h i k * Real.exp (s₁ i)) = 0 :=
    normalizeZeroMoment hN a₁ (fun i => h i k) (hm₁ k)
  choose w hwpos hweq using (fun i : Fin N => positiveExpSecant (s₀ i) (s₁ i))
  let X : Fin N → Fin (d + 1) → ℝ :=
    fun i k => Fin.cases (1 : ℝ) (fun r : Fin d => h i r) k
  let theta : Fin (d + 1) → ℝ := Fin.cases
    (Real.log (∑ i : Fin N, Real.exp (a₀ i)) -
      Real.log (∑ i : Fin N, Real.exp (a₁ i)))
    (fun k : Fin d => z₁ k - z₀ k)
  let y : Fin N → ℝ := ell₀ - ell₁
  have hscore (i : Fin N) :
      (∑ k : Fin (d + 1), X i k * theta k) - y i = s₁ i - s₀ i := by
    simp only [X, theta, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, one_mul]
    dsimp [s₀, s₁, a₀, a₁, y]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have haug (k : Fin (d + 1)) :
      (∑ i : Fin N, X i k * (Real.exp (s₁ i) - Real.exp (s₀ i))) = 0 := by
    refine Fin.cases ?_ ?_ k
    · simp only [X, Fin.cases_zero, one_mul, Finset.sum_sub_distrib, hp₀, hp₁, sub_self]
    · intro j
      simp only [X, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib, hmean₀, hmean₁,
        sub_self]
  have hn (k : Fin (d + 1)) :
      (∑ i : Fin N, w i * X i k *
        ((∑ l : Fin (d + 1), X i l * theta l) - y i)) = 0 := by
    calc
      _ = ∑ i : Fin N, X i k * (Real.exp (s₁ i) - Real.exp (s₀ i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hscore]
        calc
          w i * X i k * (s₁ i - s₀ i) = X i k * (w i * (s₁ i - s₀ i)) := by ring
          _ = _ := by rw [← hweq i]
      _ = 0 := haug k
  have hbound : ‖theta‖ ≤ B * ‖y‖ := H N d h B hB hex hinv w y theta hwpos hn
  calc
    ‖z₁ - z₀‖ = ‖fun k : Fin d => theta k.succ‖ := rfl
    _ ≤ ‖theta‖ := parameterSubvectorNorm theta
    _ ≤ B * ‖y‖ := hbound
    _ = B * ‖ell₁ - ell₀‖ := by dsimp [y]; rw [norm_sub_rev]

end LemmaSensitivity

#print axioms LemmaSensitivity.fromWeightedInterpolation

theorem Conway.Proofs.convexCoefficientSensitivity :
    Conway.Targets.convexWeightedInterpolation →
      Conway.Targets.convexCoefficientSensitivity :=
  LemmaSensitivity.fromWeightedInterpolation

#print axioms Conway.Proofs.convexCoefficientSensitivity

