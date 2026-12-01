import ConwayLane.Nla.Lemmas

open scoped BigOperators

theorem Conway.Proofs.convexCumulativeDenominator :
    Conway.Targets.convexCumulativeDenominator := by
  classical
  intro t d S F E a hE hbound
  let P : ℕ := ∏ i : Fin t, E i
  have hPpos : 0 < P := by
    exact Finset.prod_pos (fun i _ => hE i)
  have hPbound : P ≤ 2 ^ (20 * t * S ^ 2) := by
    calc
      P ≤ ∏ _i : Fin t, 2 ^ (20 * S ^ 2) :=
        Finset.prod_le_prod (fun i _ => hbound i)
      _ = 2 ^ (20 * t * S ^ 2) := by
        simp only [Fin.prod_const, ← pow_mul]
        congr 1
        ring
  have hdiv (i : Fin t) : E i ∣ P :=
    Finset.dvd_prod_of_mem E (Finset.mem_univ i)
  let k : Fin t → ℕ := fun i => P / E i
  have hk (i : Fin t) : E i * k i = P := by
    exact Nat.mul_div_cancel' (hdiv i)
  refine ⟨2 ^ F * P, Nat.mul_pos (by positivity) hPpos, ?_, ?_⟩
  · calc
      2 ^ F * P ≤ 2 ^ F * 2 ^ (20 * t * S ^ 2) :=
        Nat.mul_le_mul_left _ hPbound
      _ = 2 ^ (F + 20 * t * S ^ 2) := (pow_add _ _ _).symm
  · intro j
    refine ⟨∑ i : Fin t, a i j * (k i : ℤ), ?_⟩
    have hterm (i : Fin t) :
        (a i j : ℚ) / ((2 ^ F * E i : ℕ) : ℚ) =
        ((a i j * (k i : ℤ) : ℤ) : ℚ) /
          ((2 ^ F * P : ℕ) : ℚ) := by
      have hEi : (E i : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hE i))
      have hPq : (P : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hPpos)
      have hkeq : (E i : ℚ) * (k i : ℚ) = (P : ℚ) := by
        exact_mod_cast hk i
      push_cast
      field_simp
      rw [mul_assoc, hkeq]
    calc
      (∑ i : Fin t, (a i j : ℚ) / ((2 ^ F * E i : ℕ) : ℚ)) =
          ∑ i : Fin t, ((a i j * (k i : ℤ) : ℤ) : ℚ) /
            ((2 ^ F * P : ℕ) : ℚ) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ((∑ i : Fin t, a i j * (k i : ℤ) : ℤ) : ℚ) /
          ((2 ^ F * P : ℕ) : ℚ) := by
        rw [← Finset.sum_div]
        push_cast
        rfl

#print axioms Conway.Proofs.convexCumulativeDenominator
