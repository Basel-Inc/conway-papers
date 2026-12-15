import ConwayLane.DoubleCopy.Lemmas

theorem Conway.Proofs.scatteringCubicFold : Conway.Targets.scatteringCubicFold := by
  unfold Conway.Targets.scatteringCubicFold
  intro F ι hF hChar fI dI x p q hx hg h hsum u v w k H T
  have hp := (hg p).1
  have hq := (hg q).1
  have hp' := sub_ne_zero.mpr (hg p).2
  have hq' := sub_ne_zero.mpr (hg q).2
  have hd := sub_ne_zero.mpr (hx.ne h)
  have hd' := sub_ne_zero.mpr (hx.ne h.symm)
  have wp (j : ι) : w p j = if j = q then (x p - x q)^2 else 0 := by simp [w,h]
  have wq (j : ι) : w q j = if j = p then (x p - x q)^2 else 0 := by simp [w,h.symm]
  have wo (i : ι) (hi : i ≠ p) (hj : i ≠ q) (j : ι) : w i j = 0 := by simp [w,hi,hj]
  have off (i : ι) (f : ι → F) (e : f i = 0) :
      (∑ j ∈ Finset.univ.erase i, f j) = ∑ j, f j := by
    simpa only [e, add_zero] using Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have gp : ∀ i, u i / x i + v i / (x i - 1) + ∑ j ∈ Finset.univ.erase i, w i j / (x i - x j) = 0 := by
    intro i
    rw [off i (fun j => w i j / (x i - x j)) (by simp)]
    by_cases hi : i = p
    · subst i
      simp only [wp, ite_div, zero_div, Fintype.sum_ite_eq', u, v, ite_true]
      field_simp
      ring
    by_cases hj : i = q
    · subst i
      simp only [wq, ite_div, zero_div, Fintype.sum_ite_eq', u, v, ite_true, ite_eq_right hi]
      field_simp
      ring
    have hi0 := (hg i).1
    have hi1 := sub_ne_zero.mpr (hg i).2
    simp [wo i hi hj, u, v, hi, hj]
    field_simp
    ring
  have hh (a : ι → F) (i : ι) : H a i =
      if i = p then a q - a p else if i = q then a p - a q else a i := by
    dsimp only [H]
    rw [off i (fun j => w i j * (a i - a j) / (x i - x j)^2) (by simp)]
    by_cases hi : i = p
    · subst i
      simp only [wp, ite_mul, zero_mul, ite_div, zero_div, Fintype.sum_ite_eq', u, v, ite_true]
      field_simp
      ring
    by_cases hj : i = q
    · subst i
      simp only [wq, ite_mul, zero_mul, ite_div, zero_div, Fintype.sum_ite_eq', u, v, ite_true, ite_eq_right hi]
      field_simp
      ring
    have hi0 := (hg i).1
    have hi1 := sub_ne_zero.mpr (hg i).2
    simp [wo i hi hj, u, v, hi, hj]
    field_simp
    ring
  have ht : T = -2 * (x p - x q)^2 * (x p + x q - 1) / (x p * (x p - 1) * x q * (x q - 1)) := by
    have kill (i j : ι) : w i j * (k i - k j)^3 / (x i - x j)^3 = 0 := by
      dsimp only [w]
      split
      · next hh =>
          rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [k]
      · simp
    have kk (i : ι) : k i ^ 3 =
        (if i = p then (1:F) else 0) + (if i = q then 1 else 0) := by
      by_cases hi : i = p
      · subst i
        simp [k,h]
      · by_cases hj : i = q <;> simp [k,hi,hj,h.symm]
    simp only [T, kill, Finset.sum_const_zero, add_zero, kk, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Fintype.sum_ite_eq']
    simp [u,v,h.symm]
    field_simp
    ring
  refine ⟨gp, ?_, by simp [k], ht, ?_⟩
  · intro a
    constructor
    · intro ha
      have hap : a q = a p := by
        have he := congrFun ha p
        rw [hh, ite_eq_left rfl, Pi.zero_apply, sub_eq_zero] at he
        exact he
      refine ⟨a p, fun i => ?_⟩
      by_cases hi : i = p
      · subst i
        simp [k]
      by_cases hj : i = q
      · subst i
        simp [k,hap]
      have he := congrFun ha i
      simpa [hh,k,hi,hj] using he
    · rintro ⟨t,hat⟩
      funext i
      rw [hh]
      by_cases hi : i = p
      · subst i
        simp [hat,k]
      by_cases hj : i = q
      · subst i
        simp [hat,k]
      simp [hi,hj,hat,k]
  · rw [ht]
    have hn := sub_ne_zero.mpr hsum
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) hn)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hp') hq) hq')
