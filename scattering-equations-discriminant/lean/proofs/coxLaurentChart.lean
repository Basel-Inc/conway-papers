import Mathlib
import ConwayLane.DoubleCopy.Lemmas
set_option linter.all false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option Elab.async false


private theorem expand41 {E : Type} [Fintype E] (A : Matrix E E ℤ)
    (x : E → ℂ) (hx : ∀ i, x i ≠ 0) (v : E → ℤ) :
    (∏ i, (∏ j, x j ^ (A i j)) ^ (v i)) = ∏ j, x j ^ (Matrix.vecMul v A j) := by
  classical
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Matrix.vecMul_apply,dotProduct,Matrix.col_apply,← zpow_mul,mul_comm (A _ _)]
  suffices h : ∀ s : Finset E, (∏ i ∈ s, x j ^ (v i * A i j)) =
      x j ^ (∑ i ∈ s, v i * A i j) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ (hx j)]

private theorem back41 {E : Type} [Fintype E] [DecidableEq E] (A B : Matrix E E ℤ)
    (hab : A * B=1) (x : E → ℂ) (hx : ∀ i, x i ≠ 0) (i : E) :
    (∏ j, (∏ k, x k ^ (B j k)) ^ (A i j)) = x i := by
  rw [expand41 B x hx]
  have hh : Matrix.vecMul (A i) B = (1 : Matrix E E ℤ) i := congrFun hab i
  rw [hh]
  simp [Matrix.one_apply]


theorem Conway.Proofs.coxLaurentChart : Conway.Targets.coxEquationPrime →
    Conway.Targets.coxLaurentChart := by
  intro cox
  unfold Conway.Targets.coxLaurentChart
  intro D I _ _ _ _ M J c E w p H L f γ φ pts U P detM supp lo
  classical
  have ud : IsUnit M.det := by rcases detM with h|h <;> simp [h]
  have inv := Matrix.mul_nonsing_inv M ud
  have rinv := Matrix.nonsing_inv_mul M ud
  let v := fun (i : I) (m : D → ℤ) => Sum.elim m (fun j : I => if i=j then (1:ℤ) else 0)
  have ex (i : I) (m : D → ℤ) (hm : m ∈ J i) :
      (fun e : E => (p i m e : ℤ)) = Matrix.vecMul (v i m) M := by
    funext e
    have mp : (fun d => (m d : ℝ)) ∈ P i :=
      subset_convexHull ℝ _ ⟨m,hm,rfl⟩
    have hr : -(M (.inr i) e : ℝ) ≤ ∑ d : D, (m d : ℝ) * M (.inl d) e :=
      (lo i e).2 ⟨_,mp,rfl⟩
    have hh : -M (.inr i) e ≤ w m e := by
      unfold w
      exact_mod_cast hr
    change (((w m e+M (.inr i) e).toNat : ℤ)) = _
    rw [Int.toNat_of_nonneg (by omega),Matrix.vecMul_apply,dotProduct,Fintype.sum_sum_type]
    simp [v, w, Matrix.col_apply]
  have back (i : I) (m : D → ℤ) (hm : m ∈ J i) :
      Matrix.vecMul (fun e => (p i m e : ℤ)) M⁻¹ = v i m := by
    rw [ex i m hm,Matrix.vecMul_vecMul,inv,Matrix.vecMul_one]
  have hn (i : I) : H i ≠ 0 := by
    have nonempty : (J i).Nonempty := by
      by_contra em
      have h := (lo i (.inr i)).1
      simp [P, Finset.not_nonempty_iff_eq_empty.mp em] at h
    obtain ⟨m,hm⟩ := nonempty
    let idx := fun n => Finsupp.indicator (Finset.univ : Finset E) (fun e _ => p i n e)
    have hidx (n : D → ℤ) (hn : n ∈ J i) (he : idx m = idx n) : n=m := by
      have hmn : p i m=p i n := by
        funext e
        simpa [idx] using DFunLike.congr_fun he e
      have hh := back i m hm
      rw [hmn,back i n hn] at hh
      exact funext fun d => congrFun hh (.inl d)
    have value : (H i).coeff (idx m) = c i m := by
      unfold H
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem m hm]
      · simp [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_prod_X_pow,idx]
      intro n hn hne
      have ne : idx m ≠ idx n := fun he => hne (hidx n hn he)
      simp only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_prod_X_pow]
      rw [if_neg ne,mul_zero]
    intro hz
    rw [hz] at value
    change 0 = c i m at value
    exact supp i m hm value.symm
  have hw (i : I) (m : D → ℤ) (hm : m ∈ J i) (j : I) :
      (∑ e : E, M⁻¹ e (.inr j) * (p i m e : ℤ)) = if i=j then 1 else 0 := by
    rw [show (if i=j then (1:ℤ) else 0)=v i m (.inr j) from rfl,← back i m hm]
    simp only [Matrix.vecMul_apply,dotProduct,Matrix.col_apply]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  obtain ⟨pr,miss⟩ := cox ℂ E I (D → ℤ) J c p (fun e j => M⁻¹ e (.inr j)) hn hw
  change L.IsPrime at pr
  letI : L.IsPrime := pr
  let b : MvPolynomial E ℂ := ∏ e : E, MvPolynomial.X e
  have non : b ∉ L := by
    intro h
    obtain ⟨e,_,he⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact miss e he
  refine ⟨pr,?_,?_⟩
  · intro g
    constructor
    · rintro ⟨n,h⟩
      exact (pr.mul_mem_iff_mem_or_mem.mp h).resolve_left (fun hb => non (pr.mem_of_pow_mem n hb))
    intro h
    exact ⟨0,by simpa using h⟩
  let ψ := fun (x : E → ℂ) e => ∏ j : E, x j ^ (M e j)
  have tor (x : E → ℂ) (hx : ∀ j, x j ≠ 0) (i : I) :
      MvPolynomial.aeval x (H i) = f (fun d => ψ x (.inl d)) i * ψ x (.inr i) := by
    unfold H f
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul,map_prod]
    have key := expand41 M x hx (v i m)
    rw [← ex i m hm,Fintype.prod_sum_type] at key
    change (∏ d : D, ψ x (.inl d) ^ m d) *
        (∏ j : I, ψ x (.inr j) ^ (if i=j then (1:ℤ) else 0)) =
        ∏ e : E, x e ^ (p i m e : ℤ) at key
    simp [ite_pow,zpow_natCast] at key
    simp only [map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    rw [← key,mul_assoc]
    rfl
  have crit (x : E → ℂ) : x ∈ MvPolynomial.zeroLocus ℂ L ↔
      ∀ i, MvPolynomial.aeval x (H i) = 1 := by
    unfold L
    rw [MvPolynomial.zeroLocus_span]
    simp [sub_eq_zero]
  have cut : MvPolynomial.vanishingIdeal ℂ pts = L := by
    apply Ideal.ext
    intro g
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    symm
    constructor
    · intro hg y hy
      obtain ⟨t,⟨ht,hf⟩,rfl⟩ := hy
      have hγ : ∀ e : E, γ t e ≠ 0 := by
        rintro (d|i)
        · exact ht d
        · exact inv_ne_zero (hf i)
      have hu : ∀ e, φ t e ≠ 0 :=
        fun _ => Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hγ j)
      have hψ : ψ (φ t) = γ t := funext (back41 M M⁻¹ inv _ hγ)
      have hz : φ t ∈ MvPolynomial.zeroLocus ℂ L := by
        apply (crit _).mpr
        intro i
        rw [tor _ hu,hψ]
        exact mul_inv_cancel₀ (hf i)
      exact MvPolynomial.mem_zeroLocus_iff.mp hz g hg
    intro hv
    have hbg : b*g ∈ L := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=ℂ) L]
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      intro x hx
      rw [map_mul,mul_eq_zero]
      by_cases h : ∀ e, x e ≠ 0
      · right
        let t := fun d => ψ x (.inl d)
        have ht : ∀ d, t d ≠ 0 :=
          fun _ => Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (h j)
        have he (i) : f t i * ψ x (.inr i) = 1 := (tor _ h i).symm.trans ((crit _).mp hx i)
        have hf (i) : f t i ≠ 0 := left_ne_zero_of_mul_eq_one (he i)
        have hγ : γ t = ψ x := by
          funext e
          rcases e with d|i
          · rfl
          · exact inv_eq_of_mul_eq_one_right (he i)
        have eq : φ t = x := by
          unfold φ
          rw [hγ]
          exact funext (back41 M⁻¹ M rinv _ h)
        rw [← eq]
        exact hv _ ⟨t,⟨ht,hf⟩,rfl⟩
      · left
        push Not at h
        obtain ⟨j,hj⟩ := h
        unfold b
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)
    exact (pr.mul_mem_iff_mem_or_mem.mp hbg).resolve_left non
  unfold U
  rw [cut]
  exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=ℂ) L
