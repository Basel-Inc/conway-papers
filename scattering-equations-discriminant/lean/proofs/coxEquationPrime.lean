import Mathlib
import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 1400000 in
theorem Conway.Proofs.coxEquationPrime : Conway.Targets.coxEquationPrime := by
  classical
  intro R E I A _ _ _ _ _ J c m d F L nz deg
  let P := MvPolynomial E R
  let D : Submonoid P := Submonoid.closure (Set.range F)
  have incl (i : I) : F i ∈ D := Submonoid.subset_closure (Set.mem_range_self i)
  have good : D ≤ nonZeroDivisors P := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (nz i)
  let S := Localization D
  letI : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S good
  let h : P →+* S := algebraMap P S
  let u (i : I) : Sˣ := (IsLocalization.map_units S (⟨F i, incl i⟩ : D)).unit
  have hu (i : I) : (u i : S) = h (F i) :=
    (IsLocalization.map_units S (⟨F i, incl i⟩ : D)).unit_spec
  let b (e : E) : Sˣ := ∏ j : I, (u j)⁻¹ ^ d e j
  have charac (i : I) (a : A) (ha : a ∈ J i) :
      ∏ e : E, (b e : S) ^ m i a e = ((u i)⁻¹ : Sˣ).val := by
    suffices hch : (∏ e : E, b e ^ m i a e) = (u i)⁻¹ by
      simpa only [Units.coe_prod, Units.val_pow_eq_pow_val] using
        congrArg (fun x : Sˣ => (x : S)) hch
    have z (v : Sˣ) (f : E → ℤ) (s : Finset E) :
        (∏ e ∈ s, v ^ f e) = v ^ (∑ e ∈ s, f e) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih => rw [Finset.prod_insert he, Finset.sum_insert he, ih, zpow_add]
    dsimp [b]
    simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    calc
      _ = ∏ j : I, (u j)⁻¹ ^ (∑ e : E, d e j * (m i a e : ℤ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← z]
        simp only [zpow_mul, zpow_natCast]
      _ = (u i)⁻¹ := by simp [deg i a ha, ite_pow, apply_ite]
  let g : P →+* S := MvPolynomial.eval₂Hom (h.comp MvPolynomial.C)
    (fun e => h (MvPolynomial.X e) * (b e : S))
  have gX (e : E) : g (MvPolynomial.X e) = h (MvPolynomial.X e) * (b e : S) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have gC (r : R) : g (MvPolynomial.C r) = h (MvPolynomial.C r) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have gF (i : I) : g (F i) = 1 := by
    calc
      _ = h (F i) * ((u i)⁻¹ : Sˣ).val := by
        dsimp only [F]
        rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [map_mul, gC, map_prod, map_pow, gX, mul_pow, Finset.prod_mul_distrib,
          charac i a ha, mul_assoc]
      _ = 1 := by rw [← hu]; exact Units.mul_inv (u i)
  let q := Ideal.Quotient.mk L
  have qF (i : I) : q (F i) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have units : ∀ y : D, IsUnit (q y.val) := by
    have l : D ≤ (IsUnit.submonoid (P ⧸ L)).comap q := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      change IsUnit (q (F i))
      rw [qF]
      exact isUnit_one
    exact fun y => l y.property
  let r : S →+* (P ⧸ L) := IsLocalization.lift units
  have rh (x : P) : r (h x) = q x := IsLocalization.lift_eq units x
  have rb (e : E) : r (b e : S) = 1 := by
    let v : Sˣ →* (P ⧸ L)ˣ := Units.map r.toMonoidHom
    have vu (i : I) : v (u i) = 1 := by
      apply Units.ext
      change r (u i : S) = 1
      rw [hu, rh, qF]
    suffices hv : v (b e) = 1 from congrArg Units.val hv
    simp [b, map_prod, vu]
  have right : r.comp g = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, gC, rh]
    · intro e
      rw [RingHom.comp_apply, gX, map_mul, rh, rb, mul_one]
  have hk : L = RingHom.ker g := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, gF, map_one, sub_self]
    · intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q x = 0
      rw [← right, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  rw [hk]
  refine ⟨RingHom.ker_isPrime g, fun e => ?_⟩
  rw [RingHom.mem_ker, gX]
  apply mul_ne_zero _ (b e).ne_zero
  exact (map_ne_zero_iff h (IsLocalization.injective S good)).mpr (MvPolynomial.X_ne_zero e)


