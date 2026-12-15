import ConwayLane.DoubleCopy.Lemmas

theorem Conway.Proofs.blindScalarExchange : Conway.Targets.blindScalarExchange := by
  intro R ι σ τ ρ _ _ _ L C B T r a p s m z P cons edge hrpos hc hcard hgen hs hz hm
  have shape (x : ι → R) (b : τ) (i : ι) (D : Finset σ)
      (hi : C i ∉ D) (he : T b = insert (C i) D) :
      P x b = x i * ∏ h ∈ D, ∑ j ∈ L h, x j := by
    unfold P
    rw [he, Finset.prod_insert hi, hc, Finset.sum_singleton]
  have cross (x : ι → R) (f : τ → R) (hf : ∀ b, P x b * f b = 1)
      (i j : ι) (b c : τ) (D : Finset σ)
      (hi : C i ∉ D) (hj : C j ∉ D)
      (hb : T b = insert (C i) D) (hd : T c = insert (C j) D) :
      x j = x i * (P x c * f b) := by
    calc
      x j = x j * (P x b * f b) := by rw [hf, mul_one]
      _ = _ := by rw [shape x b i D hi hb, shape x c j D hj hd]; ring
  have linear (x : ι → R) (hx : cons x) (v : ρ) (i : ι) (hi : i ∈ B v) :
      x i = -(∑ j ∈ (B v).erase i, x j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.add_sum_erase _ _ hi, hx v]
  have hom (x : ι → R) (u : R) (h : ∀ i, x i = u * s i) (b : τ) :
      P x b = u ^ r * P s b := by
    unfold P
    calc
      _ = ∏ e ∈ T b, u * ∑ i ∈ L e, s i := by
        apply Finset.prod_congr rfl
        intro e _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => h i)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  constructor
  · intro A hA
    have hnorm : ∀ i, z * s i ∈ A := by
      apply hgen (fun i => z * s i ∈ A)
      · rw [hz]
        exact A.one_mem
      · rintro i j h ⟨b,c,D,hi,hj,hb,hd⟩
        rw [cross s m hm i j b c D hi hj hb hd, ← mul_assoc]
        exact A.mul_mem h (A.mul_mem (hA c).1 (hA b).2)
      · intro v i hi H
        rw [linear s hs v i hi, mul_neg, Finset.mul_sum]
        apply A.neg_mem
        apply A.sum_mem
        intro j hj
        exact H j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
    refine ⟨hnorm, ?_⟩
    have mem : P (fun i => z * s i) a ∈ A := by
      unfold P
      exact A.prod_mem (fun e _ => A.sum_mem (fun i _ => hnorm i))
    rw [hom _ z (fun _ => rfl) a] at mem
    have hh := A.mul_mem mem (hA a).2
    rwa [mul_assoc,hm,mul_one] at hh
  · intro t k ht hk
    constructor
    · rintro he
      subst k
      have hP (b : τ) : P s b = P t b := by
        calc
          _ = P s b * (P t b * m b) := by rw [hk,mul_one]
          _ = P t b * (P s b * m b) := by ring
          _ = _ := by rw [hm,mul_one]
      let u := z * t p
      have hu : ∀ i, t i = u * s i := by
        apply hgen (fun i => t i = u * s i)
        · dsimp [u]
          linear_combination -(t p) * hz
        · rintro i j he ⟨b,c,D,hi,hj,hb,hd⟩
          rw [cross t m hk i j b c D hi hj hb hd, cross s m hm i j b c D hi hj hb hd,
            he, hP, mul_assoc]
        · intro v i hi H
          rw [linear t ht v i hi, linear s hs v i hi, mul_neg, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          exact H j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      have hr : u ^ r = 1 := by
        have h := hk a
        rwa [hom t u hu, mul_assoc, hm, mul_one] at h
      have hunit : IsUnit u := by
        cases r with
        | zero => exact False.elim (Nat.lt_irrefl _ hrpos)
        | succ n =>
          rw [pow_succ'] at hr
          exact IsUnit.of_mul_eq_one _ hr
      exact ⟨u,hunit,hr,hu⟩
    · rintro ⟨u,_,hr,hu⟩
      funext b
      have h := hk b
      rw [hom t u hu, hr, one_mul] at h
      calc
        m b = m b * (P s b * k b) := by rw [h,mul_one]
        _ = k b * (P s b * m b) := by ring
        _ = k b := by rw [hm,mul_one]

