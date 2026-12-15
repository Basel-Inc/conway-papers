import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 1200000 in
theorem Conway.Proofs.blindProbeAssembly : Conway.Targets.blindProbeAssembly := by
  unfold Conway.Targets.blindProbeAssembly
  intro R A W I _ _ _ _ _ l p x y b Q H s syn obs recover scalar co lifts mass
  classical
  have ev (c : W → R) (g : A) :
      (∑ w, c w * obs g w) = l (syn c * g) := by
    simp only [syn,obs,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  have re (g : A) : recover (obs g) = g := by
    simp only [recover,ev,lifts,co]
  have sep (g h : A) (eq : ∀ w, l (p w * g) = l (p w * h)) : g = h := by
    have eq' : obs g = obs h := funext eq
    exact (re g).symm.trans ((congrArg recover eq').trans (re h))
  have row (w : W) (c : W → R) :
      (∑ v, scalar w v * c v) = l (p w * (Q * syn c)) := by
    simp only [syn,scalar,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro v _
    exact mul_comm _ _
  have massrow (w : W) (g : A) :
      l (p w * (Q * (H * g))) = s * obs g w := by
    rw [← mul_assoc Q, mass, ← Algebra.smul_def, mul_smul_comm, map_smul]
    rfl
  refine ⟨re,?_,?_,?_,?_,?_⟩
  · intro u
    constructor
    · rintro ⟨g,rfl⟩ c hc
      rw [ev,hc,zero_mul,map_zero]
    · intro rel
      refine ⟨recover u,?_⟩
      funext w
      let d : W → R := fun z =>
        (if w = z then 1 else 0) - ∑ i, l (y i * p w) * b i z
      have sumd (z : W) :
          (∑ i, l (y i * p w) * b i z) • p z =
          ∑ i, l (y i * p w) • (b i z • p z) := by
        simp only [Finset.sum_smul,mul_smul]
      have dual (t : A) : (∑ i, l (y i * t) • x i) = t := by
        apply sep
        intro z
        conv => rhs; rw [← co (p z)]
        simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,smul_mul_assoc]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm (p z) (x i), mul_comm]
      have hd : syn d = 0 := by
        simp only [syn,d,sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,
          Finset.sum_ite_eq,Finset.mem_univ,if_true,sumd]
        rw [Finset.sum_comm]
        change p w - (∑ i, ∑ z, l (y i * p w) • (b i z • p z)) = 0
        simp_rw [← Finset.smul_sum]
        change p w - (∑ i, l (y i * p w) • syn (b i)) = 0
        simp_rw [lifts]
        rw [dual,sub_self]
      have eq := rel d hd
      simp only [d,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_mul] at eq
      rw [Finset.sum_comm] at eq
      apply Eq.trans _ (sub_eq_zero.mp eq).symm
      simp only [obs,recover,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_comm (p w) (y i)]
      ring
  · intro c
    simp_rw [row]
    exact ⟨fun he => sep _ 0 (by intro w; rw [he,mul_zero,map_zero]),
      fun he w => by rw [he,mul_zero,map_zero]⟩
  · intro g c
    simp_rw [row,← massrow,mul_sub,sub_eq_zero]
    exact ⟨sep _ _, fun h w => by rw [h]⟩
  · intro g c
    simp_rw [ev,← mul_assoc H]
    exact ⟨fun h => sep _ _ (by intro w; rw [mul_comm (p w),h,mul_comm]),
      fun he h => by rw [he]⟩
  · intro g h c he
    rw [ev,he,mul_assoc]
    exact ⟨rfl,fun w => by rw [row,he,massrow]⟩
