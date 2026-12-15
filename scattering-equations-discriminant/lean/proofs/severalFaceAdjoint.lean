import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 1200000 in
theorem Conway.Proofs.severalFaceAdjoint : Conway.Targets.severalFaceAdjoint := by
  unfold Conway.Targets.severalFaceAdjoint
  intro R A B I J _ _ _ _ _ _ _ p l d x y a b N co low kill slot
  have sep (u v : A) (h : ∀ g, l (u * g) = l (v * g)) : u = v := by
    calc
      u = ∑ i, l (x i * u) • y i := (co u).symm
      _ = ∑ i, l (x i * v) • y i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm (x i) u,h,mul_comm v]
      _ = v := co v
  have rep (v : A) (hv : ∀ g, p g = 0 → v * g = 0) (g : A) :
      v * g = ∑ j, d (p (b j) * p g) • (v * a j) := by
    have hp : p (g - ∑ j, d (p (b j) * p g) • a j) = 0 := by
      rw [map_sub,map_sum]
      simp only [map_smul,low,sub_self]
    have H := hv _ hp
    rw [mul_sub,sub_eq_zero] at H
    rw [H]
    simp only [Finset.mul_sum,mul_smul_comm]
  have adj (g : A) : l (N*g) = d (p g) := by
    have h := slot g
    have lhs : (∑ i, l (x i * g) • p (y i)) = p g := by
      conv => rhs; rw [← co g]
      simp only [map_sum,map_smul]
    rw [lhs] at h
    calc
      l (N*g) = l ((N*1)*g) := by rw [mul_one]
      _ = _ := by
        rw [rep N kill 1,h]
        simp only [map_one,mul_one, Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
  have mul (g h : A) : l (N * g * h) = d (p g * p h) := by
    rw [mul_assoc,adj,map_mul]
  refine ⟨mul,?_,?_,fun H eq => sep _ _ (fun g => (eq g).trans (adj g).symm)⟩
  · intro g
    refine ⟨fun h => ?_,kill g⟩
    conv => lhs; rw [← low (p g)]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_comm (p (b j)),← mul,h,zero_mul,map_zero,zero_smul]
  · intro v
    constructor
    · intro hv
      refine ⟨∑ j, l (v * a j) • b j,sep _ _ ?_⟩
      intro g
      rw [rep v hv g,mul]
      simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul,smul_mul_assoc]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    · rintro ⟨z,rfl⟩ g h
      rw [mul_right_comm,kill g h,zero_mul]
