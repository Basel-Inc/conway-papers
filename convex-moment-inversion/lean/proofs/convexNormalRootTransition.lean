import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace Conway.Proofs

theorem convexNormalRootTransition
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates) :
    Conway.Targets.convexNormalRootTransition := by
  classical
  rcases accuracy with ⟨_, _, _, _, _, _, _, _, _, deletion, _, _, _, transport, _, _⟩
  intro N d q v K h ell parent ideal computed idealNormal child A B
    hA hB hv hcoord hinter hbasis hdecomp hparent
  dsimp only
  intro hchild
  let I : Finset (Fin N) := Finset.univ.filter (fun i => h i ≠ 0)
  have hK (z : Fin q → ℝ) : K z = ∑ l, z l • K (Pi.single l (1 : ℝ)) := by
    have hz : z = ∑ l, z l • Pi.single l (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      K z = K (∑ l, z l • Pi.single l (1 : ℝ)) := congrArg K hz
      _ = _ := by simp only [map_sum, map_smul]
  have hscore (i : Fin N) (z : Fin q → ℝ) :
      inner ℝ (v i) (K z) = ∑ l, h i l * z l := by
    rw [hK, inner_sum]
    simp_rw [inner_smul_right, ← hcoord]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hparentScore (i : Fin N) : ell i + inner ℝ (v i) parent =
      ell i + inner ℝ (v i) ideal + ∑ l, h i l * idealNormal l := by
    rw [hdecomp, inner_add_right, hscore]
    ring
  have hideal : ∀ k : Fin q, ∑ i : Fin N, h i k * Real.exp
      (ell i + inner ℝ (v i) ideal + ∑ l, h i l * idealNormal l) = 0 := by
    intro k
    have hp := congrArg (fun w : EuclideanSpace ℝ (Fin d) =>
      inner ℝ (K (Pi.single k (1 : ℝ))) w) hparent
    simp only [inner_sum, inner_smul_right, inner_zero_right] at hp
    have hh (i : Fin N) : inner ℝ (K (Pi.single k (1 : ℝ))) (v i) = h i k :=
      (real_inner_comm _ _).trans (hcoord i k).symm
    simp_rw [hh, hparentScore] at hp
    simpa only [mul_comm] using hp
  have hzero (i : Fin N) (hi : i ∉ I) : h i = 0 := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
  have hfullchild : ∀ k : Fin q, ∑ i : Fin N, h i k * Real.exp
      (ell i + inner ℝ (v i) computed + ∑ l, h i l * child l) = 0 := by
    exact (deletion N q h (fun i => ell i + inner ℝ (v i) computed) child I hzero).mpr hchild
  rcases hbasis with ⟨hbase, hbound⟩
  have hdist := transport N d q h K v ell ideal computed idealNormal child A B
    hA hB hinter hbase hbound hv hideal hfullchild
  rw [← hdecomp] at hdist
  exact ⟨hideal, hfullchild, hdist⟩

#print axioms convexNormalRootTransition

end Conway.Proofs
