import ConwayLane.Nla.Lemmas

open scoped BigOperators

set_option maxHeartbeats 2000000

theorem Conway.Proofs.convexFixedBackendResponses
    (matrixContract : Conway.Targets.convexBitMatrixInverse)
    (objectiveContract : Conway.Targets.convexShiftedObjectiveApproximation)
    (evaluationContract : Conway.Targets.convexBitEvaluation)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding) :
    Conway.Targets.convexFixedBackendResponses := by
  classical
  refine ⟨?_,?_,?_⟩
  · obtain ⟨R,C,k,program,hprogram⟩ := matrixContract
    dsimp only at hprogram
    choose inverse steps hrun htime hinverse using hprogram
    refine ⟨R,C,k,program,(fun n A => (decide (A.det ≠ 0),inverse n A,steps n A)),?_⟩
    intro n A
    dsimp only
    have hr : Conway.Shared.convexBitRuns R program
        (Conway.Shared.convexBinaryCodec [n] []
          ((List.finRange n).flatMap (fun i => (List.finRange n).map (A i))))
        (Conway.Shared.convexBinaryCodec [if decide (A.det ≠ 0) then 1 else 0,n] []
          ((List.finRange n).flatMap (fun i => (List.finRange n).map (inverse n A i))))
        (steps n A) := by
      by_cases hz : A.det = 0 <;> simpa [hz] using hrun n A
    refine ⟨by simp,hinverse n A,hr,htime n A,?_⟩
    exact (analytic.1 R program _ _ _ hr).trans (Nat.add_le_add_left (htime n A) _)
  · obtain ⟨R,C,k,program,hprogram⟩ := objectiveContract
    have total (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) :
        ∃ (z : Fin q → ℚ) (steps : ℕ),
          (0 < n ∧ (∀ i, 0 < weights i) ∧
            (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
              (Set.range (fun i j => (h i j : ℝ))))) →
          let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
            ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
              List.ofFn weights ++ List.ofFn shift)
          Conway.Shared.convexBitRuns R program input
            (Conway.Shared.convexBinaryCodec [q] [] (List.ofFn z)) steps ∧
          steps ≤ C*(input.length+precision+1)^k ∧
          ∀ y : Fin q → ℝ,
            Conway.Shared.convexShiftedObjective n q h weights shift (fun j => (z j : ℝ)) ≤
              Conway.Shared.convexShiftedObjective n q h weights shift y + 1/(2 : ℝ)^precision := by
      by_cases hv : 0 < n ∧ (∀ i, 0 < weights i) ∧
          (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
            (Set.range (fun i j => (h i j : ℝ))))
      · obtain ⟨z,steps,hr,ht,hacc⟩ := hprogram n q precision h weights shift hv.1 hv.2.1 hv.2.2
        refine ⟨z,steps,fun _ => ⟨hr,ht,?_⟩⟩
        simpa only [Conway.Shared.convexShiftedObjective] using hacc
      · exact ⟨0,0,fun hvalid => False.elim (hv hvalid)⟩
    choose point steps hspec using total
    refine ⟨R,C,k,program,(fun n q precision h weights shift =>
      (point n q precision h weights shift,steps n q precision h weights shift)),?_⟩
    intro n q precision h weights shift hn hw hzero
    dsimp only
    obtain ⟨hr,ht,hacc⟩ := hspec n q precision h weights shift ⟨hn,hw,hzero⟩
    exact ⟨hr,ht,(analytic.1 R program _ _ _ hr).trans (Nat.add_le_add_left ht _),hacc⟩
  · obtain ⟨R,C,k,program,hprogram⟩ := evaluationContract
    have total (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ) :
        ∃ (value : ℚ) (gradient : Fin q → ℚ) (probability : Fin n → ℚ) (steps : ℕ),
          (0 < n ∧ ∀ i, 0 < weights i) →
          let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
            ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
              List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
          let score : Fin n → ℝ := fun i => (shift i : ℝ) +
            ∑ j, (h i j : ℝ)*(z j : ℝ)
          let mass : ℝ := ∑ i, (weights i : ℝ)*Real.exp (score i)
          Conway.Shared.convexBitRuns R program input
            (Conway.Shared.convexBinaryCodec [q+1,n] []
              (value :: (List.ofFn gradient ++ List.ofFn probability))) steps ∧
          steps ≤ C*(input.length+precision+1)^k ∧
          abs ((value : ℝ)-Real.log mass) ≤ 1/(2 : ℝ)^precision ∧
          (∀ j, abs ((gradient j : ℝ)-
            (∑ i, (weights i : ℝ)*Real.exp (score i)*(h i j : ℝ))/mass) ≤
              1/(2 : ℝ)^precision) ∧
          ∀ i, abs ((probability i : ℝ)-(weights i : ℝ)*Real.exp (score i)/mass) ≤
            1/(2 : ℝ)^precision := by
      by_cases hv : 0 < n ∧ ∀ i, 0 < weights i
      · obtain ⟨value,gradient,probability,steps,hspec⟩ :=
          hprogram n q precision h weights shift z hv.1 hv.2
        exact ⟨value,gradient,probability,steps,fun _ => hspec⟩
      · exact ⟨0,0,0,0,fun hvalid => False.elim (hv hvalid)⟩
    choose value gradient probability steps hspec using total
    refine ⟨R,C,k,program,(fun n q precision h weights shift z =>
      (value n q precision h weights shift z,gradient n q precision h weights shift z,
        probability n q precision h weights shift z,steps n q precision h weights shift z)),?_⟩
    intro n q precision h weights shift z hn hw
    dsimp only
    obtain ⟨hr,ht,hvalue,hgradient,hprobability⟩ := hspec n q precision h weights shift z ⟨hn,hw⟩
    exact ⟨hr,ht,(analytic.1 R program _ _ _ hr).trans (Nat.add_le_add_left ht _),
      hvalue,hgradient,hprobability⟩

#print axioms Conway.Proofs.convexFixedBackendResponses
