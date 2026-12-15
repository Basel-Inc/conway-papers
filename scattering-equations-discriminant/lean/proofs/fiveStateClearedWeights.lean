import ConwayLane.DoubleCopy.Lemmas
import Mathlib
set_option maxHeartbeats 10000000
theorem Conway.Proofs.fiveStateClearedWeights : Conway.Targets.fiveStateClearedWeights := by
  intro R _ ι o a b c S P p X Y Z F w k hp ho ha hb hc hw hP hf hspan q B
  let G := Algebra.adjoin R (Set.range P)
  have test (g : Fin 5 → R) (hg : g ∈ G) :
      ∃ (r : R) (v : Fin 5 → R) (t : R), g=r • (1 : Fin 5 → R)+S • v ∧ w v=t*S := by
    refine Algebra.adjoin_induction (R:=R) (s:=Set.range P)
      (p:=fun g _ => ∃ (r : R) (v : Fin 5 → R) (t : R), g=r • (1 : Fin 5 → R)+S • v ∧ w v=t*S)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i,rfl⟩
      obtain ⟨r,v,hv,hwv⟩ := hP i
      exact ⟨r,v,0,hv,by rw [hwv,zero_mul]⟩
    · intro r
      exact ⟨r,0,0,by rw [smul_zero,add_zero,Algebra.smul_def,mul_one],by simp⟩
    · rintro _ _ _ _ ⟨r,v,t,rfl,e⟩ ⟨r',v',t',rfl,e'⟩
      exact ⟨r+r',v+v',t+t',by rw [add_smul,smul_add]; abel,by rw [map_add,e,e',add_mul]⟩
    · rintro _ _ _ _ ⟨r,v,t,rfl,e⟩ ⟨r',v',t',rfl,e'⟩
      refine ⟨r*r',r • v'+r' • v+S • (v*v'),r*t'+r'*t+w (v*v'),?_,?_⟩
      · simp only [Algebra.smul_def,map_mul]; ring
      · rw [map_add,map_add,map_smul,map_smul,map_smul,e,e']
        simp only [smul_eq_mul]; ring
  have necessary (d : R) (hd : d • q ∈ G) : ∃ t : R, d*S=t*S^2 := by
    obtain ⟨r,v,t,eq,e⟩ := test _ hd
    have he := congrArg w eq
    dsimp only [q] at he
    simp only [map_smul,map_add,e,hw,smul_eq_mul,mul_zero,zero_add] at he
    refine ⟨t*Ring.inverse (w F),?_⟩
    calc
      d*S = Ring.inverse (w F)*(w F)*(d*S) := by rw [Ring.inverse_mul_cancel _ hf,one_mul]
      _ = Ring.inverse (w F)*(d*(S*w F)) := by ring
      _ = t*Ring.inverse (w F)*S^2 := by rw [he]; ring
  let L : (Fin 5 → R) →ₗ[R] (Fin 5 → R) := LinearMap.mul R (Fin 5 → R) (p*p)
  have back (g : Fin 5 → R) (hg : L g ∈ B) : g ∈ G := by
    have h : B ≤ G.toSubmodule.map L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i,j⟩,rfl⟩
      refine ⟨P i*P j,G.mul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) (Algebra.subset_adjoin ⟨j,rfl⟩),?_⟩
      change p*p*(P i*P j)=p*P i*(p*P j)
      ring
    obtain ⟨g',hg',e⟩ := h hg
    change p*p*g'=p*p*g at e
    have eny := (hp.mul hp).mul_left_cancel e
    rw [← eny]
    exact hg'
  have pair (i j : ι) : p*P i*(p*P j) ∈ B :=
    Submodule.subset_span (Set.mem_range.mpr ⟨(i,j),rfl⟩)
  have sufficient (d t : R) (hd : d*S=t*S^2) : d • (p*p*q) ∈ B := by
    obtain ⟨r,u,v,z,l,ef⟩ := hspan F
    have h0 := pair o o
    have h1 := pair o a
    have h2 := pair o b
    have h3 := pair o c
    have h4 := pair a a
    rw [ho,mul_one] at h0 h1 h2 h3
    rw [ha] at h1 h4
    rw [hb] at h2
    rw [hc] at h3
    have hh := B.add_mem (B.add_mem (B.add_mem (B.add_mem
      (B.smul_mem (d*k+t*S^2*r) h0) (B.smul_mem (t*S*u) h1))
      (B.smul_mem (t*S*v) h2)) (B.smul_mem (t*S*z) h3)) (B.smul_mem (t*l) h4)
    have goal : d • (p*p*q) =
        (d*k+t*S^2*r) • (p*p)+(t*S*u) • (p*(p*(S • X)))+
        (t*S*v) • (p*(p*(S • Y)))+(t*S*z) • (p*(p*(S • Z)))+
        (t*l) • (p*(S • X)*(p*(S • X))) := by
      dsimp only [q]
      rw [ef]
      ext i
      simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul]
      linear_combination (p i^2*(r+u*X i+v*Y i+z*Z i+l*X i^2))*hd
    rw [goal]
    exact hh
  intro d
  have down (h : d • (p*p*q) ∈ B) : d • q ∈ G := by
    apply back
    rw [map_smul]
    exact h
  exact ⟨⟨necessary d,fun ⟨t,h⟩ => down (sufficient d t h)⟩,
    ⟨fun h => necessary d (down h),fun ⟨t,h⟩ => sufficient d t h⟩⟩
