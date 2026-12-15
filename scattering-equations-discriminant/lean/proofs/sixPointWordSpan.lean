import ConwayLane.DoubleCopy.Lemmas

open Submodule

set_option maxHeartbeats 2400000 in
set_option linter.unusedSimpArgs false in
theorem Conway.Proofs.sixPointWordSpan : Conway.Targets.sixPointWordSpan := by
  intro R T _ _ _ x y z A B C D E F G P Q S U V W H
  intro uA uB uC uD uE uF uG uP uQ uS uU uN h1 h2 h3 words
  let V0 := Submodule.span R words
  let M := T ⧸ V0
  let shift (f : T →ₗ[R] M) (d : T) := f.comp (LinearMap.mulLeft R d)
  let good (f : T →ₗ[R] M) := ∀ t ∈ words, f t = 0
  have step (f : T →ₗ[R] M) (hf : good f) :
      f 1 = 0 ∧ good (shift f x) ∧ good (shift f y) ∧ good (shift f z) := by
    simp only [good,words,Set.forall_mem_insert,Set.forall_mem_singleton,map_sub,sub_eq_zero] at hf
    simp only [mul_assoc] at hf
    obtain ⟨wa,wb,wc,wd,we,wf⟩ := hf
    have rxy : (A+B+C) • f (x*(y*z)) + D • f (x*(y)) = 0 := by
      have hh := congrArg f (congrArg (fun l : T => l * (x*(y))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simp only [← wa,← wb,← wc,← wd,← we,← wf,add_smul,mul_assoc,mul_comm,mul_left_comm] at hh ⊢
      exact hh
    have rxz : (A+B+C) • f (x*(y*z)) + D • f (x*(z)) = 0 := by
      have hh := congrArg f (congrArg (fun l : T => l * (x*(z))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simp only [← wa,← wb,← wc,← wd,← we,← wf,add_smul,mul_assoc,mul_comm,mul_left_comm] at hh ⊢
      exact hh
    have ryz : (A+B+C) • f (x*(y*z)) + D • f (y*(z)) = 0 := by
      have hh := congrArg f (congrArg (fun l : T => l * (y*(z))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simp only [← wa,← wb,← wc,← wd,← we,← wf,add_smul,mul_assoc,mul_comm,mul_left_comm] at hh ⊢
      exact hh
    have wxyz : f (x*(y*z)) = 0 := by
      apply uN.smul_eq_zero.mp
      have hh := congrArg f h3
      simp only [map_add,map_smul,map_zero,mul_assoc] at hh
      calc
        _ = D • (U • f (x*(y*z)) + V • f (x*y) + W • f (x*z) + H • f (y*z)) -
              V • ((A+B+C) • f (x*(y*z)) + D • f (x*y)) -
              W • ((A+B+C) • f (x*(y*z)) + D • f (x*z)) -
              H • ((A+B+C) • f (x*(y*z)) + D • f (y*z)) := by module
        _ = 0 := by rw [hh,rxy,rxz,ryz]; simp
    have wxy : f (x*(y)) = 0 := uD.smul_eq_zero.mp (by simpa [wxyz] using rxy)
    have wxz : f (x*(z)) = 0 := uD.smul_eq_zero.mp (by simpa [wxyz] using rxz)
    have wyz : f (y*(z)) = 0 := uD.smul_eq_zero.mp (by simpa [wxyz] using ryz)
    have wxxy : f (x*(x*(y))) = 0 := wa.symm.trans wxyz
    have wxxz : f (x*(x*(z))) = 0 := wb.symm.trans wxyz
    have wxyy : f (x*(y*(y))) = 0 := wc.symm.trans wxyz
    have wyyz : f (y*(y*(z))) = 0 := wd.symm.trans wxyz
    have wxzz : f (x*(z*(z))) = 0 := we.symm.trans wxyz
    have wyzz : f (y*(z*(z))) = 0 := wf.symm.trans wxyz
    have wxx : f (x*(x)) = 0 := by
      apply uP.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x)) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxy,wxxz,wxyz,wxy,wxz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wyy : f (y*(y)) = 0 := by
      apply uQ.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y)) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyy,wxyz,wyyz,wxy,wyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wzz : f (z*(z)) = 0 := by
      apply uS.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (z)) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyz,wxzz,wyzz,wxz,wyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wx : f (x) = 0 := by
      apply uD.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x)) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxx,wxy,wxz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wy : f (y) = 0 := by
      apply uD.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y)) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxy,wyy,wyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wz : f (z) = 0 := by
      apply uD.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (z)) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxz,wyz,wzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have one : f (1) = 0 := by
      apply uD.smul_eq_zero.mp
      have hh := congrArg f h1
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wx,wy,wz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxxyz : f (x*(x*(y*(z)))) = 0 := by
      apply uU.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x)) h3)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxy,wxxz,wxyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxyyz : f (x*(y*(y*(z)))) = 0 := by
      apply uU.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y)) h3)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyy,wxyz,wyyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxyzz : f (x*(y*(z*(z)))) = 0 := by
      apply uU.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (z)) h3)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyz,wxzz,wyzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxxyy : f (x*(x*(y*(y)))) = 0 := by
      apply uE.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(y))) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxyz,wxyyz,wxxy,wxyy,wxyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxxzz : f (x*(x*(z*(z)))) = 0 := by
      apply uF.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(z))) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxyz,wxyzz,wxxz,wxyz,wxzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wyyzz : f (y*(y*(z*(z)))) = 0 := by
      apply uG.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y*(z))) h2)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyyz,wxyzz,wxyz,wyyz,wyzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxxxy : f (x*(x*(x*(y)))) = 0 := by
      apply uA.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(x*(y)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxyy,wxxyz,wxxy,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxxxz : f (x*(x*(x*(z)))) = 0 := by
      apply uA.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(x*(z)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxyz,wxxzz,wxxz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxyyy : f (x*(y*(y*(y)))) = 0 := by
      apply uB.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(y*(y)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxyy,wxyyz,wxyy,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wyyyz : f (y*(y*(y*(z)))) = 0 := by
      apply uB.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y*(y*(z)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyyz,wyyzz,wyyz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wxzzz : f (x*(z*(z*(z)))) = 0 := by
      apply uC.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (x*(z*(z)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxxzz,wxyzz,wxzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    have wyzzz : f (y*(z*(z*(z)))) = 0 := by
      apply uC.smul_eq_zero.mp
      have hh := congrArg f (congrArg (fun l : T => l * (y*(z*(z)))) h1)
      simp only [add_mul,smul_mul_assoc,one_mul,zero_mul,map_add,map_smul,map_zero] at hh
      try simp only [mul_comm,mul_left_comm,mul_assoc] at hh ⊢
      simpa only [wxyzz,wyyzz,wyzz,smul_zero,add_zero,zero_add,mul_assoc,mul_comm,mul_left_comm] using hh
    refine ⟨one,?_,?_,?_⟩
    · simp only [good,words,Set.forall_mem_insert,Set.forall_mem_singleton,shift,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_sub,map_sub,mul_comm,mul_assoc,mul_left_comm,wxxyz,wxxxy,wxxxz,wxxyy,wxyyz,wxxzz,wxyzz,sub_self,and_self]
    · simp only [good,words,Set.forall_mem_insert,Set.forall_mem_singleton,shift,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_sub,map_sub,mul_comm,mul_assoc,mul_left_comm,wxyyz,wxxyy,wxxyz,wxyyy,wyyyz,wxyzz,wyyzz,sub_self,and_self]
    · simp only [good,words,Set.forall_mem_insert,Set.forall_mem_singleton,shift,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_sub,map_sub,mul_comm,mul_assoc,mul_left_comm,wxyzz,wxxyz,wxxzz,wxyyz,wyyzz,wxzzz,wyzzz,sub_self,and_self]
  have shifts (a : T) (ha : a ∈ Algebra.adjoin R ({x,y,z} : Set T)) :
      ∀ f : T →ₗ[R] M, good f → good (shift f a) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      intro f hf
      rcases ha with rfl | rfl | rfl
      · exact (step f hf).2.1
      · exact (step f hf).2.2.1
      · exact (step f hf).2.2.2
    | algebraMap r =>
      intro f hf t ht
      change f (algebraMap R T r * t) = 0
      rw [← Algebra.smul_def,map_smul,hf t ht,smul_zero]
    | add a b _ _ ia ib =>
      intro f hf t ht
      change f ((a+b)*t) = 0
      rw [add_mul,map_add]
      exact (congrArg₂ (· + ·) (ia f hf t ht) (ib f hf t ht)).trans (zero_add _)
    | mul a b _ _ ia ib =>
      intro f hf t ht
      change f (a*b*t) = 0
      rw [mul_assoc]
      exact ib _ (ia f hf) t ht
  intro v hv
  have hg : good V0.mkQ := by
    intro t ht
    exact (Submodule.Quotient.mk_eq_zero V0).mpr (Submodule.subset_span ht)
  have he := (step _ (shifts v hv V0.mkQ hg)).1
  change V0.mkQ (v*1) = 0 at he
  rw [mul_one] at he
  exact (Submodule.Quotient.mk_eq_zero V0).mp he

