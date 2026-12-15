import ConwayLane.DoubleCopy.Lemmas

open Polynomial

private theorem axiomSixDual (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (x y : T) (p q r s d t a b c e k u : K) (hu : u*(1-t*(p*t+q))=1)
    (hy : y^2 = p • x^2 + r • x + d • (1:T) + (q • x + s • (1:T))*y)
    (hx : x^3 = a • x^2 + c • x + k • (1:T) + (t • x^2 + b • x + e • (1:T))*y)
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ v : Fin 6 → K, nf v = v 0 • (1:T) + v 1 • x + v 2 • x^2 +
       (v 3 • (1:T) + v 4 • x + v 5 • x^2)*y)
    (φ : T →ₗ[K] K) (ev : ∀ v : Fin 6 → K, φ (nf v) = v 5) :
    ∀ h : T, (∀ j : T, φ (h*j) = 0) → h = 0 := by
  have val (w : Fin 6 → K) := (congrArg φ (form w)).symm.trans (ev w)
  have h0 : φ 1 = 0 := by simpa using val ![1,0,0,0,0,0]
  have h1 : φ x = 0 := by simpa using val ![0,1,0,0,0,0]
  have h2 : φ (x^2) = 0 := by simpa using val ![0,0,1,0,0,0]
  have h3 : φ y = 0 := by simpa using val ![0,0,0,1,0,0]
  have h4 : φ (x*y) = 0 := by simpa using val ![0,0,0,0,1,0]
  have h5 : φ (x^2*y) = 1 := by simpa using val ![0,0,0,0,0,1]
  have h6 : φ (x^3) = t := by
    rw [hx]
    simp [add_mul,h0,h1,h2,h3,h4,h5]
  have h7 : φ (y^2) = 0 := by
    rw [hy]
    simp [add_mul,h0,h1,h2,h3,h4]
  have h8 : φ (x*y^2) = p*t+q := by
    rw [hy, show x*(p • x^2 + r • x + d • (1:T) + (q • x + s • (1:T))*y) =
      p • x^3 + r • x^2 + d • x + q • (x^2*y) + s • (x*y) by
        simp only [Algebra.smul_def]; ring]
    simp [h6,h5,h2,h1,h4]
  have zero (i j : K) (a1 : i*t+j=0) (a2 : i+j*(p*t+q)=0) : i=0 ∧ j=0 := by
    have i0 : i=0 := by
      linear_combination u*a2-u*(p*t+q)*a1-i*hu
    exact ⟨i0, by simpa [i0] using a1⟩
  intro h van
  obtain ⟨v,rfl⟩ := nf.surjective h
  have e5 : v 5 = 0 := by simpa [ev] using van 1
  have fm : nf v = v 0 • (1:T) + v 1 • x + v 2 • x^2 + (v 3 • (1:T) + v 4 • x)*y := by
    simp [form, e5]
  obtain ⟨e2,e4⟩ := zero (v 2) (v 4) (by
    have eq : nf v * x = v 0 • x + v 1 • x^2 + v 2 • x^3 + v 3 • (x*y) + v 4 • (x^2*y) := by
      rw [fm]; simp only [Algebra.smul_def]; ring
    simpa [eq,h1,h2,h6,h4,h5] using van x) (by
    have eq : nf v * y = v 0 • y + v 1 • (x*y) + v 2 • (x^2*y) + v 3 • y^2 + v 4 • (x*y^2) := by
      rw [fm]; simp only [Algebra.smul_def]; ring
    simpa [eq,h3,h4,h5,h7,h8] using van y)
  have fn : nf v = v 0 • (1:T) + v 1 • x + v 3 • y := by
    rw [fm]; simp [e2,e4]
  obtain ⟨e1,e3⟩ := zero (v 1) (v 3) (by
    have eq : nf v * x^2 = v 0 • x^2 + v 1 • x^3 + v 3 • (x^2*y) := by
      rw [fn]; simp only [Algebra.smul_def]; ring
    have H := van (x^2)
    rw [eq] at H
    simpa [h2,h6,h5] using H) (by
    have eq : nf v * (x*y) = v 0 • (x*y) + v 1 • (x^2*y) + v 3 • (x*y^2) := by
      rw [fn]; simp only [Algebra.smul_def]; ring
    simpa [eq,h4,h5,h8] using van (x*y))
  have e0 : v 0 = 0 := by
    have H := van (x^2*y)
    rw [fn,e1,e3,zero_smul,zero_smul,add_zero,add_zero,smul_mul_assoc,one_mul,map_smul,h5,smul_eq_mul,mul_one] at H
    exact H
  simp [fn,e0,e1,e3]

set_option maxHeartbeats 1800000 in
private theorem axiomSixNormal (K : Type) [Field K]
    (f g : Polynomial (Polynomial K))
    (hdiv : ∀ h : Polynomial (Polynomial K), ∃! z : Polynomial K × Polynomial K,
      z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
      ∃ m n : Polynomial (Polynomial K),
        h = Polynomial.C z.1 + Polynomial.C z.2 * Polynomial.X + f*m + g*n) :
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    ∃ nf : (Fin 6 → K) ≃ₗ[K] T,
      (∀ v : Fin 6 → K, nf v = v 0 • (1:T) + v 1 • x + v 2 • x^2 +
         (v 3 • (1:T) + v 4 • x + v 5 • x^2)*y) ∧
      (∀ v w : Polynomial K, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
        nf.symm (Ideal.Quotient.mk I (Polynomial.C v + Polynomial.C w * Polynomial.X)) 5 = w.coeff 2) := by
  intro I T x y
  let mk := Ideal.Quotient.mk I
  let rd (v : Fin 6 → K) := (C (v 0) + C (v 1)*X + C (v 2)*X^2,
     C (v 3) + C (v 4)*X + C (v 5)*X^2)
  let rr (w : Polynomial K × Polynomial K) := C w.1 + C w.2 * X
  let back (w : Polynomial K × Polynomial K) : Fin 6 → K :=
    ![w.1.coeff 0, w.1.coeff 1, w.1.coeff 2, w.2.coeff 0, w.2.coeff 1, w.2.coeff 2]
  have backrd (v : Fin 6 → K) : back (rd v) = v := by
    funext i
    fin_cases i <;> simp [back,rd,coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_X_pow]
  have expand (v : Polynomial K) (hv : v.natDegree ≤ 2) :
      C (v.coeff 0) + C (v.coeff 1)*X + C (v.coeff 2)*X^2 = v := by
    have H := v.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
    simpa [Finset.sum_range_succ] using H.symm
  have rdback (v w : Polynomial K) (hv : v.natDegree ≤ 2) (hw : w.natDegree ≤ 2) :
      rd (back (v,w)) = (v,w) := by
    simp [rd,back,expand v hv,expand w hw]
  let lin : (Fin 6 → K) →ₗ[K] T :=
    { toFun := fun v => v 0 • (1:T) + v 1 • x + v 2 • x^2 +
         (v 3 • (1:T) + v 4 • x + v 5 • x^2)*y
      map_add' := by
        intro b c
        simp only [Pi.add_apply, add_smul, add_mul]; abel
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]
        rw [←smul_mul_assoc]
        simp only [smul_add, smul_smul] }
  have mkC (a : K) : mk (C (C a)) = algebraMap K T a :=
    Ideal.Quotient.mk_algebraMap K I a
  have sm (a : K) (h : T) : a • h = algebraMap K T a * h := Algebra.smul_def a h
  have sm1 (a : K) : a • (1:T) = algebraMap K T a := (sm a 1).trans (mul_one (algebraMap K T a))
  have conv (v : Fin 6 → K) : mk (rr (rd v)) = lin v := by
    change _ = v 0 • (1:T) + v 1 • x + v 2 • x^2 + (v 3 • (1:T) + v 4 • x + v 5 • x^2)*y
    rw [sm1,sm1]
    simp only [rr,rd,map_add,map_mul,map_pow,mkC,sm]
    rfl
  have rel (h : Polynomial (Polynomial K)) (z : Polynomial K × Polynomial K) :
      mk h = mk (rr z) ↔ ∃ m n : Polynomial (Polynomial K), h = rr z + f*m + g*n := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_pair]
    constructor
    · rintro ⟨m,n,h0⟩
      exact ⟨m,n,by linear_combination -h0⟩
    · rintro ⟨m,n,h0⟩
      exact ⟨m,n,by linear_combination -h0⟩
  have inj : Function.Injective lin := by
    intro v w eq
    change lin v = lin w at eq
    rw [←conv,←conv] at eq
    have bd (s : Fin 6 → K) : (rd s).1.natDegree ≤ 2 ∧ (rd s).2.natDegree ≤ 2 := by
      dsimp [rd]; constructor <;> compute_degree
    have E := (hdiv (rr (rd v))).unique (y₁ := rd v) (y₂ := rd w)
      ⟨(bd v).1,(bd v).2,(rel _ _).mp rfl⟩ ⟨(bd w).1,(bd w).2,(rel _ _).mp eq⟩
    exact (backrd v).symm.trans ((congrArg back E).trans (backrd w))
  have sur : Function.Surjective lin := by
    intro v
    obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) v
    obtain ⟨⟨a,b⟩,⟨da,db,eq⟩,_⟩ := hdiv h
    refine ⟨back (a,b), ?_⟩
    rw [←conv,rdback _ _ da db]
    exact ((rel _ _).mpr eq).symm
  let nf := LinearEquiv.ofBijective lin ⟨inj,sur⟩
  refine ⟨nf,fun _ => rfl,?_⟩
  intro v w hv hw
  have eq : nf (back (v,w)) = mk (rr (v,w)) := by
    change lin _ = _
    rw [←conv,rdback v w hv hw]
  change nf.symm (mk (rr (v,w))) 5 = _
  rw [←eq, nf.symm_apply_apply]
  rfl

set_option maxHeartbeats 1500000 in
private theorem axiomSixMeasurements (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (φ : T →ₗ[K] K)
    (perfect : ∀ h : T, (∀ j : T, φ (h*j) = 0) → h = 0)
    (word : Fin 6 → T)
    (full : ∀ j : T, j ∈ Submodule.span K (Set.range word))
    (v l : T) (unit : IsUnit (v*l)) (D : K) (unitD : IsUnit D) :
    let ρ := fun h : T => φ (v*l*h) / D
    ∃ recov : (Fin 6 → K) ≃ₗ[K] T,
      (∀ h : T, ∀ i : Fin 6, recov.symm h i = φ (word i*l*h) / D) ∧
      (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
      (∀ u w : Fin 6 → K, ρ (recov u * recov w) =
        ∑ i : Fin 6, ∑ j : Fin 6, u i * w j *
          ρ (recov (Pi.single i 1) * recov (Pi.single j 1))) := by
  intro ρ
  let _ : FiniteDimensional K T := Module.Finite.of_surjective nf.toLinearMap nf.surjective
  let read : T →ₗ[K] (Fin 6 → K) := LinearMap.pi fun i =>
    D⁻¹ • φ.comp (LinearMap.mulLeft K (word i*l))
  have read_apply (h : T) (i : Fin 6) : read h i = φ (word i*l*h) / D := by
    change D⁻¹ * _ = _
    rw [div_eq_mul_inv,mul_comm]
    rfl
  have zero (h : T) (he : read h = 0) : h = 0 := by
    have hh : l*h = 0 := by
      apply perfect
      intro j
      induction full j using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        have heq : read h i = 0 := by rw [he]; rfl
        rw [read_apply, div_eq_iff unitD.ne_zero, zero_mul] at heq
        rwa [show l*h*word i=word i*l*h by ring]
      | zero => simp
      | add i j _ _ hi hj => rw [mul_add,map_add,hi,hj,zero_add]
      | smul a i _ hi => rw [mul_smul_comm,map_smul,hi,smul_zero]
    exact (IsUnit.mul_iff.mp unit).2.mul_right_inj.mp (by rw [hh,mul_zero])
  have inj : Function.Injective read := by
    intro a b h
    exact sub_eq_zero.mp (zero (a-b) (by rw [map_sub,h,sub_self]))
  have sur : Function.Surjective read :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank nf.finrank_eq.symm).mp inj
  let recov := (LinearEquiv.ofBijective read ⟨inj,sur⟩).symm
  refine ⟨recov,read_apply,?_,?_⟩
  · intro h vanish
    apply unit.mul_right_inj.mp
    rw [mul_zero]
    apply perfect
    intro j
    have eq := vanish j
    dsimp [ρ] at eq
    rwa [div_eq_iff unitD.ne_zero,zero_mul,←mul_assoc] at eq
  · intro u w
    have expand (b : Fin 6 → K) :
        recov b = ∑ i, b i • recov (Pi.single i 1) := by
      simp only [←map_smul,←map_sum]
      apply congrArg recov
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    unfold ρ
    rw [expand u,expand w,Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum, Finset.sum_div, smul_mul_assoc,
      mul_smul_comm, map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

set_option maxHeartbeats 1000000 in
private theorem axiomSixWordResult (words : Conway.Targets.sixPointWordSpan)
    (K T : Type) [Field K] [CommRing T] [Algebra K T] (x y : T)
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ v : Fin 6 → K, nf v = v 0 • (1:T) + v 1 • x + v 2 • x^2 +
       (v 3 • (1:T) + v 4 • x + v 5 • x^2)*y)
    (φ : T →ₗ[K] K)
    (perfect : ∀ h : T, (∀ j : T, φ (h*j) = 0) → h = 0) :
    ∀ (z : T) (A B C D E F G P Q S U V W H : K),
      IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
      IsUnit P → IsUnit Q → IsUnit S → IsUnit U →
      IsUnit (D*U - (A+B+C)*(V+W+H)) →
      A • x + B • y + C • z + D • (1 : T) = 0 →
      E • (x*y) + F • (x*z) + G • (y*z) + P • x + Q • y + S • z = 0 →
      U • (x*y*z) + V • (x*y) + W • (x*z) + H • (y*z) = 0 →
      let v := x*y*z*(x-y)*(x-z)*(y-z)
      let l := (x-1)*(y-1)*(z-1)
      IsUnit (v*l) →
      let word : Fin 6 → T := ![x*y*z-y*z*z, -(x*y*z-y*y*z), -(x*y*z-x*z*z), x*y*z-x*x*z, x*y*z-x*y*y, -(x*y*z-x*x*y)]
      let path : Fin 6 → T := ![x*(x-y)*(y-z), x*(x-z)*(z-y), y*(y-x)*(x-z), y*(y-z)*(z-x), z*(z-x)*(x-y), z*(z-y)*(y-x)]
      let ρ := fun h : T => φ (v*l*h) / (A*E*U)
      ∃ recov : (Fin 6 → K) ≃ₗ[K] T,
        (∀ h : T, ∀ i : Fin 6,
          recov.symm h i = φ (word i*l*h) / (A*E*U)) ∧
        (∀ h : T, ∀ i : Fin 6, recov.symm (path i * h) i = ρ h) ∧
        (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
        (∀ u v : Fin 6 → K, ρ (recov u * recov v) =
          ∑ i : Fin 6, ∑ j : Fin 6, u i * v j *
            ρ (recov (Pi.single i 1) * recov (Pi.single j 1))) := by
  intro z A B C D E F G P Q S U V W H uA uB uC uD uE uF uG uP uQ uS uU uN h1 h2 h3 v l hv word path ρ
  have full (j : T) : j ∈ Submodule.span K (Set.range word) := by
    have ja : j ∈ Algebra.adjoin K ({x,y,z} : Set T) := by
      obtain ⟨v,rfl⟩ := nf.surjective j
      let Z := Algebra.adjoin K ({x,y,z} : Set T)
      have X0 : x ∈ Z := Algebra.subset_adjoin (by simp)
      have Y0 : y ∈ Z := Algebra.subset_adjoin (by simp)
      have X2 : x^2 ∈ Z := Z.pow_mem X0 2
      rw [form]
      exact Z.add_mem (Z.add_mem (Z.add_mem (Z.smul_mem Z.one_mem _) (Z.smul_mem X0 _))
        (Z.smul_mem X2 _)) (Z.mul_mem (Z.add_mem (Z.add_mem (Z.smul_mem Z.one_mem _)
          (Z.smul_mem X0 _)) (Z.smul_mem X2 _)) Y0)
    have jh := words K T x y z A B C D E F G P Q S U V W H uA uB uC uD uE uF uG uP uQ uS uU uN h1 h2 h3 j ja
    refine (Submodule.span_le.mpr ?_) jh
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Submodule.neg_mem_iff _).mp (Submodule.subset_span ⟨5,rfl⟩)
    · exact Submodule.subset_span ⟨3,rfl⟩
    · exact Submodule.subset_span ⟨4,rfl⟩
    · exact (Submodule.neg_mem_iff _).mp (Submodule.subset_span ⟨1,rfl⟩)
    · exact (Submodule.neg_mem_iff _).mp (Submodule.subset_span ⟨2,rfl⟩)
    · exact Submodule.subset_span ⟨0,rfl⟩
  obtain ⟨recov,hr,hp,hval⟩ :=
    axiomSixMeasurements K T nf φ perfect word full v l hv (A*E*U) ((uA.mul uE).mul uU)
  refine ⟨recov,hr,?_,hp,hval⟩
  intro h i
  have eq : word i * path i = v := by
    fin_cases i <;> simp [word,path,v] <;> ring
  rw [hr,show word i*l*(path i*h)=v*l*h by rw [← eq]; ring]

set_option maxHeartbeats 2400000 in
private theorem axiomSixNegMul {R : Type} [CommRing R] (m n o v : R)
    (h : m - n + -o * v = 0) : m = n + o*v := by
  rw [neg_mul, ← sub_eq_add_neg, sub_sub] at h
  exact sub_eq_zero.mp h

theorem Conway.Proofs.sixPointResidueProduct :
    Conway.Targets.sixPointCriticalFrame → Conway.Targets.sixPointWordSpan →
      Conway.Targets.sixPointResidueProduct := by
  intro frame words K _ p q r s d t a b c e k u hu f0 f1 g0 g1 f g I T x y
  obtain ⟨nf,form,coef⟩ := axiomSixNormal K f g (frame K p q r s d t a b c e k u hu)
  let φ : T →ₗ[K] K := (LinearMap.proj 5).comp nf.symm.toLinearMap
  have ev (v : Fin 6 → K) : φ (nf v) = v 5 := by
    change nf.symm (nf v) 5 = v 5
    rw [nf.symm_apply_apply]
  have mkC (v : K) : (Ideal.Quotient.mk I) (C (C v)) = algebraMap K T v :=
    Ideal.Quotient.mk_algebraMap K I v
  have sm (w : K) (h : T) : w • h = algebraMap K T w * h := Algebra.smul_def w h
  have sm1 (w : K) : w • (1:T) = algebraMap K T w := (sm w 1).trans (mul_one (algebraMap K T w))
  have hy : y^2 = p • x^2 + r • x + d • (1:T) + (q • x + s • (1:T))*y := by
    have heq : Ideal.Quotient.mk I f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [f,f0,f1,map_sub,map_pow,map_mul,map_add,mkC] at heq
    rw [sm1,sm1]
    simp only [sm]
    exact sub_eq_zero.mp heq
  have hx : x^3 = a • x^2 + c • x + k • (1:T) + (t • x^2 + b • x + e • (1:T))*y := by
    have heq : Ideal.Quotient.mk I g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [g,g0,g1,map_sub,map_pow,map_mul,map_add,map_neg,mkC] at heq
    rw [sm1,sm1]
    simp only [sm]
    exact axiomSixNegMul (R := T) _ _ _ _ heq
  have perfect := axiomSixDual K T x y p q r s d t a b c e k u hu hy hx nf form φ ev
  exact ⟨φ,coef,perfect,axiomSixWordResult words K T x y nf form φ perfect⟩

