import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 900000 in
private theorem sixPointRep
    (K : Type) [Field K] (A B C D p q r s d t a b c e k : K) :
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
    ∀ (R : Type) [CommRing R] [Algebra K R] (u v w : R),
      (w = -(C⁻¹ • (A • u+B • v+D • (1:R))) ∧
       v^2 = p • u^2+r • u+d • (1:R)+(q • u+s • (1:R))*v ∧
       u^3 = a • u^2+c • u+k • (1:R)+(t • u^2+b • u+e • (1:R))*v) ↔
      ∃! φ : T →ₐ[K] R, φ x = u ∧ φ y = v ∧ φ z = w := by
  intro f0 f1 g0 g1 f g I T x y z R _ _ u v w
  let ev := Polynomial.aevalTower (Polynomial.aeval (R := K) u) v
  let π := Ideal.Quotient.mkₐ K I
  have val (φ : T →ₐ[K] R) (hu : φ x = u) (hv : φ y = v) : φ.comp π = ev := by
    apply (Polynomial.aevalAevalEquiv K R).symm.injective
    apply Prod.ext
    · change φ x = ev (Polynomial.C Polynomial.X)
      simp only [ev,Polynomial.aevalTower_C,Polynomial.aeval_X,hu]
    · change φ y = ev Polynomial.X
      simp only [ev,Polynomial.aevalTower_X,hv]
  have hf : ev f = v^2 - (p • u^2+r • u+d • (1:R)+(q • u+s • (1:R))*v) := by
    simp only [ev,f,f0,f1,map_add,map_mul,map_pow,map_sub,Polynomial.aevalTower_C,
      Polynomial.aevalTower_X,Polynomial.aeval_X,Polynomial.aeval_C,Algebra.smul_def,mul_one]
  have hg : ev g = u^3 - (a • u^2+c • u+k • (1:R)+(t • u^2+b • u+e • (1:R))*v) := by
    simp only [ev,g,g0,g1,map_add,map_mul,map_pow,map_neg,map_sub,Polynomial.aevalTower_C,
      Polynomial.aevalTower_X,Polynomial.aeval_X,Polynomial.aeval_C,Algebra.smul_def,mul_one]
    ring
  have vz (φ : T →ₐ[K] R) (hu : φ x = u) (hv : φ y = v) :
      φ z = -(C⁻¹ • (A • u+B • v+D • (1:R))) := by
    simp only [z,map_neg,map_smul,map_add,map_one,hu,hv]
  constructor
  · rintro ⟨hw,hv,hu⟩
    have ker : ∀ b, b ∈ I → ev b = 0 := by
      intro b hb
      obtain ⟨m,n,rfl⟩ := Ideal.mem_span_pair.mp hb
      simp only [map_add,map_mul,hf,hg,hu,hv,sub_self,mul_zero,add_zero]
    let φ := Ideal.Quotient.liftₐ I ev ker
    have comm : φ.comp π = ev := Ideal.Quotient.liftₐ_comp _ _ _
    have px : φ x = u := by
      change (φ.comp π) (Polynomial.C Polynomial.X) = u
      rw [comm]
      simp [ev]
    have py : φ y = v := by
      change (φ.comp π) Polynomial.X = v
      rw [comm]
      simp [ev]
    refine ⟨φ,⟨px,py,(vz φ px py).trans hw.symm⟩,?_⟩
    rintro ψ ⟨h1,h2,-⟩
    apply AlgHom.ext
    intro ξ
    obtain ⟨ξ,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I ξ
    change (ψ.comp π) ξ = (φ.comp π) ξ
    rw [comm,val ψ h1 h2]
  · rintro ⟨φ,⟨h1,h2,h3⟩,-⟩
    have ker (j) (hj : j ∈ I) : ev j = 0 := by
      rw [← val φ h1 h2,AlgHom.comp_apply]
      have hz : π j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      rw [hz,map_zero]
    refine ⟨h3.symm.trans (vz φ h1 h2),sub_eq_zero.mp ?_,sub_eq_zero.mp ?_⟩
    · rw [← hf]
      exact ker f (Ideal.subset_span (by simp))
    · rw [← hg]
      exact ker g (Ideal.subset_span (by simp))

set_option maxHeartbeats 1000000 in
private theorem evalBoth
    (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (C D a b c e p q r s t : K) (nc : C ≠ 0) (nd : D ≠ 0)
    (x y Z : T) (PB PC : Fin 6 → T) (M : Fin 6 → Fin 6 → K) :
    let ι := algebraMap K (TensorProduct K T T)
    let L := (Algebra.TensorProduct.includeLeft : T →ₐ[K] TensorProduct K T T)
    let J := (Algebra.TensorProduct.includeRight : T →ₐ[K] TensorProduct K T T)
    let D0 := ((L x)^2+L x*J x+(J x)^2-ι a*(L x+J x)-ι c-(ι t*(L x+J x)+ι b)*L y) *
      (L y+J y-ι q*J x-ι s)-(ι t*(J x)^2+ι b*J x+ι e)*(ι p*(L x+J x)+ι q*L y+ι r)
    L ((C * Ring.inverse D) • Z) *
      (∑ i, ∑ j, M j i • TensorProduct.tmul K (PB i) (PC j)) = D0 →
    ∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
      let i := algebraMap K Y
      let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
        (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
        (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
      l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
        (D/C) • Bez := by
  intro ι L J D0 ten Y _ _ l h i Bez
  let F := Algebra.TensorProduct.lift l h (fun _ _ => Commute.all _ _)
  have left (v : T) : F (L v) = l v := by
    simp only [F,L,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  have right (v : T) : F (J v) = h v := by
    simp only [F,J,Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  have sc (v : K) : F (ι v) = i v := F.commutes v
  have ft (u v : T) : F (TensorProduct.tmul K u v) = l u * h v := rfl
  have bez : F D0 = Bez := by
    simp only [D0,Bez,map_sub,map_add,map_mul,map_pow,left,right,sc]
  have eq := congrArg F ten
  simp only [map_mul,left,map_smul,map_sum,ft,bez,smul_mul_assoc] at eq
  rw [← eq,smul_smul,show D/C*(C * Ring.inverse D) = 1 by rw [Ring.inverse_eq_inv]; field_simp,one_smul]

private theorem pathsMatch
    (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (A B C E F G U V W H a b c e p q r s t : K) (x y z Z : T) :
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : K) =>
    if p j < q j ∧ p i < q i then a else 0
  let N := fun j i : Fin 6 =>
    -((H+before j i i2 i1 (E-A-B)+before j i i3 i1 (F-A-C)) *
      (W+before j i i1 i2 (E-A-B)+before j i i3 i2 (G-B-C)) *
      (V+before j i i1 i3 (F-A-C)+before j i i2 i3 (G-B-C)))
  let Bp : Fin 6 → T := ![x*(x-y)*(y-z)*(z-1),x*(x-z)*(z-y)*(y-1),y*(y-x)*(x-z)*(z-1),y*(y-z)*(z-x)*(x-1),z*(z-x)*(x-y)*(y-1),z*(z-y)*(y-x)*(x-1)]
  let Cp : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
  let PB0 := fun i => Ring.inverse (Bp i)
  let PC0 := fun i => Ring.inverse (Cp i)
  (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Z * (∑ j : Fin 6, ∑ k : Fin 6, N k j • (l (PB0 j) * h (PC0 k))) =
          (A*B*U*F/C) • Bez) →
    let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
    let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
    let PB := fun i : Fin 6 => Ring.inverse (path i * endpt i)
    let PC := fun i : Fin 6 => Ring.inverse (path i)
    let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
    let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
      if rank i l < rank i h ∧ rank j l < rank j h then w else 0
    let M := fun j i : Fin 6 =>
      -((H + pre i j 1 0 (E-A-B) + pre i j 2 0 (F-A-C)) *
        (W + pre i j 0 1 (E-A-B) + pre i j 2 1 (G-B-C)) *
        (V + pre i j 0 2 (F-A-C) + pre i j 1 2 (G-B-C)))
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) := by
  intro i1 i2 i3 before N Bp Cp PB0 PC0 hs path endpt PB PC rank pre M
  have m1 : i1 = fun j => rank j 0 := by funext j; fin_cases j <;> rfl
  have m2 : i2 = fun j => rank j 1 := by funext j; fin_cases j <;> rfl
  have m3 : i3 = fun j => rank j 2 := by funext j; fin_cases j <;> rfl
  have em : N = M := by
    funext j i
    simp only [N,M,before,pre,m1,m2,m3,and_comm]
  have eb : PB0 = PB := by funext j; fin_cases j <;> rfl
  have ec : PC0 = PC := rfl
  rw [em,eb,ec] at hs
  exact hs

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 2600 in
private theorem viaCyclic (cyc : Conway.Targets.sixPointCyclicCoevaluation)
    (K : Type) [Field K] (A B C D E F G P Q S U V W H p q r s d t a b c e k : K)
    (h1 : IsUnit A)
    (h2 : IsUnit B)
    (h3 : IsUnit C)
    (h4 : IsUnit D)
    (h5 : IsUnit E)
    (h6 : IsUnit F)
    (h7 : IsUnit G)
    (h8 : IsUnit P)
    (h9 : IsUnit Q)
    (h10 : IsUnit S)
    (h11 : IsUnit U)
    (h12 : IsUnit (D*U-(A+B+C)*(V+W+H)))
    (h13 : IsUnit V)
    (h14 : IsUnit W)
    (h15 : IsUnit H)
    (h16 : IsUnit (A+B-E))
    (h17 : IsUnit (A+C-F))
    (h18 : IsUnit (B+C-G))
    (h19 : IsUnit (A+B+C+D))
    (h20 : IsUnit (P+E+F-2*A))
    (h21 : IsUnit (Q+E+G-2*B))
    (h22 : IsUnit (S+F+G-2*C))
    (h23 : IsUnit (U+V-E))
    (h24 : IsUnit (U+W-F))
    (h25 : IsUnit (U+H-G))
    (jS : S = 2*(A+B+C+D)-E-F-G-P-Q)
    (jU : U = E+F+G-A-B-C)
    (jV : V = E+P+Q-A-B-D)
    (jW : W = F+P+S-A-C-D)
    (jH : H = G+Q+S-B-C-D)
    (jp : p = Ring.inverse (B*G) * (-A*F))
    (jq : q = Ring.inverse (B*G) * (C*E-B*F-A*G))
    (jr : r = Ring.inverse (B*G) * (C*P-D*F-A*S))
    (js : s = Ring.inverse (B*G) * (C*Q-D*G-B*S))
    (jd : d = Ring.inverse (B*G) * (-D*S))
    (jt : t = Ring.inverse (A*F) * (C*E-B*F))
    (ja : a = Ring.inverse (A*B*U*F) * (A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F))
    (jb : b = Ring.inverse (A*B*U*F) * (B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*Q-D*G-B*S)+H*(C*E-B*F-A*G))))
    (jc : c = Ring.inverse (A*B*U*F) * (B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S)))
    (je : e = Ring.inverse (A*B*U*F) * (B*G*H*D+B*H*(C*Q-D*G-B*S)))
    (jk : k = Ring.inverse (A*B*U*F) * (-B*H*D*S)) :
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
    let Z := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
    let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
    let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
    let PB := fun i : Fin 6 => Ring.inverse (path i * endpt i)
    let PC := fun i : Fin 6 => Ring.inverse (path i)
    let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
    let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
      if rank i l < rank i h ∧ rank j l < rank j h then w else 0
    let M := fun j i : Fin 6 =>
      -((H + pre i j 1 0 (E-A-B) + pre i j 2 0 (F-A-C)) *
        (W + pre i j 0 1 (E-A-B) + pre i j 2 1 (G-B-C)) *
        (V + pre i j 0 2 (F-A-C) + pre i j 1 2 (G-B-C)))
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) := by
  have nc := h3.ne_zero
  have nd := (((h1.mul h2).mul h11).mul h6).ne_zero
  subst p q r s d t a b c e k
  subst H W V U S
  have raw := (cyc K A B C D E F G P Q
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).2.2
  intro f0 f1 g0 g1 f g I T x y z Z
  have ten := (raw T (AlgEquiv.refl : T ≃ₐ[K] T)).2.2.2.2.2.1
  let z' := Ring.inverse C • (-(A • x + B • y + D • (1 : T)))
  have ez : z = z' := by simp only [z,z',Ring.inverse_eq_inv,smul_neg]
  have eZ : Z = x*y*z'*(x-y)*(x-z')*(y-z')*((x-1)*(y-1)*(z'-1)) := by unfold Z; rw [ez]
  rw [ez,eZ]
  apply pathsMatch K T A B C E F G _ _ _ _ _ _ _ _ _ _ _ _ _ x y z'
  exact evalBoth K T C _ _ _ _ _ _ _ _ _ _ nc nd x y _ _ _ _ ten

set_option maxHeartbeats 1600000 in
private theorem sixCyclicCoeffs (K : Type) [Field K] (A B C D E F G P Q S U V W H : K)
    (na : A ≠ 0) (nb : B ≠ 0) (nf : F ≠ 0) (ng : G ≠ 0) (nu : U ≠ 0) :
  let p := (-(A*F))/(B*G)
  let q := (C*E-B*F-A*G)/(B*G)
  let r := (C*P-D*F-A*S)/(B*G)
  let s := (C*Q-D*G-B*S)/(B*G)
  let d := (-(D*S))/(B*G)
  let J := -(B*U*p)
  let t := (A*U+B*U*q)/J
  let a := (A*W+B*(U*r+H*p))/J
  let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
  let c := (D*W+B*(U*d+H*r))/J
  let e := (H*D+B*H*s)/J
  let k := (B*H*d)/J
  p = Ring.inverse (B*G) * (-A*F) ∧
  q = Ring.inverse (B*G) * (C*E-B*F-A*G) ∧
  r = Ring.inverse (B*G) * (C*P-D*F-A*S) ∧
  s = Ring.inverse (B*G) * (C*Q-D*G-B*S) ∧
  d = Ring.inverse (B*G) * (-D*S) ∧
  t = Ring.inverse (A*F) * (C*E-B*F) ∧
  a = Ring.inverse (A*B*U*F) * (A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F) ∧
  b = Ring.inverse (A*B*U*F) * (B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*Q-D*G-B*S)+H*(C*E-B*F-A*G))) ∧
  c = Ring.inverse (A*B*U*F) * (B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S)) ∧
  e = Ring.inverse (A*B*U*F) * (B*G*H*D+B*H*(C*Q-D*G-B*S)) ∧
  k = Ring.inverse (A*B*U*F) * (-B*H*D*S) := by
  intro p q r s d J t a b c e k
  dsimp only [p,q,r,s,d,J,t,a,b,c,e,k]
  simp only [Ring.inverse_eq_inv]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals ring

set_option maxHeartbeats 1900000 in
private theorem channelTags :
∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
  (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
  (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
  (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
  (∀ i j k : Fin 6, i < j → j < k → σ i j + σ i k + σ j k ≠ 0) →
  let A := σ 1 5
  let B := σ 2 5
  let C := σ 3 5
  let D := σ 4 5
  let E := σ 1 2 + σ 1 5 + σ 2 5
  let F := σ 1 3 + σ 1 5 + σ 3 5
  let G := σ 2 3 + σ 2 5 + σ 3 5
  let P := σ 1 4 + σ 1 5 + σ 4 5
  let Q := σ 2 4 + σ 2 5 + σ 4 5
  let S := σ 3 4 + σ 3 5 + σ 4 5
  let U := σ 0 4
  let V := σ 0 3
  let W := σ 0 2
  let H := σ 0 1
  IsUnit A ∧
  IsUnit B ∧
  IsUnit C ∧
  IsUnit D ∧
  IsUnit E ∧
  IsUnit F ∧
  IsUnit G ∧
  IsUnit P ∧
  IsUnit Q ∧
  IsUnit S ∧
  IsUnit U ∧
  IsUnit (D*U-(A+B+C)*(V+W+H)) ∧
  IsUnit V ∧
  IsUnit W ∧
  IsUnit H ∧
  IsUnit (A+B-E) ∧
  IsUnit (A+C-F) ∧
  IsUnit (B+C-G) ∧
  IsUnit (A+B+C+D) ∧
  IsUnit (P+E+F-2*A) ∧
  IsUnit (Q+E+G-2*B) ∧
  IsUnit (S+F+G-2*C) ∧
  IsUnit (U+V-E) ∧
  IsUnit (U+W-F) ∧
  IsUnit (U+H-G) ∧
  S = 2*(A+B+C+D)-E-F-G-P-Q ∧
  U = E+F+G-A-B-C ∧
  V = E+P+Q-A-B-D ∧
  W = F+P+S-A-C-D ∧
  H = G+Q+S-B-C-D := by
  intro K _ _ σ sym diag rows pair triple A B C D E F G P Q S U V W H
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  have r4 := rows 4
  have r5 := rows 5
  have all6 : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
  simp only [all6, Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1,2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton,diag] at r0 r1 r2 r3 r4 r5
  rw [sym 1 0] at r1
  rw [sym 2 0, sym 2 1] at r2
  rw [sym 3 0, sym 3 1, sym 3 2] at r3
  rw [sym 4 0, sym 4 1, sym 4 2, sym 4 3] at r4
  rw [sym 5 0, sym 5 1, sym 5 2, sym 5 3, sym 5 4] at r5
  have hpiv : D*U-(A+B+C)*(V+W+H) ≠ 0 := by
    have hh : D*U-(A+B+C)*(V+W+H) = -(σ 0 5)*(σ 1 2 + σ 1 3 + σ 2 3) := by
      have e0 : V+W+H+U = A+B+C+D := by
        dsimp [V,W,H,U,A,B,C,D]
        linear_combination r0-r5
      have e1 : U-A-B-C = σ 1 2 + σ 1 3 + σ 2 3 := by
        dsimp [U,A,B,C]
        linear_combination (r0+r4-r1-r2-r3-r5)/2
      have e2 : -(σ 0 5) = A+B+C+D := by
        dsimp [A,B,C,D]
        linear_combination -r5
      rw [← e1, e2]
      linear_combination -(A+B+C)*e0
    rw [hh]
    exact mul_ne_zero (neg_ne_zero.mpr (pair 0 5 (by decide))) (triple 1 2 3 (by decide) (by decide))
  refine ⟨isUnit_iff_ne_zero.mpr (pair 1 5 (by decide)),
    isUnit_iff_ne_zero.mpr (pair 2 5 (by decide)),
    isUnit_iff_ne_zero.mpr (pair 3 5 (by decide)),
    isUnit_iff_ne_zero.mpr (pair 4 5 (by decide)),
    isUnit_iff_ne_zero.mpr (triple 1 2 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (triple 1 3 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (triple 2 3 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (triple 1 4 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (triple 2 4 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (triple 3 4 5 (by decide) (by decide)),
    isUnit_iff_ne_zero.mpr (pair 0 4 (by decide)),
    isUnit_iff_ne_zero.mpr hpiv,
    isUnit_iff_ne_zero.mpr (pair 0 3 (by decide)),
    isUnit_iff_ne_zero.mpr (pair 0 2 (by decide)),
    isUnit_iff_ne_zero.mpr (pair 0 1 (by decide)),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (A+B-E) = -(σ 1 2) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      ring]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 1 2 (by decide)))
  · rw [show (A+C-F) = -(σ 1 3) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      ring]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 1 3 (by decide)))
  · rw [show (B+C-G) = -(σ 2 3) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      ring]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 2 3 (by decide)))
  · rw [show (A+B+C+D) = -(σ 0 5) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination r5]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 0 5 (by decide)))
  · rw [show (P+E+F-2*A) = -(σ 2 3 + σ 2 4 + σ 3 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r1+r2+r3+r4+r5-r0)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (triple 2 3 4 (by decide) (by decide)))
  · rw [show (Q+E+G-2*B) = -(σ 1 3 + σ 1 4 + σ 3 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r1+r2+r3+r4+r5-r0)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (triple 1 3 4 (by decide) (by decide)))
  · rw [show (S+F+G-2*C) = -(σ 1 2 + σ 1 4 + σ 2 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r1+r2+r3+r4+r5-r0)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (triple 1 2 4 (by decide) (by decide)))
  · rw [show (U+V-E) = -(σ 3 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r0+r3+r4-r1-r2-r5)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 3 4 (by decide)))
  · rw [show (U+W-F) = -(σ 2 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r0+r2+r4-r1-r3-r5)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 2 4 (by decide)))
  · rw [show (U+H-G) = -(σ 1 4) by
      dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
      linear_combination (r0+r1+r4-r2-r3-r5)/2]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pair 1 4 (by decide)))
  · dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
    linear_combination (r1+r2+r3+r4+r5-r0)/2
  · dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
    linear_combination (r0+r4-r1-r2-r3-r5)/2
  · dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
    linear_combination (r0+r3-r1-r2-r4-r5)/2
  · dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
    linear_combination (r0+r2-r1-r3-r4-r5)/2
  · dsimp [A,B,C,D,E,F,G,P,Q,S,U,V,W,H]
    linear_combination (r0+r1-r2-r3-r4-r5)/2

set_option maxRecDepth 3300 in
set_option maxHeartbeats 2500000 in
theorem Conway.Proofs.sixPointInteriorProduct :
    Conway.Targets.sixPointMixedReconstruction →
    Conway.Targets.sixPointCyclicCoevaluation →
    Conway.Targets.sixPointInteriorProduct := by
  intro mixed cyclic K _ _ σ sym diag rows pair triple A B C D E F G P Q S U V W H
  have g0' := mixed K σ sym diag rows pair triple
  refine ⟨g0'.1,?_⟩
  intro p q r s d J t a b c e k
  refine ⟨g0'.2.1,?_⟩
  intro f0 f1 g0 g1 f g I T x y z Z path endpt PB PC rank pre M
  refine ⟨?_,?_⟩
  · intro R _ _ X Y Z'
    exact (g0'.2.1 R X Y Z').trans (sixPointRep K A B C D p q r s d t a b c e k R X Y Z')
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,jS,jU,jV,jW,jH⟩ := channelTags K σ sym diag rows pair triple
  obtain ⟨jp,jq,jr,js,jd,jt,ja,jb,jc,je,jk⟩ :=
    sixCyclicCoeffs K A B C D E F G P Q S U V W H h1.ne_zero h2.ne_zero h6.ne_zero h7.ne_zero h11.ne_zero
  have tensor : (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) := by
    unfold M
    rw [show σ 1 2 = E-A-B by dsimp [E,A,B]; ring,
        show σ 1 3 = F-A-C by dsimp [F,A,C]; ring,
        show σ 2 3 = G-B-C by dsimp [G,B,C]; ring]
    exact viaCyclic cyclic K A B C D E F G P Q S U V W H p q r s d t a b c e k
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
      jS jU jV jW jH jp jq jr js jd jt ja jb jc je jk
  obtain ⟨hz,inv,nf,form,perf,rb,ordered⟩ := g0'.2.2
  exact ⟨tensor,hz,inv,nf,form,perf,rb,ordered tensor⟩
