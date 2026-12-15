import ConwayLane.DoubleCopy.Lemmas

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem offZero {R : Type} [CommRing R] [IsDomain R]
    (A B C D E F G P Q S U V W H x y z : R)
    (nd : D ≠ 0) (np : P ≠ 0) (nq : Q ≠ 0) (ns : S ≠ 0)
    (nv : V ≠ 0) (nw : W ≠ 0) (nh : H ≠ 0)
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have xy (hx : x=0) (hy : y=0) : False := by
    have hz : z = 0 := (mul_eq_zero.mp (show S*z=0 by simpa [hx,hy] using h2)).resolve_left ns
    exact nd (by simpa [hx,hy,hz] using h1)
  have xz (hx : x=0) (hz : z=0) : False := by
    have hy : y = 0 := (mul_eq_zero.mp (show Q*y=0 by simpa [hx,hz] using h2)).resolve_left nq
    exact xy hx hy
  have yz (hy : y=0) (hz : z=0) : False := by
    have hx : x = 0 := (mul_eq_zero.mp (show P*x=0 by simpa [hy,hz] using h2)).resolve_left np
    exact xy hx hy
  constructor
  · intro hx
    have eq : H*(y*z)=0 := by simpa [hx] using h3
    exact mul_ne_zero nh (mul_ne_zero (xy hx) (xz hx)) eq
  constructor
  · intro hy
    have eq : W*(x*z)=0 := by simpa [hy] using h3
    exact mul_ne_zero nw (mul_ne_zero (fun hx => xy hx hy) (yz hy)) eq
  · intro hz
    have eq : V*(x*y)=0 := by simpa [hz] using h3
    exact mul_ne_zero nv (mul_ne_zero (fun hx => xz hx hz) (fun hy => yz hy hz)) eq

set_option maxHeartbeats 2600000 in
private theorem offAll {R : Type} [CommRing R] [IsDomain R]
    (A B C D E F G P Q S U V W H x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) :
    x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1)) ≠ 0 := by
  obtain ⟨ox,oy,oz⟩ := offZero A B C D E F G P Q S U V W H x y z
    n4 n8 n9 n10 n12 n13 n14 h1 h2 h3
  subst U V W H
  obtain ⟨ex,ey,ez⟩ := offZero (-A) (-B) (-C) (A+B+C+D) E F G
    (2*A-E-F-P) (2*B-E-G-Q) (2*C-F-G-S) (-(E+F+G-(A+B+C)))
    (C+D-S) (B+D-Q) (A+D-P) (1-x) (1-y) (1-z)
    n15
    (by intro he; apply n25; linear_combination c0 + he)
    (by intro he; apply n24; linear_combination c0 + he)
    (by intro he; apply n23; linear_combination c0 + he)
    (by intro he; apply n21; linear_combination -he)
    (by intro he; apply n20; linear_combination -he)
    (by intro he; apply n19; linear_combination -he)
    (by linear_combination h1)
    (by linear_combination h2 - 2*h1 - c0)
    (by linear_combination h1 - h2 + h3 - (y*z+x*z+x*y-x-y-z+1)*c0)
  have nx : x-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp ex))
  have ny : y-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp ey))
  have nz : z-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp ez))
  have three (a : x=y) (b : x=z) : False := by
    subst y z
    have hh : (E+F+G-(A+B+C))*x+(A+B+C+D-(E+F+G-(A+B+C)))=0 := by
      apply (mul_eq_zero.mp (show x^2*((E+F+G-(A+B+C))*x+(A+B+C+D-(E+F+G-(A+B+C))))=0 by
        linear_combination h3 - 2*x^2*c0)).resolve_left (pow_ne_zero _ ox)
    apply mul_ne_zero n22 nx
    linear_combination hh - h1
  have nxy : x-y ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have qxz : x-z ≠ 0 := sub_ne_zero.mpr (three eq)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n16 ox) qxz) nx
    subst y
    linear_combination -(x^2*h1-x*h2+h3)+x*z*c0
  have nxz : x-z ≠ 0 := by
    intro he
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n17 ox) nxy) nx
    have eq := sub_eq_zero.mp he
    subst z
    linear_combination -(x^2*h1-x*h2+h3)+x*y*c0
  have nyz : y-z ≠ 0 := by
    intro he
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n18 oy) (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp nxy)))) ny
    have eq := sub_eq_zero.mp he
    subst z
    linear_combination -(y^2*h1-y*h2+h3)+y*x*c0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero ox oy) oz) nxy) nxz) nyz)
    (mul_ne_zero (mul_ne_zero nx ny) nz)


set_option maxHeartbeats 2200000 in
private theorem liftedDistinct {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (A B C D E F G P Q S U V W H : K) (x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (h1 : A • x+B • y+C • z+D • (1:R)=0)
    (h2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0)
    (h3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) :
    IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) := by
  by_contra hu
  let w := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
  have hn : Ideal.span ({w}: Set R) ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨M,hm,hsub⟩ := Ideal.exists_le_maximal _ hn
  let ψ := Ideal.Quotient.mk M
  let φ := ψ.comp (algebraMap K R)
  have hnz (l : K) (hl : l ≠ 0) : φ l ≠ 0 := by
    rw [← map_zero φ]
    exact φ.injective.ne hl
  have hh : ψ w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span (by simp)))
  simp only [w,map_mul,map_sub,map_one] at hh
  refine offAll (φ A) (φ B) (φ C) (φ D) (φ E) (φ F) (φ G) (φ P) (φ Q) (φ S) (φ U) (φ V) (φ W) (φ H)
    (ψ x) (ψ y) (ψ z)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg φ c0)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg φ c1)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg φ c2)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg φ c3)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg φ c4)
    (hnz _ n1)
    (hnz _ n2)
    (hnz _ n3)
    (hnz _ n4)
    (hnz _ n5)
    (hnz _ n6)
    (hnz _ n7)
    (hnz _ n8)
    (hnz _ n9)
    (hnz _ n10)
    (hnz _ n11)
    (hnz _ n12)
    (hnz _ n13)
    (hnz _ n14)
    (by simpa only [map_add,map_sub] using hnz _ n15)
    (by simpa only [map_add,map_sub] using hnz _ n16)
    (by simpa only [map_add,map_sub] using hnz _ n17)
    (by simpa only [map_add,map_sub] using hnz _ n18)
    (by simpa only [map_add,map_sub] using hnz _ n19)
    (by simpa only [map_add,map_sub] using hnz _ n20)
    (by simpa only [map_add,map_sub] using hnz _ n21)
    (by simpa only [map_add,map_sub] using hnz _ n22)
    (by simpa only [map_add,map_sub] using hnz _ n23)
    (by simpa only [map_add,map_sub] using hnz _ n24)
    (by simpa only [map_add,map_sub] using hnz _ n25)
    ?_ ?_ ?_ hh
  · simpa only [φ,RingHom.comp_apply,Algebra.smul_def,map_add,map_mul,map_one,map_zero,mul_one] using congrArg ψ h1
  · simpa only [φ,RingHom.comp_apply,Algebra.smul_def,map_add,map_mul,map_zero] using congrArg ψ h2
  · simpa only [φ,RingHom.comp_apply,Algebra.smul_def,map_add,map_mul,map_zero] using congrArg ψ h3


private theorem threeRows {R : Type} [CommRing R]
    (x y z f g h i j k : R)
    (u : IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))))
    (hi : i = -x^2*f+x*g-h) (hj : j = -y^2*f+y*g-h) (hk : k = -z^2*f+z*g-h)
    (ei : i=0) (ej : j=0) (ek : k=0) : f=0 ∧ g=0 ∧ h=0 := by
  simp only [IsUnit.mul_iff] at u
  have xy : IsUnit (x-y) := u.1.1.1.2
  have xz : IsUnit (x-z) := u.1.1.2
  have yz : IsUnit (y-z) := u.1.2
  have kill (a b : R) (ha : IsUnit a) (he : a*b=0) : b=0 :=
    ha.mul_right_inj.mp (by rw [he,mul_zero])
  have e1 : g-(x+y)*f=0 := by
    apply kill _ _ xy
    linear_combination ei - ej - hi + hj
  have e2 : g-(x+z)*f=0 := by
    apply kill _ _ xz
    linear_combination ei - ek - hi + hk
  have e3 : f=0 := by
    apply kill _ _ yz
    linear_combination e2 - e1
  rw [e3,mul_zero,sub_zero] at e1
  rw [e3,e1,mul_zero,mul_zero,add_zero,zero_sub] at hi
  exact ⟨e3,e1,by linear_combination hi - ei⟩

set_option maxHeartbeats 3500000 in
private theorem gradEquiv {R : Type} [CommRing R]
    (A B C D E F G P Q S U V W H x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (u : IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1)))) :
    (A * x+B * y+C * z+D * 1=0 ∧
      E * (x*y)+F * (x*z)+G * (y*z)+P * x+Q * y+S * z=0 ∧
      U * (x*y*z)+V * (x*y)+W * (x*z)+H * (y*z)=0) ↔
    (H * ((x-y)*(x-z)*(x-1)) + (E-A-B) * (x*(x-z)*(x-1)) +
          (F-A-C) * (x*(x-y)*(x-1)) + (P-A-D) * (x*(x-y)*(x-z))=0 ∧
        W * ((y-x)*(y-z)*(y-1)) + (E-A-B) * (y*(y-z)*(y-1)) +
          (G-B-C) * (y*(y-x)*(y-1)) + (Q-B-D) * (y*(y-x)*(y-z))=0 ∧
        V * ((z-x)*(z-y)*(z-1)) + (F-A-C) * (z*(z-y)*(z-1)) +
          (G-B-C) * (z*(z-x)*(z-1)) + (S-C-D) * (z*(z-x)*(z-y))=0) := by
  subst U V W H
  let f := A*x+B*y+C*z+D*1
  let g := E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z
  let h := (E+F+G-(A+B+C))*(x*y*z)+(E+P+Q-(A+B+D))*(x*y)+(F+P+S-(A+C+D))*(x*z)+(G+Q+S-(B+C+D))*(y*z)
  let i0 := (G+Q+S-(B+C+D)) * ((x-y)*(x-z)*(x-1)) + (E-A-B) * (x*(x-z)*(x-1)) +
          (F-A-C) * (x*(x-y)*(x-1)) + (P-A-D) * (x*(x-y)*(x-z))
  let i1 := (F+P+S-(A+C+D)) * ((y-x)*(y-z)*(y-1)) + (E-A-B) * (y*(y-z)*(y-1)) +
          (G-B-C) * (y*(y-x)*(y-1)) + (Q-B-D) * (y*(y-x)*(y-z))
  let i2 := (E+P+Q-(A+B+D)) * ((z-x)*(z-y)*(z-1)) + (F-A-C) * (z*(z-y)*(z-1)) +
          (G-B-C) * (z*(z-x)*(z-1)) + (S-C-D) * (z*(z-x)*(z-y))
  have e0 : i0 = -x^2*f+x*g-h := by
    dsimp only [i0,f,g,h]
    linear_combination ((x-y)*(x-z)*(x-1)+y*z)*c0
  have e1 : i1 = -y^2*f+y*g-h := by
    dsimp only [i1,f,g,h]
    linear_combination ((y-x)*(y-z)*(y-1)+x*z)*c0
  have e2 : i2 = -z^2*f+z*g-h := by
    dsimp only [i2,f,g,h]
    linear_combination ((z-x)*(z-y)*(z-1)+x*y)*c0
  change (f=0 ∧ g=0 ∧ h=0) ↔ (i0=0 ∧ i1=0 ∧ i2=0)
  constructor
  · rintro ⟨hf,hg,hh⟩
    simp only [e0,e1,e2,hf,hg,hh,mul_zero,zero_add,sub_zero,and_self]
  · rintro ⟨h0,h1,h2⟩
    exact threeRows x y z f g h i0 i1 i2 u e0 e1 e2 h0 h1 h2

set_option maxHeartbeats 1100000 in
private theorem toGradient {K : Type} [Field K]
    (A B C D E F G P Q S U V W H : K)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0) :
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
      (A • x+B • y+C • z+D • (1:R)=0 ∧
      E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
      U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
      (IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) ∧
        H • ((x-y)*(x-z)*(x-1)) + (E-A-B) • (x*(x-z)*(x-1)) +
          (F-A-C) • (x*(x-y)*(x-1)) + (P-A-D) • (x*(x-y)*(x-z))=0 ∧
        W • ((y-x)*(y-z)*(y-1)) + (E-A-B) • (y*(y-z)*(y-1)) +
          (G-B-C) • (y*(y-x)*(y-1)) + (Q-B-D) • (y*(y-x)*(y-z))=0 ∧
        V • ((z-x)*(z-y)*(z-1)) + (F-A-C) • (z*(z-y)*(z-1)) +
          (G-B-C) • (z*(z-x)*(z-1)) + (S-C-D) • (z*(z-x)*(z-y))=0)) := by
  intro R _ _ x y z
  let ι := algebraMap K R
  have iff0 (u : IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1)))) := gradEquiv
    (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) x y z
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c0)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c1)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c2)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c3)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c4)
    u
  constructor
  · rintro ⟨h1,h2,h3⟩
    have uv := liftedDistinct A B C D E F G P Q S U V W H x y z c0 c1 c2 c3 c4
      n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 h1 h2 h3
    refine ⟨uv,?_⟩
    simp only [Algebra.smul_def,map_sub] at h1 h2 h3 ⊢
    exact (iff0 uv).mp ⟨h1,h2,h3⟩
  · rintro ⟨u,he⟩
    simp only [Algebra.smul_def,map_sub] at he ⊢
    exact (iff0 u).mpr he


set_option maxHeartbeats 2300000 in
private theorem splitSix {R : Type} [CommRing R]
    (A B C D E F G P Q S U V W H p q r s d J t a b c e k x y z : R)
    (hp : B*G*p = -(A*F))
    (hq : B*G*q = C*E-B*F-A*G)
    (hr : B*G*r = C*P-D*F-A*S)
    (hs : B*G*s = C*Q-D*G-B*S)
    (hd : B*G*d = -(D*S))
    (hJ : J = -(B*U*p))
    (ht : J*t = A*U+B*U*q)
    (ha : J*a = A*W+B*(U*r+H*p))
    (hb : J*b = B*W+H*A+U*D-C*V+B*(U*s+H*q))
    (hc : J*c = D*W+B*(U*d+H*r))
    (he : J*e = H*D+B*H*s)
    (hk : J*k = B*H*d)
    (uC : IsUnit C) (uBG : IsUnit (B*G)) (uJ : IsUnit J) :
    (A*x+B*y+C*z+D=0 ∧
      E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0 ∧
      U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) ↔
    (A*x+B*y+C*z+D=0 ∧
      y^2 = p*x^2+r*x+d+(q*x+s)*y ∧
      x^3 = a*x^2+c*x+k+(t*x^2+b*x+e)*y) := by
  let h₁ := A*x+B*y+C*z+D
  let h₂ := E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z
  let h₃ := U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)
  let f := y^2 - (p*x^2+r*x+d+(q*x+s)*y)
  let g := x^3 - (a*x^2+c*x+k+(t*x^2+b*x+e)*y)
  have e2 : C*h₂ - (F*x+G*y+S)*h₁ = -(B*G*f) := by
    dsimp [h₁,h₂,f]
    linear_combination -(x^2*hp + x*y*hq + x*hr + y*hs + hd)
  have e3 : C*h₃ - (U*x*y+W*x+H*y)*h₁ = -(B*(U*x+H)*f) + J*g := by
    dsimp [h₁,h₃,f,g]
    linear_combination -x^3*hJ + x^2*y*ht + x^2*ha + x*y*hb + x*hc + y*he + hk
  have iff0 (v w : R) : v=w ↔ v-w=0 := sub_eq_zero.symm
  rw [iff0 (y^2),iff0 (x^3)]
  change (h₁=0 ∧ h₂=0 ∧ h₃=0) ↔ (h₁=0 ∧ f=0 ∧ g=0)
  constructor
  · rintro ⟨h1,h2,h3⟩
    rw [h1,h2,mul_zero,mul_zero,sub_zero,eq_neg_iff_add_eq_zero,zero_add] at e2
    have hf := uBG.mul_right_inj.mp (show B*G*f=B*G*0 by rw [e2,mul_zero])
    rw [h1,h3,hf,mul_zero,mul_zero,mul_zero,sub_zero,neg_zero,zero_add] at e3
    exact ⟨h1,hf,uJ.mul_right_inj.mp (by rw [mul_zero,←e3])⟩
  · rintro ⟨h1,hf,hg⟩
    rw [h1,hf,mul_zero,mul_zero,sub_zero,neg_zero] at e2
    rw [h1,hf,hg,mul_zero,mul_zero,mul_zero,sub_zero,neg_zero,zero_add] at e3
    exact ⟨h1,uC.mul_right_inj.mp (by rw [mul_zero,e2]),uC.mul_right_inj.mp (by rw [mul_zero,e3])⟩


private theorem splitField {K : Type} [Field K]
    (A B C D E F G P Q S U V W H p q r s d J t a b c e k : K)
    (hp : B*G*p = -(A*F))
    (hq : B*G*q = C*E-B*F-A*G)
    (hr : B*G*r = C*P-D*F-A*S)
    (hs : B*G*s = C*Q-D*G-B*S)
    (hd : B*G*d = -(D*S))
    (hJ : J = -(B*U*p))
    (ht : J*t = A*U+B*U*q)
    (ha : J*a = A*W+B*(U*r+H*p))
    (hb : J*b = B*W+H*A+U*D-C*V+B*(U*s+H*q))
    (hc : J*c = D*W+B*(U*d+H*r))
    (he : J*e = H*D+B*H*s)
    (hk : J*k = B*H*d)
    (nc : C ≠ 0) (nbg : B*G ≠ 0) (nj : J ≠ 0) :
    ∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
      (A • x+B • y+C • z+D • (1:R)=0 ∧
      E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
      U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
      (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
      y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
      x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y) := by
  intro R _ _ x y z
  let ι := algebraMap K R
  have s1 : (A • x+B • y+C • z+D • (1:R)=0) ↔
      (z = -(C⁻¹ • (A • x+B • y+D • (1:R)))) := by
    have inj : Function.Injective (fun w : R => C • w) := by
      intro j l he
      have he2 := congrArg (fun m : R => C⁻¹ • m) he
      simpa only [smul_smul,inv_mul_cancel₀ nc,one_smul] using he2
    have iff0 (l : R) : z=l ↔ C • z=C • l := inj.eq_iff.symm
    rw [iff0]
    rw [smul_neg,smul_smul,mul_inv_cancel₀ nc,one_smul]
    rw [← add_eq_zero_iff_eq_neg]
    conv_lhs => rw [show A • x+B • y+C • z+D • (1:R) =
        C • z+(A • x+B • y+D • (1:R)) by abel]
  rw [← s1]
  simp only [Algebra.smul_def, mul_one]
  exact splitSix (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) (ι p) (ι q) (ι r) (ι s) (ι d) (ι J) (ι t) (ι a) (ι b) (ι c) (ι e) (ι k)
    x y z
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hp)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hq)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hr)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hs)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hd)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hJ)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι ht)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι ha)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hb)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hc)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι he)
    (by simpa only [map_mul,map_neg,map_sub,map_add] using congrArg ι hk)
    ((isUnit_iff_ne_zero.mpr nc).map ι)
    (by simpa only [map_mul] using (isUnit_iff_ne_zero.mpr nbg).map ι)
    ((isUnit_iff_ne_zero.mpr nj).map ι)


open Polynomial

private theorem negMulSix {R : Type} [CommRing R] (m n o v : R)
    (h : m - n + -o * v = 0) : m = n + o*v := by
  rw [neg_mul, ← sub_eq_add_neg, sub_sub] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 2500000 in
private theorem closeSix (prev : Conway.Targets.sixPointResidueProduct)
    (K : Type) [Field K] (A B C D E F G P Q S U V W H p q r s d t a b c e k u : K)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (hu : u * (1 - t * (p*t + q)) = 1)
    (sol : ∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
      (A • x+B • y+C • z+D • (1:R)=0 ∧
      E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
      U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
      (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
      y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
      x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y)) :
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
    let v := x*y*z*(x-y)*(x-z)*(y-z)
    let l := (x-1)*(y-1)*(z-1)
    IsUnit (v*l) ∧
    ∃ top : T →ₗ[K] K,
      (∀ v w : Polynomial K, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
        top (Ideal.Quotient.mk I (Polynomial.C v + Polynomial.C w * Polynomial.X)) = w.coeff 2) ∧
      (∀ h : T, (∀ j : T, top (h*j) = 0) → h = 0) ∧
      let word : Fin 6 → T := ![x*y*z-y*z*z, -(x*y*z-y*y*z), -(x*y*z-x*z*z), x*y*z-x*x*z, x*y*z-x*y*y, -(x*y*z-x*x*y)]
      let path : Fin 6 → T := ![x*(x-y)*(y-z), x*(x-z)*(z-y), y*(y-x)*(x-z), y*(y-z)*(z-x), z*(z-x)*(x-y), z*(z-y)*(y-x)]
      let ρ := fun h : T => top (v*l*h) / (A*E*U)
      ∃ recov : (Fin 6 → K) ≃ₗ[K] T,
        (∀ h : T, ∀ i : Fin 6,
          recov.symm h i = top (word i*l*h) / (A*E*U)) ∧
        (∀ h : T, ∀ i : Fin 6, recov.symm (path i * h) i = ρ h) ∧
        (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
        (∀ u v : Fin 6 → K, ρ (recov u * recov v) =
          ∑ i : Fin 6, ∑ j : Fin 6, u i * v j *
            ρ (recov (Pi.single i 1) * recov (Pi.single j 1))) := by
  intro f0 f1 g0 g1 f g I T x y z v l
  have mkC (v : K) : (Ideal.Quotient.mk I) (Polynomial.C (Polynomial.C v)) = algebraMap K T v :=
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
    exact negMulSix (R := T) _ _ _ _ heq

  obtain ⟨h1,h2,h3⟩ := (sol T x y z).mpr ⟨rfl,hy,hx⟩
  have hvl : IsUnit (v*l) :=
    liftedDistinct A B C D E F G P Q S U V W H x y z
      c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 h1 h2 h3
  have hpiv : D*U-(A+B+C)*(V+W+H) ≠ 0 := by
    intro hzero
    apply mul_ne_zero n15 n22
    linear_combination hzero + (A+B+C)*(c1+c2+c3+c4+2*c0)
  obtain ⟨top,hn,hp,hrec⟩ := prev K p q r s d t a b c e k u hu
  refine ⟨hvl,top,hn,hp,?_⟩
  exact hrec z A B C D E F G P Q S U V W H
    (isUnit_iff_ne_zero.mpr n1) (isUnit_iff_ne_zero.mpr n2) (isUnit_iff_ne_zero.mpr n3) (isUnit_iff_ne_zero.mpr n4) (isUnit_iff_ne_zero.mpr n5) (isUnit_iff_ne_zero.mpr n6) (isUnit_iff_ne_zero.mpr n7) (isUnit_iff_ne_zero.mpr n8) (isUnit_iff_ne_zero.mpr n9) (isUnit_iff_ne_zero.mpr n10) (isUnit_iff_ne_zero.mpr n11)
    (isUnit_iff_ne_zero.mpr hpiv) h1 h2 h3 hvl


set_option maxHeartbeats 2300000 in
theorem Conway.Proofs.sixPointChannelReconstruction :
    Conway.Targets.sixPointResidueProduct → Conway.Targets.sixPointChannelReconstruction := by
  intro prev K _ A B C D E F G P Q S U V W H c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25
  have nbg := mul_ne_zero n2 n7
  let p := (-(A*F))/(B*G)
  have hp : B*G*p = -(A*F) := mul_div_cancel₀ _ nbg
  let q := (C*E-B*F-A*G)/(B*G)
  have hq : B*G*q = C*E-B*F-A*G := mul_div_cancel₀ _ nbg
  let r := (C*P-D*F-A*S)/(B*G)
  have hr : B*G*r = C*P-D*F-A*S := mul_div_cancel₀ _ nbg
  let s := (C*Q-D*G-B*S)/(B*G)
  have hs : B*G*s = C*Q-D*G-B*S := mul_div_cancel₀ _ nbg
  let d := (-(D*S))/(B*G)
  have hd : B*G*d = -(D*S) := mul_div_cancel₀ _ nbg
  let J := -(B*U*p)
  have hJ : J = -(B*U*p) := rfl
  have np : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero n1 n6)) nbg
  have nj : J ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero n2 n11) np)
  let t := (A*U+B*U*q)/J
  have ht : J*t = A*U+B*U*q := mul_div_cancel₀ _ nj
  let a := (A*W+B*(U*r+H*p))/J
  have ha : J*a = A*W+B*(U*r+H*p) := mul_div_cancel₀ _ nj
  let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
  have hb : J*b = B*W+H*A+U*D-C*V+B*(U*s+H*q) := mul_div_cancel₀ _ nj
  let c := (D*W+B*(U*d+H*r))/J
  have hc : J*c = D*W+B*(U*d+H*r) := mul_div_cancel₀ _ nj
  let e := (H*D+B*H*s)/J
  have he : J*e = H*D+B*H*s := mul_div_cancel₀ _ nj
  let k := (B*H*d)/J
  have hk : J*k = B*H*d := mul_div_cancel₀ _ nj
  let u := B*F/(C*E)
  have hu : u * (1 - t * (p*t + q)) = 1 := by
    dsimp [u,t,J,p,q]
    field_simp
    <;> ring
  have sol := splitField A B C D E F G P Q S U V W H p q r s d J t a b c e k
    hp hq hr hs hd hJ ht ha hb hc he hk n3 nbg nj
  exact ⟨toGradient A B C D E F G P Q S U V W H c0 c1 c2 c3 c4
      n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25,p,q,r,s,d,t,a,b,c,e,k,sol,closeSix prev K A B C D E F G P Q S U V W H p q r s d t a b c e k u
    c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 hu sol⟩

