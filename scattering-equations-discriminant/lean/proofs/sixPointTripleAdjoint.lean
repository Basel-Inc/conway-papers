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
private theorem cutAll {R : Type} [CommRing R] [IsDomain R]
    (A B C D E F G P Q S U V W H x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S = 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) :
    z*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)*((U*z+V)*x+H*z)*((U*z+V)*x+H*z+W*z) ≠ 0 := by

  have oz : z ≠ 0 := by
    intro hz
    have eq : V*(x*y) = 0 := by simpa [hz] using h3
    rcases mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left n12) with hx | hy
    · have hy : y = 0 := (mul_eq_zero.mp (show Q*y = 0 by simpa [hx,hz] using h2)).resolve_left n9
      exact n4 (by simpa [hx,hy,hz] using h1)
    · have hx : x = 0 := (mul_eq_zero.mp (show P*x = 0 by simpa [hy,hz] using h2)).resolve_left n8
      exact n4 (by simpa [hx,hy,hz] using h1)
  have plus : H+W ≠ 0 := by
    intro he
    apply n16
    linear_combination -he + c3+c4+c0+n10
  have root : y*((U*z+V)*x+H*z)+x*(W*z) = 0 := by linear_combination h3
  have nd : (U*z+V)*x+H*z ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at root
    have hx := (mul_eq_zero.mp root).resolve_right (mul_ne_zero n13 oz)
    exact mul_ne_zero n14 oz (by simpa [hx] using he)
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
    have ox : x ≠ 0 := b.symm ▸ oz
    subst y z
    have hh : (E+F+G-(A+B+C))*x+(A+B+C+D-(E+F+G-(A+B+C)))=0 := by
      apply (mul_eq_zero.mp (show x^2*((E+F+G-(A+B+C))*x+(A+B+C+D-(E+F+G-(A+B+C))))=0 by
        linear_combination h3 - 2*x^2*c0)).resolve_left (pow_ne_zero _ ox)
    apply mul_ne_zero n22 nx
    linear_combination hh - h1

  have nxy (ox : x ≠ 0) : x-y ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have qxz : x-z ≠ 0 := sub_ne_zero.mpr (three eq)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n16 ox) qxz) nx
    subst y
    linear_combination -(x^2*h1-x*h2+h3)+x*z*c0
  have nxz : x-z ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have ox : x ≠ 0 := eq.symm ▸ oz
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n17 ox) (nxy ox)) nx
    subst z
    linear_combination -(x^2*h1-x*h2+h3)+x*y*c0
  have nyz : y-z ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have oy : y ≠ 0 := eq.symm ▸ oz
    have nyx : y-x ≠ 0 := by
      intro h
      exact three (sub_eq_zero.mp h).symm ((sub_eq_zero.mp h).symm.trans eq)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n18 oy) nyx) ny
    subst z
    linear_combination -(y^2*h1-y*h2+h3)+y*x*c0
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero oz nxz) nyz) nx) ny) nz) nd) ?_
  intro h
  have eq : x-y = 0 := (mul_eq_zero.mp (show (x-y)*((F+P+S-(A+C+D))*z)=0 by
    linear_combination root - y*h)).resolve_right (mul_ne_zero n13 oz)
  by_cases hx : x = 0
  · apply mul_ne_zero plus oz
    rw [hx] at h
    linear_combination h
  · exact nxy hx eq

set_option maxHeartbeats 2200000 in
private theorem cutUnits {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (A B C D E F G P Q S U V W H : K) (x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S = 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (h1 : A • x+B • y+C • z+D • (1:R)=0)
    (h2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0)
    (h3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) :
    IsUnit (z*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)*((algebraMap K R U*z+algebraMap K R V)*x+algebraMap K R H*z)*((algebraMap K R U*z+algebraMap K R V)*x+algebraMap K R H*z+algebraMap K R W*z)) := by
  by_contra hu
  let w := z*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)*((algebraMap K R U*z+algebraMap K R V)*x+algebraMap K R H*z)*((algebraMap K R U*z+algebraMap K R V)*x+algebraMap K R H*z+algebraMap K R W*z)
  have hn : Ideal.span ({w}: Set R) ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨M,hm,hsub⟩ := Ideal.exists_le_maximal _ hn
  let ψ := Ideal.Quotient.mk M
  let φ := ψ.comp (algebraMap K R)
  have hnz (l : K) (hl : l ≠ 0) : φ l ≠ 0 := by
    rw [← map_zero φ]
    exact φ.injective.ne hl
  have hh : ψ w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span (by simp)))
  simp only [w,map_mul,map_sub,map_add,map_one] at hh
  refine cutAll (φ A) (φ B) (φ C) (φ D) (φ E) (φ F) (φ G) (φ P) (φ Q) (φ S) (φ U) (φ V) (φ W) (φ H)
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
    (by rw [n10,map_zero])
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

set_option maxHeartbeats 1900000 in
private theorem markedRows {T : Type} [CommRing T] (A B C D E F G P Q S U V W H x y z : T)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D))
    (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D))
    (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (s0 : S = 0) (w0 : IsUnit W)
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0)
    (units : IsUnit (z*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)*((U*z+V)*x+H*z)*((U*z+V)*x+H*z+W*z))) :
    let L := (U*z+V)*x+H*z
    let v := -(W*z*Ring.inverse L)
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let R := (1-v)*(y-z)*(z-1)
    let N := -((F-A-C)*Ring.inverse (x-z) + (P-A-D)*Ring.inverse (x-1) +
      v*((G-B-C)*Ring.inverse (y-z)+(Q-B-D)*Ring.inverse (y-1)))
    IsUnit L ∧ y = x*v ∧ IsUnit Z ∧ IsUnit R ∧
    (U*z+V)*x*v+W*z+H*z*v = 0 ∧
    x*N = 0 ∧ z*N = -(E*y+F*z+P+v*(G*z+Q)) := by
  intro L v Z R N
  simp only [IsUnit.mul_iff] at units
  obtain ⟨⟨⟨⟨⟨⟨⟨uz,uxz⟩,uyz⟩,ux⟩,uy⟩,uz1⟩,ul⟩,ulw⟩ := units
  have ll : L*v = -(W*z) := by
    dsimp only [v]
    linear_combination -(W*z)*(Ring.mul_inverse_cancel L ul)
  have ev : y = x*v := by
    apply (show IsUnit L from ul).mul_right_inj.mp
    unfold L at ll ⊢
    linear_combination h3 - x*ll
  have hv : IsUnit v := (IsUnit.mul_iff.mp (show IsUnit (L*v) by
    rw [ll]; exact (w0.mul uz).neg)).2
  have hu : IsUnit (1-v) := (IsUnit.mul_iff.mp (show IsUnit (L*(1-v)) by
    rw [mul_sub,mul_one,ll,sub_neg_eq_add]; exact ulw)).2
  have h3' : (U*z+V)*x*v+W*z+H*z*v=0 := by
    unfold L at ll
    linear_combination ll
  refine ⟨ul,ev,?_,?_,h3',?_⟩
  · simp only [Z,IsUnit.mul_iff,hv,uz,hu,uxz,uyz,ux,uy,uz1,and_self]
  · exact (hu.mul uyz).mul uz1
  let M := E*y+F*z+P+v*(G*z+Q)
  let X := (x-z)*(x-1)
  let Y := (y-z)*(y-1)
  have unit : IsUnit (X*Y) := (uxz.mul ux).mul (uyz.mul uy)
  have xm : x*M=0 := by
    unfold M
    rw [s0] at h2
    linear_combination h2 - (G*z+Q)*ev
  have clr : (X*Y)*N =
      -(((F-A-C)*(x-1)+(P-A-D)*(x-z))*Y +
      v*((G-B-C)*(y-1)+(Q-B-D)*(y-z))*X) := by
    dsimp only [X,Y,N]
    linear_combination
      -(F-A-C)*(x-1)*(y-z)*(y-1)*(Ring.mul_inverse_cancel (x-z) uxz)
      -(P-A-D)*(x-z)*(y-z)*(y-1)*(Ring.mul_inverse_cancel (x-1) ux)
      -v*(G-B-C)*(x-z)*(x-1)*(y-1)*(Ring.mul_inverse_cancel (y-z) uyz)
      -v*(Q-B-D)*(x-z)*(x-1)*(y-z)*(Ring.mul_inverse_cancel (y-1) uy)
  have pol : -(((F-A-C)*(x-1)+(P-A-D)*(x-z))*Y +
      v*((G-B-C)*(y-1)+(Q-B-D)*(y-z))*X) = -z*M := by
    dsimp only [X,Y,M]
    dsimp only [M] at xm
    subst U V W H S
    rw [ev] at h1 xm ⊢
    linear_combination (z*(1+v)-x*v*(z+1))*h1 + (1+z-x-x*v)*h3' + x*v*xm
      -v*x*(v*x^2-v*x*z-v*x-x*z-x+z^2+z+1)*c0
  have iden := clr.trans pol
  have xn : x*N = 0 := by
    apply unit.mul_right_inj.mp
    linear_combination x*iden-z*xm
  have yn : y*N = 0 := by rw [ev,mul_right_comm,xn,zero_mul]
  refine ⟨xn,?_⟩
  apply uz.mul_right_inj.mp
  have xx : X*N=z*N := by unfold X; linear_combination (x-z-1)*xn
  have yy : Y*N=z*N := by dsimp only [Y]; linear_combination (y-z-1)*yn
  change z*(z*N) = z*(-M)
  linear_combination iden - X*yy - z*xx

open Polynomial in
private theorem faceKer {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (π : Polynomial (Polynomial K) →ₐ[K] T) (sur : Function.Surjective π) (φ : T →ₐ[K] K) :
    let x := π (C X)
    let y := π X
    ∀ v : T, y=x*v → φ x=0 → φ y=0 → ∀ h : T, φ h = 0 ↔ ∃ j : T, h=x*j := by
  intro x y v hv px py
  let J : Ideal T := Ideal.span ({x} : Set T)
  let ϕ := Ideal.Quotient.mkₐ K J
  let ψ := (Algebra.ofId K (T ⧸ J)).comp φ
  have xx : ϕ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have yy : ϕ y = 0 := by rw [hv,map_mul,xx,zero_mul]
  have eq : ϕ.comp π = ψ.comp π := by
    apply (Polynomial.aevalAevalEquiv K (T ⧸ J)).symm.injective
    apply Prod.ext
    · change ϕ x = ψ x
      rw [xx,show ψ x = algebraMap K (T ⧸ J) (φ x) from rfl,px,map_zero]
    · change ϕ y = ψ y
      rw [yy,show ψ y = algebraMap K (T ⧸ J) (φ y) from rfl,py,map_zero]
  intro h
  constructor
  · intro he
    have hh : ϕ h = ψ h := by
      obtain ⟨p,rfl⟩ := sur h
      exact DFunLike.congr_fun eq p
    have hm : ϕ h = 0 := by rw [hh,show ψ h = algebraMap K (T ⧸ J) (φ h) from rfl,he,map_zero]
    have hj : h ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hm
    exact Ideal.mem_span_singleton.mp hj
  · rintro ⟨j,rfl⟩
    rw [map_mul,px,zero_mul]

open Polynomial in
private theorem quotientAtZero {K : Type} [Field K] (f g : Polynomial (Polynomial K))
    (hf : Polynomial.aevalTower (Polynomial.aeval (R:=K) (0:K)) (0:K) f = 0)
    (hg : Polynomial.aevalTower (Polynomial.aeval (R:=K) (0:K)) (0:K) g = 0) :
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T : Type := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    ∀ v : T, y=x*v → ∃ φ : T →ₐ[K] K, φ x=0 ∧ φ y=0 ∧ (∀ h : T, φ h = 0 ↔ ∃ j : T, h=x*j) := by
  intro I T x y v hv
  let π := Ideal.Quotient.mkₐ K I
  let ev := Polynomial.aevalTower (Polynomial.aeval (R:=K) (0:K)) (0:K)
  have ker : ∀ b, b ∈ I → ev b = 0 := by
    intro b hb
    obtain ⟨m,n,rfl⟩ := Ideal.mem_span_pair.mp hb
    simp only [ev,map_add,map_mul,hf,hg,mul_zero,add_zero]
  let φ := Ideal.Quotient.liftₐ I ev ker
  have comm : φ.comp π = ev := Ideal.Quotient.liftₐ_comp _ _ _
  have px : φ x = 0 := by
    change (φ.comp π) (C X) = 0
    rw [comm]
    simp [ev]
  have py : φ y = 0 := by rw [hv,map_mul,px,zero_mul]
  refine ⟨φ,px,py,?_⟩
  exact faceKer π (Ideal.Quotient.mkₐ_surjective K I) φ v hv px py

set_option maxHeartbeats 2200000 in
private theorem chartRows {R : Type} [CommRing R]
    (A B C D E F G P Q S U V W H x v z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D))
    (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D))
    (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D)) (uw : IsUnit W) :
    let y := x*v
    let L := (U*z+V)*x+H*z
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let h1 := A*x+B*y+C*z+D
    let h2 := E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z
    let h3 := L*v+W*z
    let d1 := (1-v)*(x-z)*(x-1)
    let d2 := v*(v-1)*(y-z)*(y-1)
    let d3 := z*(z-x)*(z-y)*(z-1)
    let F1 := -H-(E-A-B)*Ring.inverse (1-v)-
      x*((F-A-C)*Ring.inverse (x-z)+(P-A-D)*Ring.inverse (x-1))
    let F2 := -(W*Ring.inverse v)-(E-A-B)*Ring.inverse (v-1)-
      x*((G-B-C)*Ring.inverse (y-z)+(Q-B-D)*Ring.inverse (y-1))
    let F3 := -(V*Ring.inverse z)-(F-A-C)*Ring.inverse (z-x)-
      (G-B-C)*Ring.inverse (z-y)-(S-C-D)*Ring.inverse (z-1)
    let det := x*((-v)*x+z)+(x*v^2*x-z^2)+(v*z^2-x*v^2*z)
    IsUnit Z →
      d1*F1=x*h1-h2+h3 ∧ d2*F2=x*v^2*h1-v*h2+h3 ∧
      d3*F3=z^2*h1-z*h2+x*h3 ∧ Z*det=d1*d2*d3 ∧
      ((F1=0 ∧ F2=0 ∧ F3=0) ↔
        (h1=0 ∧ h2=0 ∧ h3=0 ∧ IsUnit L ∧ v= -(W*z*Ring.inverse L))) := by
  intro y L Z h1 h2 h3 d1 d2 d3 F1 F2 F3 det unit
  have dv : Z*det=d1*d2*d3 := by
    dsimp only [Z,det,d1,d2,d3,y]
    ring
  simp only [Z, IsUnit.mul_iff] at unit
  obtain ⟨⟨⟨⟨⟨⟨⟨uv,uz⟩,uv1⟩,uxz⟩,uyz⟩,ux⟩,uy⟩,uz1⟩ := unit
  have swap (a b : R) (h : IsUnit (a-b)) : IsUnit (b-a) := by
    rw [← neg_sub]
    exact h.neg
  have vv := swap _ _ uv1
  have zx := swap _ _ uxz
  have zy := swap _ _ uyz
  have hA : d1*F1=x*h1-h2+h3 := by
    dsimp only [d1,F1,h1,h2,h3,L,y]
    subst U V W H
    linear_combination -(E-A-B)*(x-z)*(x-1)*(Ring.mul_inverse_cancel (1-v) uv1)
      -x*(F-A-C)*(1-v)*(x-1)*(Ring.mul_inverse_cancel (x-z) uxz)
      -x*(P-A-D)*(1-v)*(x-z)*(Ring.mul_inverse_cancel (x-1) ux)
      +(v*x^2-v*x*z-v*x-x^2+x*z+x-z)*c0
  have hB : d2*F2=x*v^2*h1-v*h2+h3 := by
    dsimp only [d2,F2,h1,h2,h3,L,y]
    subst U V W H
    linear_combination -(F+P+S-(A+C+D))*(v-1)*(y-z)*(y-1)*(Ring.mul_inverse_cancel v uv)
      -(E-A-B)*v*(y-z)*(y-1)*(Ring.mul_inverse_cancel (v-1) vv)
      -x*(G-B-C)*v*(v-1)*(y-1)*(Ring.mul_inverse_cancel (y-z) uyz)
      -x*(Q-B-D)*v*(v-1)*(y-z)*(Ring.mul_inverse_cancel (y-1) uy)
      -v*(v^2*x^2-v*x^2-v*x*z-v*x+x*z+x+z)*c0
  have hC : d3*F3=z^2*h1-z*h2+x*h3 := by
    dsimp only [d3,F3,h1,h2,h3,L,y]
    subst U V W H
    linear_combination -(E+P+Q-(A+B+D))*(z-x)*(z-y)*(z-1)*(Ring.mul_inverse_cancel z uz)
      -(F-A-C)*z*(z-y)*(z-1)*(Ring.mul_inverse_cancel (z-x) zx)
      -(G-B-C)*z*(z-x)*(z-1)*(Ring.mul_inverse_cancel (z-y) zy)
      -(S-C-D)*z*(z-x)*(z-y)*(Ring.mul_inverse_cancel (z-1) uz1)
      -z*(v*x^2-v*x*z+v*x-x*z+x+z^2-z)*c0
  refine ⟨hA,hB,hC,dv,?_⟩
  constructor
  · rintro ⟨a,b,c⟩
    rw [a,mul_zero] at hA
    rw [b,mul_zero] at hB
    rw [c,mul_zero] at hC
    have e1 : x*(1+v)*h1-h2=0 := by
      apply uv1.mul_right_inj.mp
      rw [mul_zero]
      linear_combination hB-hA
    have e2 : (z+x)*h1-h2=0 := by
      apply zx.mul_right_inj.mp
      rw [mul_zero]
      linear_combination x*hA-hC
    have one : h1=0 := by
      apply zy.mul_right_inj.mp
      rw [mul_zero]
      dsimp only [y]
      linear_combination e2-e1
    have two : h2=0 := by linear_combination x*(1+v)*one-e1
    have thr : h3=0 := by linear_combination -x*one+two-hA
    have ll : L*v= -(W*z) := eq_neg_of_add_eq_zero_left thr
    have ul : IsUnit L := (IsUnit.mul_iff.mp (show IsUnit (L*v) by
      rw [ll]; exact (uw.mul uz).neg)).1
    refine ⟨one,two,thr,ul,?_⟩
    apply ul.mul_right_inj.mp
    linear_combination ll + W*z*(Ring.mul_inverse_cancel L ul)
  · rintro ⟨a,b,c,_⟩
    have ud1 : IsUnit d1 := (uv1.mul uxz).mul ux
    have ud2 : IsUnit d2 := ((uv.mul vv).mul uyz).mul uy
    have ud3 : IsUnit d3 := ((uz.mul zx).mul zy).mul uz1
    refine ⟨ud1.mul_right_inj.mp ?_,ud2.mul_right_inj.mp ?_,ud3.mul_right_inj.mp ?_⟩
    · simp only [hA,a,b,c,mul_zero,sub_zero,add_zero]
    · simp only [hB,a,b,c,mul_zero,sub_zero,add_zero]
    · simp only [hC,a,b,c,mul_zero,sub_zero,add_zero]

set_option maxHeartbeats 2000000 in
private theorem topIdentity {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q U V W H p q r s d t a b c e k : K)
    (x y z : T) (tr : T →ₗ[K] K)
    (h0 : tr 1 = 0) (h1 : tr x=0) (h2 : tr (x^2)=0)
    (h3 : tr y=0) (h4 : tr (x*y)=0) (h5 : tr (x^2*y)=1)
    (hy : y^2 = p • x^2 + r • x + d • (1:T) + (q • x + s • (1:T))*y)
    (hx : x^3 = a • x^2 + c • x + k • (1:T) + (t • x^2 + b • x + e • (1:T))*y)
    (hz : A • x+B • y+C • z+D • (1:T)=0)
    (nc : C ≠ 0) (nf : F ≠ 0)
    (ht : F*(A*t+B)=C*E)
    (hpq : A+B*(p*t+q)=0) :
    let ι := algebraMap K T
    tr ((ι E*y+ι F*z+ι P)*((ι U*z+ι V)*x+ι H*z) -
        (ι G*z+ι Q)*(ι W*z)) = A*E*U/C := by
  intro ι
  have h6 : tr (x^3) = t := by
    rw [hx]
    simp [add_mul,h0,h1,h2,h3,h4,h5]
  have h7 : tr (y^2) = 0 := by
    rw [hy]
    simp [add_mul,h0,h1,h2,h3,h4]
  have h8 : tr (x*y^2) = p*t+q := by
    rw [hy, show x*(p • x^2 + r • x + d • (1:T) + (q • x + s • (1:T))*y) =
      p • x^3 + r • x^2 + d • x + q • (x^2*y) + s • (x*y) by
        simp only [Algebra.smul_def]; ring]
    simp [h6,h5,h2,h1,h4]
  have red (m : T) : A*tr (x*m)+B*tr (y*m)+C*tr (z*m)+D*tr m=0 := by
    have eq : A • (x*m)+B • (y*m)+C • (z*m)+D • m=0 := by
      have hh := congrArg (fun l => l*m) hz
      simpa only [add_mul,smul_mul_assoc,one_mul,zero_mul] using hh
    simpa using congrArg tr eq
  have z0 : tr z=0 := by
    apply (mul_eq_zero.mp (show C*tr z = 0 by simpa [h0,h1,h3] using red 1)).resolve_left nc
  have xz : tr (x*z) = 0 := by
    apply (mul_eq_zero.mp (show C*tr (x*z)=0 by
      simpa only [← sq,mul_comm y x,mul_comm z x,h1,h2,h4,mul_zero,zero_add,add_zero] using red x)).resolve_left nc
  have yz : tr (y*z) = 0 := by
    apply (mul_eq_zero.mp (show C*tr (y*z)=0 by
      simpa only [← sq,mul_comm z y,h3,h7,h4,mul_zero,zero_add,add_zero] using red y)).resolve_left nc
  have zz : tr (z^2) = 0 := by
    apply (mul_eq_zero.mp (show C*tr (z^2)=0 by
      simpa only [← sq,xz,yz,z0,mul_zero,zero_add,add_zero] using red z)).resolve_left nc
  have xyz : tr (x*y*z) = 0 := by
    have ee := red (x*y)
    rw [show x*(x*y)=x^2*y by ring, show y*(x*y)=x*y^2 by ring, mul_comm z (x*y),
        h5,h8,h4,mul_one,hpq,zero_add,mul_zero,add_zero] at ee
    exact (mul_eq_zero.mp ee).resolve_left nc
  have xxz : F*tr (x^2*z)= -E := by
    have ee := red (x^2)
    rw [show x*x^2=x^3 by ring, mul_comm y (x^2),mul_comm z (x^2),h6,h5,h2,mul_one] at ee
    apply mul_left_cancel₀ nc
    linear_combination F*ee-ht
  have xzz : F*tr (x*z^2)=A*E/C := by
    have ee := red (x*z)
    rw [show x*(x*z)=x^2*z by ring,show y*(x*z)=x*y*z by ring,show z*(x*z)=x*z^2 by ring,xyz,xz] at ee
    apply (eq_div_iff nc).mpr
    linear_combination F*ee-A*xxz
  have de :
      (ι E*y+ι F*z+ι P)*((ι U*z+ι V)*x+ι H*z)-(ι G*z+ι Q)*(ι W*z) =
      (E*U) • (x*y*z) + (F*U) • (x*z^2) + (P*U+F*V) • (x*z) +
      (E*V) • (x*y) + (P*V) • x + (E*H) • (y*z) +
      (F*H-G*W) • z^2 + (P*H-Q*W) • z := by
    simp only [ι,Algebra.smul_def,map_add,map_mul,map_sub]
    ring
  rw [de]
  simp only [map_add,map_smul,smul_eq_mul,xyz,xz,h4,h1,yz,zz,z0,mul_zero,add_zero,zero_add]
  rw [show F*U*tr (x*z^2) = U*(F*tr (x*z^2)) by ring,xzz]
  ring

private theorem alongFace {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (x : T) (φ : T →ₐ[K] K) (ker : ∀ h : T, φ h = 0 ↔ ∃ j : T, h=x*j)
    (a : T) (ha : x*a=0) (g : T) : g*a=φ g • a := by
  have hh : φ (g-φ g • (1:T))=0 := by simp
  obtain ⟨j,hj⟩ := (ker _).mp hh
  have z := congrArg (fun l : T => l*a) hj
  simpa only [sub_mul,smul_mul_assoc,one_mul,mul_right_comm x j a,ha,zero_mul,sub_eq_zero] using z

set_option maxHeartbeats 1200000 in
private theorem adjAnn {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (x N Z : T) (c σ : K) (tr : T →ₗ[K] K) (φ : T →ₐ[K] K)
    (ker : ∀ h : T, φ h = 0 ↔ ∃ j : T, h=x*j)
    (perf : ∀ h : T, (∀ g : T, tr (h*g) = 0) → h = 0)
    (uz : IsUnit Z) (nc : c ≠ 0) (ns : σ ≠ 0) (xn : x*N=0)
    (read : tr (Z*N)/c = σ) :
    let ρ := fun h : T => tr (Z*h)/c
    (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
    σ ≠ 0 ∧ N ≠ 0 ∧
    (∀ h : T, x*h = 0 ↔ ∃ a : K, h = a • N) ∧
    (∀ h j : T, ρ (N*(h*j)) = σ * φ h * φ j) ∧
    (N^2 = 0 ↔ φ N = 0) := by
  intro ρ
  have nn : N ≠ 0 := by
    intro eq
    apply ns
    rw [←read,eq,mul_zero,map_zero,zero_div]
  have pe (h : T) (hv : ∀ j : T, ρ (h*j) = 0) : h = 0 := by
    apply uz.mul_right_inj.mp
    rw [mul_zero]
    apply perf
    intro g
    rw [mul_assoc]
    exact (div_eq_zero_iff.mp (hv g)).resolve_right nc
  have eval (a : T) (ha : x*a = 0) (g : T) : ρ (a*g) = φ g * ρ a := by
    rw [mul_comm a g,alongFace x φ ker a ha]
    simp only [ρ,mul_smul_comm,map_smul,smul_eq_mul]
    ring
  refine ⟨pe,ns,nn,?_,?_,?_⟩
  · intro h
    constructor
    · intro eh
      refine ⟨ρ h/σ,sub_eq_zero.mp (pe _ ?_)⟩
      intro g
      rw [sub_mul]
      have a : ∀ m n : T, ρ (m-n) = ρ m - ρ n := by
        intro m n
        simp only [ρ,mul_sub,map_sub,sub_div]
      have b (l : K) (m : T) : ρ (l • m) = l * ρ m := by
        simp only [ρ,mul_smul_comm,map_smul,smul_eq_mul]
        ring
      rw [a,eval h eh,smul_mul_assoc,b,eval N xn,show ρ N=σ from read]
      field_simp
      ring
    · rintro ⟨l,rfl⟩
      rw [mul_smul_comm,xn,smul_zero]
  · intro h j
    rw [eval N xn,map_mul,show ρ N=σ from read]
    ring
  · rw [sq,alongFace x φ ker N xn,smul_eq_zero]
    exact or_iff_left nn

set_option maxHeartbeats 1600000 in
private theorem faceScalar {K : Type} [Field K] (C D W H X Y z v w c : K)
    (nc : C ≠ 0) (nd : D ≠ 0) (nw : W ≠ 0) (nh : H ≠ 0)
    (nx : X ≠ 0) (ny : Y ≠ 0) (n : c ≠ 0)
    (ex : X = -(H+W)) (ey : Y= -(C+D))
    (ez : z= -D/C) (ev : v= -W/H)
    (hw : (-(z*(H*z)))*w=c/C) :
    let σ := (1/H+1/X)*(1/D+1/Y)
    σ ≠ 0 ∧
    v*z*(1-v)*(-z)*(-z)*(-1)*(-1)*(z-1) * (((1-v)*(-z)*(z-1))⁻¹)^2 * w/c = σ := by
  intro σ
  have nz' : z ≠ 0 := by rw [ez]; exact div_ne_zero (neg_ne_zero.mpr nd) nc
  have iv : 1-v = -X/H := by rw [ev,ex]; field_simp; ring
  have iz : z-1 = Y/C := by rw [ez,ey]; field_simp; ring
  have ie : σ = W*C/(H*X*D*Y) := by
    unfold σ
    field_simp
    rw [ex,ey]
    ring
  refine ⟨?_, ?_⟩
  · rw [ie]
    exact div_ne_zero (mul_ne_zero nw nc) (mul_ne_zero (mul_ne_zero (mul_ne_zero nh nx) nd) ny)
  have tw : w=(c/C)/(-(z*(H*z))) := by
    apply (eq_div_iff (neg_ne_zero.mpr (mul_ne_zero nz' (mul_ne_zero nh nz')))).mpr
    rw [mul_comm,hw]
  rw [tw,ie,iv,iz,ez,ev]
  field_simp

set_option maxHeartbeats 2300000 in
private theorem faceRead {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q S U V W H : K) (x y z v N : T) (tr : T →ₗ[K] K) (φ : T →ₐ[K] K)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D))
    (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (s0 : S=0)
    (nc : C ≠ 0) (nd : D ≠ 0) (nw : W ≠ 0) (nh : H ≠ 0)
    (ne : E-A-B ≠ 0) (ns : S-C-D ≠ 0) (n : A*E*U ≠ 0)
    (px : φ x=0) (py : φ y=0)
    (ker : ∀ h : T, φ h = 0 ↔ ∃ j : T, h=x*j) :
    let ι := algebraMap K T
    let L := (ι U*z+ι V)*x+ι H*z
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let R := (1-v)*(y-z)*(z-1)
    let σ := (1/H+1/(E-A-B))*(1/D+1/(S-C-D))
    IsUnit R →
    ι A*x+ι B*y+ι C*z+ι D = 0 →
    (ι U*z+ι V)*x*v+ι W*z+ι H*z*v = 0 →
    x*N = 0 → z*N = -(ι E*y+ι F*z+ι P+v*(ι G*z+ι Q)) →
    tr ((ι E*y+ι F*z+ι P)*L-(ι G*z+ι Q)*(ι W*z)) = A*E*U/C →
    φ z = -D/C ∧ φ v = -W/H ∧ σ ≠ 0 ∧
    tr (Z * Ring.inverse R ^ 2 * N) / (A*E*U) = σ := by
  intro ι L Z R σ ur h1 h3 xn zn htop
  have m (w : K) : φ (ι w) = w := φ.commutes w
  have e := congrArg φ h1
  simp only [map_add,map_mul,m,px,py,mul_zero,zero_add,map_zero] at e
  have pz : φ z = -D/C := by
    apply (eq_div_iff nc).mpr
    linear_combination e
  have nz : φ z ≠ 0 := by rw [pz]; exact div_ne_zero (neg_ne_zero.mpr nd) nc
  have pv : φ v = -W/H := by
    have b := congrArg φ h3
    simp only [map_add,map_mul,m,px,mul_zero,zero_mul,zero_add,map_zero] at b
    apply (eq_div_iff nh).mpr
    apply mul_left_cancel₀ nz
    linear_combination b
  have eq : (ι E*y+ι F*z+ι P)*L-(ι G*z+ι Q)*(ι W*z) = (-(z*L))*N := by
    unfold L
    linear_combination ((ι U*z+ι V)*x+ι H*z)*zn - (ι G*z+ι Q)*h3
  rw [eq,alongFace x φ ker N xn,map_smul,smul_eq_mul] at htop
  simp only [L,map_neg,map_mul,map_add,m,px,mul_zero,zero_add] at htop
  have ex : E-A-B = -(H+W) := by linear_combination c3+c4+c0+s0
  have ey : S-C-D = -(C+D) := by linear_combination s0
  obtain ⟨nsig,read⟩ := faceScalar C D W H (E-A-B) (S-C-D) (φ z) (φ v) (tr N) (A*E*U)
    nc nd nw nh ne ns n ex ey pz pv htop
  refine ⟨pz,pv,nsig,?_⟩
  have pinv : φ (Ring.inverse R) = (φ R)⁻¹ := by
    apply mul_left_cancel₀ (ur.map φ).ne_zero
    rw [←map_mul,Ring.mul_inverse_cancel R ur,map_one,mul_inv_cancel₀ (ur.map φ).ne_zero]
  rw [alongFace x φ ker N xn,map_smul,smul_eq_mul,map_mul,map_pow,pinv]
  simp only [Z,R,map_mul,map_sub,map_one,px,py,zero_sub]
  exact read

private theorem regularTwist {T : Type} [CommRing T] (Z R : T)
    (uz : IsUnit Z) (ur : IsUnit R) : IsUnit (Z*Ring.inverse R^2) := by
  have ui : IsUnit (Ring.inverse R) :=
    (IsUnit.mul_iff.mp (show IsUnit (R*Ring.inverse R) by
      rw [Ring.mul_inverse_cancel R ur]; exact isUnit_one)).2
  exact uz.mul (ui.pow 2)

set_option maxHeartbeats 3200000 in
theorem Conway.Proofs.sixPointTripleAdjoint :
    Conway.Targets.sixPointResidueProduct → Conway.Targets.sixPointTripleAdjoint := by
  intro prev K _ A B C D E F G P Q S U V W H c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25
  intro p q r s d J t a b c e k
  have nbg := mul_ne_zero n2 n7
  have hp : B*G*p = -(A*F) := mul_div_cancel₀ _ nbg
  have hq : B*G*q = C*E-B*F-A*G := mul_div_cancel₀ _ nbg
  have hr : B*G*r = C*P-D*F-A*S := mul_div_cancel₀ _ nbg
  have hs : B*G*s = C*Q-D*G-B*S := mul_div_cancel₀ _ nbg
  have hd : B*G*d = -(D*S) := mul_div_cancel₀ _ nbg
  have hJ : J = -(B*U*p) := rfl
  have np : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero n1 n6)) nbg
  have nj : J ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero n2 n11) np)
  have ht : J*t = A*U+B*U*q := mul_div_cancel₀ _ nj
  have ha : J*a = A*W+B*(U*r+H*p) := mul_div_cancel₀ _ nj
  have hb : J*b = B*W+H*A+U*D-C*V+B*(U*s+H*q) := mul_div_cancel₀ _ nj
  have hc : J*c = D*W+B*(U*d+H*r) := mul_div_cancel₀ _ nj
  have he : J*e = H*D+B*H*s := mul_div_cancel₀ _ nj
  have hk : J*k = B*H*d := mul_div_cancel₀ _ nj
  let u := B*F/(C*E)
  have hu : u * (1 - t * (p*t + q)) = 1 := by
    dsimp [u,t,J,p,q]
    field_simp
    <;> ring
  have sol := splitField A B C D E F G P Q S U V W H p q r s d J t a b c e k
    hp hq hr hs hd hJ ht ha hb hc he hk n3 nbg nj
  refine ⟨sol,?_,?_⟩
  · intro R _ _ x v z ι
    exact chartRows (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) x v z
      (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c0)
      (by simpa only [map_add,map_sub] using congrArg ι c1)
      (by simpa only [map_add,map_sub] using congrArg ι c2)
      (by simpa only [map_add,map_sub] using congrArg ι c3)
      (by simpa only [map_add,map_sub] using congrArg ι c4)
      ((isUnit_iff_ne_zero.mpr n13).map ι)
  intro f0 f1 g0 g1 f g I T x y z ι L v Z R N σ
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

  have units := cutUnits A B C D E F G P Q S U V W H x y z
    c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 h1 h2 h3
  have hz := h1
  rw [sm1] at h1
  simp only [sm] at h1 h2 h3
  obtain ⟨ul,ev,uz,ur,r3,xn,zn⟩ :=
    markedRows (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) x y z
      (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg ι c0)
      (by simpa only [map_add,map_sub] using congrArg ι c1)
      (by simpa only [map_add,map_sub] using congrArg ι c2)
      (by simpa only [map_add,map_sub] using congrArg ι c3)
      (by simpa only [map_add,map_sub] using congrArg ι c4)
      (by rw [n10,map_zero]) ((isUnit_iff_ne_zero.mpr n13).map ι) h1 h2 h3 units
  have zd : d = 0 := by simp [d,n10]
  have zk : k = 0 := by simp [k,zd]
  obtain ⟨φ,px,py,ker⟩ := quotientAtZero f g
    (by simp [f,f0,f1,zd]) (by simp [g,g0,g1,zk]) v ev
  obtain ⟨tr,hn,perf,_⟩ := prev K p q r s d t a b c e k u hu
  have ex : (Ideal.Quotient.mk I) (Polynomial.C Polynomial.X) = x := rfl
  have ey : (Ideal.Quotient.mk I) Polynomial.X = y := rfl
  have z0 : tr 1 = 0 := by simpa using hn 1 0 (by simp) (by simp)
  have z1 : tr x = 0 := by simpa [ex] using hn Polynomial.X 0 (Polynomial.natDegree_X_le.trans (by decide)) (by simp)
  have z2 : tr (x^2) = 0 := by simpa [ex] using hn (Polynomial.X^2) 0 (Polynomial.natDegree_X_pow_le _) (by simp)
  have z3 : tr y = 0 := by simpa [ey, Polynomial.coeff_one] using hn 0 1 (by simp) (by simp)
  have z4 : tr (x*y) = 0 := by simpa [ex,ey, Polynomial.coeff_X] using hn 0 Polynomial.X (by simp) (Polynomial.natDegree_X_le.trans (by decide))
  have z5 : tr (x^2*y) = 1 := by simpa [ex,ey, Polynomial.coeff_X_pow] using hn 0 (Polynomial.X^2) (by simp) (Polynomial.natDegree_X_pow_le _)
  have ht1 : F*(A*t+B)=C*E := by
    dsimp [t,J,p,q]
    field_simp
    <;> ring
  have hpq : A+B*(p*t+q)=0 := by
    dsimp [t,J,p,q]
    field_simp
    <;> ring
  have hh := topIdentity A B C D E F G P Q U V W H p q r s d t a b c e k
    x y z tr z0 z1 z2 z3 z4 z5 hy hx hz n3 n6 ht1 hpq
  have nc := mul_ne_zero (mul_ne_zero n1 n5) n11
  obtain ⟨pz,pv,ns,read⟩ := faceRead A B C D E F G P Q S U V W H x y z v N tr φ
    c0 c3 c4 n10 n3 n4 n13 n14 n16 n21 nc px py ker ur h1 r3 xn zn hh
  refine ⟨ul,ev,uz,ur,h1,h2,r3,xn,zn,φ,tr,px,py,pz,pv,ker,hn,?_⟩
  exact adjAnn x N (Z*Ring.inverse R^2) (A*E*U) σ tr φ ker perf
    (regularTwist Z R uz ur) nc ns xn read
