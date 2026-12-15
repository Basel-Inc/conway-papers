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
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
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
  have plus (n10 : S=0) : H+W ≠ 0 := by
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
  · have hy : y = 0 := (sub_eq_zero.mp eq).symm.trans hx
    have e0 : S=0 := (mul_eq_zero.mp (show S*z=0 by simpa [hx,hy] using h2)).resolve_right oz
    apply mul_ne_zero (plus e0) oz
    rw [hx] at h
    linear_combination h
  · exact nxy hx eq

set_option maxHeartbeats 2200000 in
private theorem cutUnits {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (A B C D E F G P Q S U V W H : K) (x y z : R)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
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
    (w0 : IsUnit W)
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0)
    (units : IsUnit (z*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)*((U*z+V)*x+H*z)*((U*z+V)*x+H*z+W*z))) :
    let L := (U*z+V)*x+H*z
    let v := -(W*z*Ring.inverse L)
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let R := (1-v)*(y-z)*(z-1)
    let N := -((E*y+F*z+P+v*(G*z+Q))*Ring.inverse z)
    IsUnit L ∧ y = x*v ∧ IsUnit Z ∧ IsUnit R ∧
    (U*z+V)*x*v+W*z+H*z*v = 0 ∧
    x*N = S ∧ z*N = -(E*y+F*z+P+v*(G*z+Q)) := by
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

  refine ⟨ul,ev,?_,(hu.mul uyz).mul uz1,h3',?_⟩
  · simp only [Z,IsUnit.mul_iff,hv,uz,hu,uxz,uyz,ux,uy,uz1,and_self]
  have zn : z*N = -(E*y+F*z+P+v*(G*z+Q)) := by
    unfold N
    linear_combination -(E*y+F*z+P+v*(G*z+Q))*(Ring.mul_inverse_cancel z uz)
  refine ⟨uz.mul_right_inj.mp ?_,zn⟩
  linear_combination x*zn-h2+(G*z+Q)*ev

set_option maxHeartbeats 1300000 in
private theorem fromChannels : 
∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
  (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
  (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
  (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
  (∀ i j k : Fin 6, i < j → j < k → (i,j,k) ≠ (0,1,2) → (i,j,k) ≠ (3,4,5) → σ i j + σ i k + σ j k ≠ 0) →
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
  E+F+G+P+Q+S=2*(A+B+C+D) ∧ U=E+F+G-(A+B+C) ∧ V=E+P+Q-(A+B+D) ∧
  W=F+P+S-(A+C+D) ∧ H=G+Q+S-(B+C+D) ∧ A ≠ 0 ∧
  B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
  E ≠ 0 ∧ F ≠ 0 ∧ G ≠ 0 ∧
  P ≠ 0 ∧ Q ≠ 0 ∧
  U ≠ 0 ∧ V ≠ 0 ∧ W ≠ 0 ∧
  H ≠ 0 ∧ A+B+C+D ≠ 0 ∧ E-A-B ≠ 0 ∧
  F-A-C ≠ 0 ∧ G-B-C ≠ 0 ∧ P-A-D ≠ 0 ∧
  Q-B-D ≠ 0 ∧ S-C-D ≠ 0 ∧ U-A-B-C ≠ 0 ∧
  V-A-B-D ≠ 0 ∧ W-A-C-D ≠ 0 ∧ H-B-C-D ≠ 0 := by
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
  dsimp [A, B, C, D, E, F, G, P, Q, S, U, V, W, H]
  refine ⟨?_,?_,?_,?_,?_,
    pair 1 5 (by decide),
    pair 2 5 (by decide),
    pair 3 5 (by decide),
    pair 4 5 (by decide),
    triple 1 2 5 (by decide) (by decide) (by decide) (by decide),
    triple 1 3 5 (by decide) (by decide) (by decide) (by decide),
    triple 2 3 5 (by decide) (by decide) (by decide) (by decide),
    triple 1 4 5 (by decide) (by decide) (by decide) (by decide),
    triple 2 4 5 (by decide) (by decide) (by decide) (by decide),
    pair 0 4 (by decide),
    pair 0 3 (by decide),
    pair 0 2 (by decide),
    pair 0 1 (by decide),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (r1+r2+r3+r4+r5-r0)/2
  · linear_combination (r0+r4-r1-r2-r3-r5)/2
  · linear_combination (r0+r3-r1-r2-r4-r5)/2
  · linear_combination (r0+r2-r1-r3-r4-r5)/2
  · linear_combination (r0+r1-r2-r3-r4-r5)/2
  · intro e
    apply pair 0 5 (by decide)
    linear_combination r5 - e
  · intro e
    apply pair 1 2 (by decide)
    linear_combination e
  · intro e
    apply pair 1 3 (by decide)
    linear_combination e
  · intro e
    apply pair 2 3 (by decide)
    linear_combination e
  · intro e
    apply pair 1 4 (by decide)
    linear_combination e
  · intro e
    apply pair 2 4 (by decide)
    linear_combination e
  · intro e
    apply pair 3 4 (by decide)
    linear_combination e
  · intro e
    apply triple 1 2 3 (by decide) (by decide) (by decide) (by decide)
    linear_combination e - (r0+r4-r1-r2-r3-r5)/2
  · intro e
    apply triple 1 2 4 (by decide) (by decide) (by decide) (by decide)
    linear_combination e - (r0+r3-r1-r2-r4-r5)/2
  · intro e
    apply triple 1 3 4 (by decide) (by decide) (by decide) (by decide)
    linear_combination e - (r0+r2-r1-r3-r4-r5)/2
  · intro e
    apply triple 2 3 4 (by decide) (by decide) (by decide) (by decide)
    linear_combination e - (r0+r1-r2-r3-r4-r5)/2

private theorem regularTwist {T : Type} [CommRing T] (Z R : T)
    (uz : IsUnit Z) (ur : IsUnit R) : IsUnit (Z*Ring.inverse R^2) := by
  have ui : IsUnit (Ring.inverse R) :=
    (IsUnit.mul_iff.mp (show IsUnit (R*Ring.inverse R) by
      rw [Ring.mul_inverse_cancel R ur]; exact isUnit_one)).2
  exact uz.mul (ui.pow 2)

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

open scoped TensorProduct
set_option maxHeartbeats 1900000 in
private theorem mixedSix (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (tr : T →ₗ[K] K) (ρ : T → K)
    (V : T) (scale : K) (ns : scale ≠ 0)
    (convert : ∀ h : T, tr (V*h) = scale * ρ h)
    (perfect : ∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0)
    (D : TensorProduct K T T)
    (hd : ∀ z : T, (TensorProduct.lid K T)
      (TensorProduct.map (tr.comp (LinearMap.mul K T z)) (LinearMap.id : T →ₗ[K] T) D) = z)
    (P Q : Fin 6 → T) (M : Fin 6 → Fin 6 → K)
    (ht : (Algebra.TensorProduct.includeLeft : T →ₐ[K] TensorProduct K T T) V *
       (∑ i : Fin 6, ∑ j : Fin 6, M j i • (P i ⊗ₜ[K] Q j)) = scale • D) :
    let L := fun g : T => fun i : Fin 6 => ρ (P i*g)
    let R := fun g : T => fun j : Fin 6 => ρ (Q j*g)
    let G := fun b : Fin 6 → K => ∑ i : Fin 6, ∑ j : Fin 6, (M j i * b i) • Q j
    let H := fun c : Fin 6 → K => ∑ i : Fin 6, ∑ j : Fin 6, (M j i * c j) • P i
    (∀ g : T, G (L g) = g ∧ H (R g) = g) ∧
    (∀ b c : Fin 6 → K, L (G b) = b ∧ R (H c) = c ∧
       ρ (G b * H c) = ∑ i : Fin 6, ∑ j : Fin 6, M j i * b i * c j) := by
  intro L R G H
  let _ : FiniteDimensional K T := Module.Finite.of_surjective nf.toLinearMap nf.surjective
  let lc (g : T) := (TensorProduct.lid K T).toLinearMap.comp
    (TensorProduct.map (tr.comp (LinearMap.mul K T g)) (LinearMap.id : T →ₗ[K] T))
  have rid (g : T) : G (L g) = g := by
    have ed : lc g D = g := hd g
    have term (i j : Fin 6) : lc g
        ((Algebra.TensorProduct.includeLeft : T →ₐ[K] TensorProduct K T T) V *
        (M j i • (P i ⊗ₜ[K] Q j))) = scale • ((M j i * L g i) • Q j) := by
      rw [mul_smul_comm,Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,one_mul]
      simp only [lc,map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe, TensorProduct.map_tmul,
          LinearMap.id_apply,LinearMap.mul_apply',TensorProduct.lid_tmul]
      rw [show g * (V * P i) = V * (P i * g) by ring,convert]
      dsimp [L]
      simp only [smul_smul]
      congr 1
      ring
    have ff := congrArg (lc g) ht
    simp only [Finset.mul_sum,map_sum,term,map_smul,ed] at ff
    apply (smul_right_injective T ns)
    simpa only [G, Finset.smul_sum] using ff
  have dual (b : Fin 6 → K) (g : T) :
      ρ (G b * g) = ∑ i : Fin 6, ∑ j : Fin 6, M j i * b i * R g j := by
    apply mul_left_cancel₀ ns
    rw [← convert]
    dsimp [G,R]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,map_sum,map_smul,
      smul_eq_mul,convert]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have oid (g : T) : H (R g) = g := by
    apply sub_eq_zero.mp
    apply perfect
    intro j
    have dual' : ρ (H (R g) * j) = ρ (G (L j) * g) := by
      rw [dual]
      apply mul_left_cancel₀ ns
      rw [← convert]
      dsimp [H,L]
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
        smul_eq_mul,convert]
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      ring
    rw [rid,mul_comm j] at dual'
    apply mul_left_cancel₀ ns
    rw [←convert,sub_mul,mul_sub,map_sub,convert,convert,dual',sub_self,mul_zero]
  have right (Z : Fin 6 → T) (J : (Fin 6 → K) → T)
      (hJ : ∀ g : T, J (fun i => ρ (Z i*g)) = g) (w : Fin 6 → K) :
      (fun i => ρ (Z i*J w)) = w := by
    let read : T →ₗ[K] (Fin 6 → K) := LinearMap.pi (fun i =>
      (scale⁻¹) • (tr.comp (LinearMap.mul K T (V * Z i))))
    have eq (g : T) : read g = fun i => ρ (Z i*g) := by
      funext i
      change scale⁻¹ * tr (V * Z i * g) = _
      rw [mul_assoc,convert,inv_mul_cancel_left₀ ns]
    have inj : Function.Injective read := by
      intro a b hab
      rw [eq,eq] at hab
      exact (hJ a).symm.trans ((congrArg J hab).trans (hJ b))
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank nf.finrank_eq.symm).mp inj
    obtain ⟨g,rfl⟩ := sur w
    rw [eq, hJ]
  refine ⟨fun g => ⟨rid g,oid g⟩,fun b c => ?_⟩
  have h1 : L (G b) = b := right P G rid b
  have h2 : R (H c) = c := right Q H oid c
  exact ⟨h1,h2,by rw [dual,h2]⟩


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




private theorem convertSix (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (nf : (Fin 6 → K) ≃ₗ[K] T) (x y Z : T) (u A B C E F U : K)
    (form : ∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
        (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y)
    (nA : A ≠ 0) (nC : C ≠ 0) (nE : E ≠ 0) (nU : U ≠ 0)
    (ueq : u = B*F/(C*E))
    (tr : T →ₗ[K] K)
    (v0 : tr 1 = 0) (v1 : tr x = 0) (v2 : tr (x^2) = 0) (v3 : tr y = 0)
    (v4 : tr (x*y) = 0) (v5 : tr (x^2*y) = u) :
    ∀ h : T, tr (Z*h) = (A*B*U*F/C)*(nf.symm (Z*h) 5 / (A*E*U)) := by
  have eq (g : T) : tr g = u * nf.symm g 5 := by
    obtain ⟨w,rfl⟩ := nf.surjective g
    rw [nf.symm_apply_apply,form]
    simp [add_mul,v0,v1,v2,v3,v4,v5]
    exact mul_comm _ _
  intro h
  rw [eq, ueq]
  field_simp

private theorem agreeTop (K : Type) [Field K]
    (f g : Polynomial (Polynomial K))
    (hdiv : ∀ h : Polynomial (Polynomial K), ∃! z : Polynomial K × Polynomial K,
      z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
      ∃ m n : Polynomial (Polynomial K),
        h = Polynomial.C z.1 + Polynomial.C z.2 * Polynomial.X + f*m + g*n) :
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T := Polynomial (Polynomial K) ⧸ I
    ∀ w v : T → K,
      (∀ a b : Polynomial K, a.natDegree ≤ 2 → b.natDegree ≤ 2 →
         w (Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X)) = b.coeff 2) →
      (∀ a b : Polynomial K, a.natDegree ≤ 2 → b.natDegree ≤ 2 →
         v (Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X)) = b.coeff 2) →
      ∀ h : T, w h = v h := by
  intro I T w v hw hv h
  obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) h
  obtain ⟨⟨a,b⟩,⟨ha,hb,m,n,heq⟩,_⟩ := hdiv h
  have hh : Ideal.Quotient.mk I h = Ideal.Quotient.mk I (Polynomial.C a+Polynomial.C b*Polynomial.X) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_pair]
    exact ⟨m,n,by linear_combination -heq⟩
  rw [hh,hw a b ha hb,hv a b ha hb]



set_option maxHeartbeats 2000000 in
private theorem applyMixedDual
    (dual : Conway.Targets.sixPointResidueDuality)
    (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (A B C E F U p q r s d t a b c e k : K)
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n11 : U ≠ 0)
    (hu : B*F/(C*E) * (1 - t * (p*t + q)) = 1) :
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    ∀ (j : ((Polynomial (Polynomial K)) ⧸ I) ≃ₐ[K] T),
      let x := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
      let y := j (Ideal.Quotient.mk I Polynomial.X)
      ∀ (nf : (Fin 6 → K) ≃ₗ[K] T) (Z : T) (PB PC : Fin 6 → T) (M : Fin 6 → Fin 6 → K),
      (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
        (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) →
      let ρ := fun g : T => nf.symm (Z*g) 5 / (A*E*U)
      let L := fun g : T => fun j : Fin 6 => ρ (PB j*g)
      let R := fun g : T => fun j : Fin 6 => ρ (PC j*g)
      let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
      let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
      (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) →
      (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) →
        (∀ g : T, GB (L g) = g ∧ GC (R g) = g) ∧
        (∀ u v : Fin 6 → K, L (GB u) = u ∧ R (GC v) = v ∧
          ρ (GB u * GC v) = ∑ j : Fin 6, ∑ k : Fin 6, M k j * u j * v k) := by
  intro f0 f1 g0 g1 f g I j x y nf Z PB PC M form ρ L R GB GC perfect tensor
  let u := B*F/(C*E)
  let i := algebraMap K (TensorProduct K T T)
  let l := (Algebra.TensorProduct.includeLeft : T →ₐ[K] TensorProduct K T T)
  let h := (Algebra.TensorProduct.includeRight : T →ₐ[K] TensorProduct K T T)
  let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
      (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
      (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
  obtain ⟨tr,v0,v1,v2,v3,v4,v5,_,hd,_⟩ :=
    dual K p q r s d t a b c e k u hu T j
  have ns : A*B*U*F/C ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n11) n6) n3
  exact mixedSix K T nf tr ρ Z (A*B*U*F/C) ns
    (convertSix K T nf x y Z u A B C E F U form n1 n3 n5 n11 rfl tr v0 v1 v2 v3 v4 v5)
    perfect Bez hd PB PC M (by
      have zt := tensor (TensorProduct K T T) l h
      simpa only [Bez,l,h,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using zt)


private theorem pivotSix {K : Type} [Field K] (A B C E F G U : K)
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n11 : U ≠ 0) :
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    B*F/(C*E) * (1 - t * (p*t + q)) = 1 := by
  intro p q J t
  dsimp [t,J,p,q]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
private theorem markedRep {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q S U V W H : K) (x y z v : T)
    (rep : ∀ (Y : Type) [CommRing Y] [Algebra K Y] (u w l : Y),
      (A • u+B • w+C • l+D • (1:Y)=0 ∧
       E • (u*w)+F • (u*l)+G • (w*l)+P • u+Q • w+S • l=0 ∧
       U • (u*w*l)+V • (u*w)+W • (u*l)+H • (w*l)=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ y = w ∧ ψ z = l) (ey : y=x*v) :
    let ι := algebraMap K T
    let L := (ι U*z+ι V)*x+ι H*z
    IsUnit L → ι A*x+ι B*y+ι C*z+ι D=0 →
    ι E*(x*y)+ι F*(x*z)+ι G*(y*z)+ι P*x+ι Q*y+ι S*z=0 →
    (ι U*z+ι V)*x*v+ι W*z+ι H*z*v=0 →
    ∀ (Y : Type) [CommRing Y] [Algebra K Y] (u o l : Y),
      let m := algebraMap K Y
      (m A*u+m B*(u*o)+m C*l+m D = 0 ∧
       m E*(u*(u*o))+m F*(u*l)+m G*((u*o)*l)+m P*u+m Q*(u*o)+m S*l=0 ∧
       ((m U*l+m V)*u+m H*l)*o+m W*l=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ v = o ∧ ψ z = l := by
  intro ι L unit eq1 eq2 eq3 Y _ _ u o l m
  have ell : L*v+ι W*z=0 := by unfold L; linear_combination eq3
  have fwd (ψ : T →ₐ[K] Y) (hx : ψ x=u) (hz : ψ z=l) : ψ L=(m U*l+m V)*u+m H*l := by
    simp only [L,ι,m,map_mul,map_add,AlgHom.commutes,hx,hz]
  constructor
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨ψ,⟨hx,hy,hz⟩,uniq⟩ := (rep Y u (u*o) l).mp (by
      simp only [Algebra.smul_def,mul_one]
      refine ⟨h1,h2,?_⟩
      dsimp only [m] at h3
      linear_combination u*h3)
    refine ⟨ψ,⟨hx,?_,hz⟩,?_⟩
    · apply (unit.map ψ).mul_right_inj.mp
      have hh := congrArg ψ ell
      rw [fwd ψ hx hz]
      rw [map_add,map_mul,map_mul,fwd ψ hx hz,show ψ (ι W) = m W from ψ.commutes W,hz,map_zero] at hh
      exact add_right_cancel (hh.trans h3.symm)
    · rintro g ⟨gx,gv,gz⟩
      exact uniq g ⟨gx,by rw [ey,map_mul,gx,gv],gz⟩
  · rintro ⟨ψ,⟨hx,hv,hz⟩,_⟩
    have hy : ψ y=u*o := by rw [ey,map_mul,hx,hv]
    refine ⟨?_,?_,?_⟩
    · simpa only [ι,m,map_add,map_mul,map_zero,AlgHom.commutes,hx,hy,hz] using congrArg ψ eq1
    · simpa only [ι,m,map_add,map_mul,map_zero,AlgHom.commutes,hx,hy,hz] using congrArg ψ eq2
    · simpa only [L,ι,m,map_add,map_mul,map_zero,AlgHom.commutes,hx,hv,hz] using congrArg ψ ell

set_option maxHeartbeats 1400000 in
private theorem blindDenom {T : Type} [CommRing T] (x y z v R : T)
    (uz : IsUnit (v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1))) :
    let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
      z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
    let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
      v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
    let nb : Fin 6 → T := ![1,1,x,1,x,1]
    let nc : Fin 6 → T := ![1,1,x,x,x,x]
    let PB := fun i : Fin 6 => (nb i*R)*Ring.inverse (db i)
    let PC := fun i : Fin 6 => (nc i*R)*Ring.inverse (dc i)
    ∀ i : Fin 6, IsUnit (db i) ∧ IsUnit (dc i) ∧
      db i * PB i = nb i*R ∧ dc i * PC i = nc i*R := by
  intro db dc nb nc PB PC
  simp only [IsUnit.mul_iff] at uz
  obtain ⟨⟨⟨⟨⟨⟨⟨hv,hz⟩,ho⟩,hxz⟩,hyz⟩,hx⟩,hy⟩,hz1⟩ := uz
  have sw (a b : T) (h : IsUnit (a-b)) : IsUnit (b-a) := by rw [← neg_sub]; exact h.neg
  have u (i : Fin 6) : IsUnit (db i) ∧ IsUnit (dc i) := by
    fin_cases i <;>
      simp [db,dc,IsUnit.mul_iff,hv,hz,ho,hxz,hyz,hx,hy,hz1,sw _ _ hxz,sw _ _ hyz,sw _ _ hx,sw _ _ hy,sw _ _ hz1]
  intro i
  obtain ⟨ub,uc⟩ := u i
  refine ⟨ub,uc,?_,?_⟩
  · unfold PB
    linear_combination (nb i*R)*(Ring.mul_inverse_cancel (db i) ub)
  · unfold PC
    linear_combination (nc i*R)*(Ring.mul_inverse_cancel (dc i) uc)

private theorem normalUnique {T : Type} [CommRing T] (v z N M : T)
    (unit : IsUnit (v*z)) (zn : z*N = -M) : N= -(M*Ring.inverse z) := by
  have uz := (IsUnit.mul_iff.mp unit).2
  apply uz.mul_right_inj.mp
  linear_combination zn + M*(Ring.mul_inverse_cancel z uz)

private theorem poleReading {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (nf : (Fin 6 → K) ≃ₗ[K] T) (J N : T) (d : K)
    (PC : Fin 6 → T) (M : Fin 6 → Fin 6 → K) :
    let ρ := fun g : T => nf.symm (J*g) 5 / d
    let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
    let pole := fun b : Fin 6 → K => fun j : Fin 6 => ρ (N*(PC j*GB b))
    ∀ u w : Fin 6 → K, ρ (N*(GB u * GB w)) = ∑ i : Fin 6, ∑ j : Fin 6, M j i * u i * pole w j := by
  intro ρ GB pole u w
  have add (f : Fin 6 → T) : ρ (∑ i, f i) = ∑ i, ρ (f i) := by
    simp only [ρ,Finset.mul_sum,map_sum,Finset.sum_apply,Finset.sum_div]
  have sm (a : K) (f : T) : ρ (a • f) = a * ρ f := by
    simp only [ρ,mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  change ρ (N*((∑ i : Fin 6, ∑ j : Fin 6, (M j i * u i) • PC j) * GB w)) = _
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,add,sm,pole]

set_option maxHeartbeats 1000000 in
private theorem detSkew43 {D : Type} [CommRing D] (x y A B C D0 u s v f g i j R S : D)
    (a : A= -u*f+R*y) (b : B= -u*g-R*x)
    (c : C= -s*f+v*i+S*y) (d : D0= -s*g+v*j-S*x)
    (q1 : x*f+y*g=0) (q2 : x*i+y*j=0) :
    A*D0-B*C = u*v*(i*g-j*f) := by
  rw [a,b,c,d]
  linear_combination (u*S-R*s)*q1+R*v*q2

set_option maxHeartbeats 2200000 in
private theorem specializedDet {T : Type} [CommRing T]
    (A B C D E F G P Q U V W H p q r s J t a b c e x y z : T)
    (h1 : A*x+B*y+C*z+D=0)
    (hf : y^2=p*x^2+r*x+(q*x+s)*y)
    (hg : x^3=a*x^2+c*x+(t*x^2+b*x+e)*y)
    (hp : B*G*p = -(A*F)) (hq : B*G*q = C*E-B*F-A*G)
    (hr : B*G*r = C*P-D*F) (hs : B*G*s = C*Q-D*G)
    (hJ : J = -(B*U*p)) (ht : J*t = A*U+B*U*q)
    (ha : J*a = A*W+B*(U*r+H*p))
    (hb : J*b = B*W+H*A+U*D-C*V+B*(U*s+H*q))
    (hc : J*c = D*W+B*(H*r)) (he : J*e = H*D+B*H*s) :
    C^2 * ((E*y+F*z+P)*((U*z+V)*x+H*z) - (G*z+Q)*(W*z)) =
      A*B*U*F * ((x^2-a*x-c-(t*x+b)*y)*(y-s)-e*(p*x+q*y+r)) := by
  let f := -(p*x+q*y+r)
  let g := y-s
  let i := x^2-a*x-c-(t*x+b)*y
  let j := -e
  let R := A*G
  let S := -B*W+J*(t*x+b)-B*(U*x+H)*q
  have d1 : C*(E*y+F*z+P) = -(B*G)*f+R*y := by
    dsimp only [f,R]
    linear_combination F*h1-x*hp-y*hq-hr
  have d2 : C*(G*z+Q) = -(B*G)*g-R*x := by
    dsimp only [g,R]
    linear_combination G*h1-hs
  have d3 : C*(W*z) = -(B*(U*x+H))*f+J*i+S*y := by
    dsimp only [f,i,S]
    linear_combination W*h1-x^2*hJ+x*ha+hc
  have d4 : C*((U*z+V)*x+H*z) = -(B*(U*x+H))*g+J*j-S*x := by
    dsimp only [g,j,S]
    linear_combination (U*x+H)*h1+x^2*ht+x*hb+he
  have q1 : x*f+y*g=0 := by dsimp only [f,g]; linear_combination hf
  have q2 : x*i+y*j=0 := by dsimp only [i,j]; linear_combination hg
  have pivot : B*G*J=A*B*U*F := by linear_combination B*G*hJ-B*U*hp
  have eq := detSkew43 x y _ _ _ _ (B*G) (B*(U*x+H)) J f g i j R S d1 d2 d3 d4 q1 q2
  rw [pivot] at eq
  dsimp only [i,g,j,f] at eq
  linear_combination eq

open scoped TensorProduct
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private def permWords {T : Type} [CommRing T] (a b c : T) : Fin 6 → T :=
  ![b*c*(a-c),b*c*(b-a),a*c*(c-b),a*c*(b-a),a*b*(c-b),a*b*(a-c)]

set_option maxHeartbeats 1600000 in
private theorem projRows43 {T : Type} [CommRing T]
    (A B C D E F G P Q S U V W H x y z v a b c : T)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D))
    (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D))
    (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (h1 : A*x+B*y+C*z+D=0)
    (h2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (h3 : (U*z+V)*x*v+W*z+H*z*v=0)
    (ev : y=x*v)
    (un : IsUnit ((1-v)*(z-y)*(1-y)))
    (ha : (1-v)*a=1) (hb : (z-y)*b=z) (hc : (1-y)*c=1) :
    (E-A-B)*a+(G-B-C)*b+(Q-B-D)*c+B=0 ∧
    (U-A-B-C)*(a*b)+(V-A-B-D)*(a*c)+(H-B-C-D)*(b*c)+E*a+G*b+Q*c=0 ∧
    (-(A+B+C+D))*(a*b*c)+U*(a*b)+V*(a*c)+H*(b*c)=0 := by
  let R := (1-v)*(z-y)*(1-y)
  have fa : R*a=(z-y)*(1-y) := by unfold R; linear_combination (z-y)*(1-y)*ha
  have fb : R*b=(1-v)*z*(1-y) := by unfold R; linear_combination (1-v)*(1-y)*hb
  have fc : R*c=(1-v)*(z-y) := by unfold R; linear_combination (1-v)*(z-y)*hc
  have fab : R*(a*b)=z*(1-y) := by linear_combination b*fa+(1-y)*hb
  have fac : R*(a*c)=z-y := by linear_combination c*fa+(z-y)*hc
  have fbc : R*(b*c)=(1-v)*z := by linear_combination c*fb+(1-v)*z*hc
  have fabc : R*(a*b*c)=z := by linear_combination c*fab+z*hc
  have ur : IsUnit R := un
  have lin (t r : T) : R*(t*r)=t*(R*r) := by ring
  refine ⟨ur.mul_right_inj.mp ?_,ur.mul_right_inj.mp ?_,ur.mul_right_inj.mp ?_⟩
  · rw [mul_zero,mul_add,mul_add,mul_add,lin,fa,lin _ b,fb,lin _ c,fc]
    subst U V W H y
    unfold R
    linear_combination -(x*v^2)*h1+v*h2-h3+z*c0
  · rw [mul_zero,mul_add,mul_add,mul_add,mul_add,mul_add,lin _ (a*b),fab,lin _ (a*c),fac,
         lin _ (b*c),fbc,lin _ a,fa,lin _ b,fb,lin _ c,fc]
    subst U V W H y
    linear_combination v*h2-2*h3+3*z*c0
  · rw [mul_zero,mul_add,mul_add,mul_add,lin _ (a*b*c),fabc,lin _ (a*b),fab,lin _ (a*c),fac,lin _ (b*c),fbc]
    subst U V W H y
    linear_combination -h3+2*z*c0

set_option maxHeartbeats 1400000 in
private theorem projWords43 {T : Type} [CommRing T] (x y z v a b c : T)
    (ev : y=x*v) (ha : (1-v)*a=1) (hb : (z-y)*b=z) (hc : (1-y)*c=1) :
    let D := (1-v)*(z-y)*(1-y)
    let H := v*z*(x-z)*(x-1)*(z-1)
    let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
      z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
    let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
      v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
    let nb : Fin 6 → T := ![1,1,x,1,x,1]
    let nc : Fin 6 → T := ![1,1,x,x,x,x]
    ∀ i : Fin 6, db i * (D * permWords a b c i) = -(H * nb i) ∧
      dc i * permWords x z 1 i = H * nc i := by
  intro D H db dc nb nc i
  have fab : D*(a*b)=z*(1-y) := by
    unfold D
    linear_combination (z-y)*(1-y)*b*ha+(1-y)*hb
  have fac : D*(a*c)=z-y := by
    unfold D
    linear_combination (z-y)*(1-y)*c*ha+(z-y)*hc
  have fbc : D*(b*c)=(1-v)*z := by
    unfold D
    linear_combination (1-v)*(1-y)*c*hb+(1-v)*z*hc
  constructor
  · fin_cases i <;> simp [db,nb,permWords] <;>
      first | rw [← mul_assoc D,fbc] | rw [← mul_assoc D,fac] | rw [← mul_assoc D,fab]
    all_goals unfold H; subst y
    · linear_combination (x-z)*(z-1)*z*((1-x*v)*ha-(1-v)*hc)
    · linear_combination (x-1)*(1-z)*z*((1-v)*hb-(z-x*v)*ha)
    · linear_combination z*(z-x)*(x-1)*((z-x*v)*hc-(1-x*v)*hb)
    · linear_combination z*(z-1)*(1-x)*((1-v)*hb-(z-x*v)*ha)
    · linear_combination (1-x)*(x-z)*z*((z-x*v)*hc-(1-x*v)*hb)
    · linear_combination (1-z)*(z-x)*z*((1-x*v)*ha-(1-v)*hc)
  · fin_cases i <;> simp [dc,nc,permWords,H] <;> ring
set_option maxHeartbeats 1400000 in
private theorem spanAdjoin43 (ws : Conway.Targets.sixPointWordSpan)
    {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (a b c x y v : T) (A B C D E F G P Q S U V W H : K)
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
      (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y)
    (ev : y=x*v) (hv : IsUnit v) (ha : (1-v)*a=1) (hc : (1-y)*c=1)
    (u1 : IsUnit A) (u2 : IsUnit B) (u3 : IsUnit C) (u4 : IsUnit D) (u5 : IsUnit E)
    (u6 : IsUnit F) (u7 : IsUnit G) (u8 : IsUnit P) (u9 : IsUnit Q) (u10 : IsUnit S)
    (u11 : IsUnit U) (u12 : IsUnit (D*U-(A+B+C)*(V+W+H))) :
    let m := algebraMap K T
    m A*a+m B*b+m C*c+m D=0 →
    m E*(a*b)+m F*(a*c)+m G*(b*c)+m P*a+m Q*b+m S*c=0 →
    m U*(a*b*c)+m V*(a*b)+m W*(a*c)+m H*(b*c)=0 →
    ∀ f : T →ₗ[K] K, (∀ i, f (permWords a b c i)=0) → ∀ l, f l=0 := by
  intro m h1 h2 h3 f hf l
  let _ : FiniteDimensional K T := Module.Finite.of_surjective nf.toLinearMap nf.surjective
  let I := Algebra.adjoin K ({a,b,c} : Set T)
  have ma : a ∈ I := Algebra.subset_adjoin (by simp)
  have mc : c ∈ I := Algebra.subset_adjoin (by simp)
  have divide (q w : T) (hq : q ∈ I) (uq : IsUnit q) (hm : q*w ∈ I) : w ∈ I := by
    let m := LinearMap.mulLeft K (⟨q,hq⟩ : I)
    have inj : Function.Injective m := by
      intro t s he
      apply Subtype.ext
      apply uq.mul_right_inj.mp
      exact congrArg (fun z : I => (z : T)) he
    have surj : Function.Surjective m := LinearMap.injective_iff_surjective.mp inj
    obtain ⟨d,hd⟩ := surj ⟨q*w,hm⟩
    have hd' : (d:T) = w :=
      uq.mul_right_inj.mp (congrArg (fun z : I => (z : T)) hd)
    rw [← hd']
    exact d.property
  have ac := (IsUnit.mul_iff.mp (show IsUnit ((1-v)*a) by rw [ha]; exact isUnit_one)).2
  have cc := (IsUnit.mul_iff.mp (show IsUnit ((1-y)*c) by rw [hc]; exact isUnit_one)).2
  have my : y ∈ I := by
    apply divide c y mc cc
    rw [show c*y=c-1 by linear_combination -hc]
    exact I.sub_mem mc I.one_mem
  have mx : x ∈ I := by
    have ua : IsUnit (a-1) := by
      rw [show a-1=v*a by linear_combination ha]
      exact hv.mul ac
    apply divide (a-1) x (I.sub_mem ma I.one_mem) ua
    rw [show (a-1)*x=a*y by linear_combination x*ha-a*ev]
    exact I.mul_mem ma my
  have ml : l ∈ I := by
    obtain ⟨u,rfl⟩ := nf.surjective l
    rw [form]
    exact I.add_mem (I.add_mem (I.add_mem (I.smul_mem I.one_mem _) (I.smul_mem mx _))
      (I.smul_mem (I.pow_mem mx 2) _)) (I.mul_mem
        (I.add_mem (I.add_mem (I.smul_mem I.one_mem _) (I.smul_mem mx _))
          (I.smul_mem (I.pow_mem mx 2) _)) my)
  have hh := ws K T a b c A B C D E F G P Q S U V W H
    u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    (by simpa only [Algebra.smul_def,mul_one] using h1)
    (by simpa only [Algebra.smul_def] using h2)
    (by simpa only [Algebra.smul_def] using h3) l ml
  let words : Set T := {a*b*c-a*a*b, a*b*c-a*a*c, a*b*c-a*b*b,
    a*b*c-b*b*c, a*b*c-a*c*c, a*b*c-b*c*c}
  have incl : Submodule.span K words ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro q hq
    change f q = 0
    simp only [words,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show a*b*c-a*a*b = -(permWords a b c 5) by simp [permWords]; ring,map_neg,hf,neg_zero]
    · rw [show a*b*c-a*a*c = permWords a b c 3 by simp [permWords]; ring,hf]
    · rw [show a*b*c-a*b*b = permWords a b c 4 by simp [permWords]; ring,hf]
    · rw [show a*b*c-b*b*c = -(permWords a b c 1) by simp [permWords]; ring,map_neg,hf,neg_zero]
    · rw [show a*b*c-a*c*c = -(permWords a b c 2) by simp [permWords]; ring,map_neg,hf,neg_zero]
    · rw [show a*b*c-b*c*c = permWords a b c 0 by simp [permWords]; ring,hf]
  exact LinearMap.mem_ker.mp (incl hh)
set_option maxHeartbeats 1400000 in
private theorem readScaled43 {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (nf : (Fin 6 → K) ≃ₗ[K] T) (J X Y : T) (d : K)
    (P Q : Fin 6 → T) (ux : IsUnit X) (uy : IsUnit Y)
    (rel : ∀ i, X * P i = Y * Q i)
    (total : ∀ f : T →ₗ[K] K, (∀ i, f (Q i)=0) → ∀ l, f l=0) :
    let ρ := fun g : T => nf.symm (J*g) 5 / d
    (∀ g : T, (∀ h, ρ (g*h)=0) → g=0) →
    Function.Bijective (fun g : T => fun i : Fin 6 => ρ (P i*g)) := by
  intro ρ perf
  let _ : FiniteDimensional K T := Module.Finite.of_surjective nf.toLinearMap nf.surjective
  let r : T →ₗ[K] K := d⁻¹ • ((LinearMap.proj (5 : Fin 6)).comp
    (nf.symm.toLinearMap.comp (LinearMap.mulLeft K J)))
  have er (h : T) : r h = ρ h := by
    change d⁻¹ * nf.symm (J*h) 5 = nf.symm (J*h) 5 / d
    rw [div_eq_mul_inv,mul_comm]
  let obs := LinearMap.pi fun i => r.comp (LinearMap.mulLeft K (P i))
  have obsEq : (fun g : T => fun i : Fin 6 => ρ (P i*g)) = obs := by
    funext g i
    exact (er _).symm
  let s := Ring.inverse X*Y
  have us : IsUnit s := by
    have u : IsUnit (Ring.inverse X) := (IsUnit.mul_iff.mp (show IsUnit (X*Ring.inverse X) by
      rw [Ring.mul_inverse_cancel X ux]; exact isUnit_one)).2
    exact u.mul uy
  have ps (i : Fin 6) : s*Q i=P i := by
    unfold s
    rw [mul_assoc,←rel,←mul_assoc,Ring.inverse_mul_cancel X ux,one_mul]
  have inj : Function.Injective obs := by
    apply (injective_iff_map_eq_zero obs).mpr
    intro g hg
    let f := r.comp (LinearMap.mulLeft K (s*g))
    have hf (i : Fin 6) : f (Q i)=0 := by
      change r (s*g*Q i)=0
      rw [mul_right_comm,ps]
      exact congrFun hg i
    have z : s*g=0 := by
      apply perf
      intro l
      rw [← er]
      exact total f hf l
    exact us.mul_right_inj.mp (z.trans (mul_zero _).symm)
  rw [obsEq]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank nf.finrank_eq.symm).mp inj⟩

set_option maxHeartbeats 1800000 in
private theorem partnerSpan43 {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q S U V W H : K) (x y z : T)
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
      (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y)
    (nB : B ≠ 0) (nD : D ≠ 0) (nE : E ≠ 0) (nQ : Q ≠ 0)
    (nW : B*W-(A+C+D)*(U+V+H) ≠ 0)
    (h1 : A • x+B • y+C • z+D • (1:T)=0)
    (h2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0)
    (h3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0)
    (f : T →ₗ[K] K)
    (f1 : f (x*z-z) = 0) (f2 : f (x*z-z^2)=0) (f3 : f (x*z-x)=0)
    (f4 : f (x*z-x^2)=0) (f5 : f (x*z-x*z^2)=0) (f6 : f (x*z-x^2*z)=0) :
    ∀ l : T, f l=0 := by
  simp only [map_sub,sub_eq_zero] at f1 f2 f3 f4 f5 f6
  have red (m : T) : A*f (x*m)+B*f (y*m)+C*f (z*m)+D*f m=0 := by
    have eq : A • (x*m)+B • (y*m)+C • (z*m)+D • m=0 := by
      have hh := congrArg (fun l => l*m) h1
      simpa only [add_mul,smul_mul_assoc,one_mul,zero_mul] using hh
    simpa using congrArg f eq
  have r1 := red x
  have r2 := red z
  have r3 := red (x*z)
  rw [mul_comm y x,mul_comm z x,←sq,←f4,←f3] at r1
  rw [←sq,←f2,←f1] at r2
  rw [show x*(x*z)=x^2*z by ring,show y*(x*z)=x*y*z by ring,show z*(x*z)=x*z^2 by ring,←f6,←f5] at r3
  have m3 : U*f (x*y*z)+V*f (x*y)+W*f (x*z)+H*f (y*z)=0 := by simpa using congrArg f h3
  have az : f (x*z) = 0 := by
    apply (mul_eq_zero.mp (show (B*W-(A+C+D)*(U+V+H))*f (x*z)=0 by
      linear_combination B*m3-U*r3-V*r1-H*r2)).resolve_left nW
  simp only [az,mul_zero,zero_add,add_zero] at r1 r2 r3
  have xy := (mul_eq_zero.mp r1).resolve_left nB
  have yz := (mul_eq_zero.mp r2).resolve_left nB
  have xyz := (mul_eq_zero.mp r3).resolve_left nB
  have fy : f y=0 := by
    apply (mul_eq_zero.mp (show Q*f y=0 by
      simpa only [map_add,map_smul,smul_eq_mul,map_zero,←f3,←f1,az,xy,yz,mul_zero,add_zero,zero_add] using congrArg f h2)).resolve_left nQ
  have f0 : f 1=0 := by
    apply (mul_eq_zero.mp (show D*f 1=0 by
      simpa only [map_add,map_smul,smul_eq_mul,map_zero,←f3,←f1,az,fy,mul_zero,add_zero,zero_add] using congrArg f h1)).resolve_left nD
  have xx : f (x^2*y)=0 := by
    have c := congrArg (fun l => l*x) h2
    simp only [add_mul,smul_mul_assoc,zero_mul] at c
    rw [show x*y*x=x^2*y by ring,show x*z*x=x^2*z by ring,show y*z*x=x*y*z by ring,
      mul_comm y x,mul_comm z x,←sq] at c
    apply (mul_eq_zero.mp (show E*f (x^2*y)=0 by
      simpa only [map_add,map_smul,smul_eq_mul,map_zero,←f4,←f6,az,xy,xyz,mul_zero,zero_add,add_zero] using congrArg f c)).resolve_left nE
  intro l
  obtain ⟨t,rfl⟩ := nf.surjective l
  rw [form]
  simp only [add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul,←f3,←f4,az,fy,f0,xy,xx,mul_zero,zero_add]

set_option maxHeartbeats 2600000 in
private theorem bothBlind43 (ws : Conway.Targets.sixPointWordSpan)
    {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q S U V W H : K) (x y z v R J : T)
    (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
      (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (h1 : A • x+B • y+C • z+D • (1:T)=0)
    (h2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0)
    (h3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0)
    (ev : y=x*v) (ur : IsUnit R)
    (unit : IsUnit (v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)))
    (hr : (algebraMap K T U*z+algebraMap K T V)*x*v+algebraMap K T W*z+algebraMap K T H*z*v=0) :
    let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
      z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
    let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
      v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
    let nb : Fin 6 → T := ![1,1,x,1,x,1]
    let nc : Fin 6 → T := ![1,1,x,x,x,x]
    let PB := fun i : Fin 6 => (nb i*R)*Ring.inverse (db i)
    let PC := fun i : Fin 6 => (nc i*R)*Ring.inverse (dc i)
    let ρ := fun g : T => nf.symm (J*g) 5/(A*E*U)
    (∀ i, IsUnit (db i) ∧ IsUnit (dc i) ∧ db i * PB i = nb i*R ∧ dc i * PC i = nc i*R) →
    (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) →
    Function.Bijective (fun g : T => fun i : Fin 6 => ρ (PB i*g)) ∧
    Function.Bijective (fun g : T => fun i : Fin 6 => ρ (PC i*g)) := by
  intro db dc nb nc PB PC ρ den perf
  simp only [IsUnit.mul_iff] at unit
  obtain ⟨⟨⟨⟨⟨⟨⟨hv,hz⟩,ho⟩,hxz⟩,hyz⟩,hx⟩,hy⟩,hz1⟩ := unit
  have sw (a b : T) (h : IsUnit (a-b)) : IsUnit (b-a) := by rw [← neg_sub]; exact h.neg
  have u1 := sw _ _ hyz
  have u2 := sw _ _ hy
  let a := Ring.inverse (1-v)
  let b := Ring.inverse (z-y)*z
  let c := Ring.inverse (1-y)
  have ha : (1-v)*a=1 := Ring.mul_inverse_cancel _ ho
  have hb : (z-y)*b=z := by unfold b; rw [←mul_assoc,Ring.mul_inverse_cancel _ u1,one_mul]
  have hc : (1-y)*c=1 := Ring.mul_inverse_cancel _ u2
  let DD := (1-v)*(z-y)*(1-y)
  let HH := v*z*(x-z)*(x-1)*(z-1)
  have ud : IsUnit DD := (ho.mul u1).mul u2
  have uh : IsUnit HH := (((hv.mul hz).mul hxz).mul hx).mul hz1
  have rel : ∀ i : Fin 6, db i*(DD*permWords a b c i) = -(HH*nb i) ∧
      dc i*permWords x z 1 i = HH*nc i := projWords43 x y z v a b c ev ha hb hc
  have sum : U+V+W+H = A+B+C+D := by linear_combination c1+c2+c3+c4+2*c0
  have nW : B*W-(A+C+D)*(U+V+H) ≠ 0 := by
    intro h
    apply mul_ne_zero n15 n24
    linear_combination h+(A+C+D)*sum
  constructor
  · refine readScaled43 nf J HH (-(DD*R)) (A*E*U) PB (permWords a b c) uh (ud.mul ur).neg ?_ ?_ perf
    · intro i
      apply (den i).1.mul_right_inj.mp
      linear_combination HH*(den i).2.2.1+R*(rel i).1
    · let m := algebraMap K T
      have eq12 : B*(-(A+B+C+D))-((E-A-B)+(G-B-C)+(Q-B-D))*(U+V+H) ≠ 0 := by
        intro h
        apply mul_ne_zero n13 n24
        have e1 : (E-A-B)+(G-B-C)+(Q-B-D) = -W-B := by linear_combination c3+c0
        have e2 : U+V+H=A+B+C+D-W := by linear_combination sum
        rw [e1,e2] at h
        linear_combination -h
      have rows := projRows43 (m A) (m B) (m C) (m D) (m E) (m F) (m G)
        (m P) (m Q) (m S) (m U) (m V) (m W) (m H) x y z v a b c
        (by simpa only [map_add,map_mul,map_ofNat] using congrArg m c0)
        (by simpa only [map_add,map_sub] using congrArg m c1)
        (by simpa only [map_add,map_sub] using congrArg m c2)
        (by simpa only [map_add,map_sub] using congrArg m c3)
        (by simpa only [map_add,map_sub] using congrArg m c4)
        (by simpa only [Algebra.smul_def,mul_one] using h1)
        (by simpa only [Algebra.smul_def] using h2)
        hr ev ud ha hb hc
      refine spanAdjoin43 ws a b c x y v (E-A-B) (G-B-C) (Q-B-D) B
        (U-A-B-C) (V-A-B-D) (H-B-C-D) E G Q (-(A+B+C+D)) U V H nf form ev hv ha hc
        (isUnit_iff_ne_zero.mpr n16) (isUnit_iff_ne_zero.mpr n18) (isUnit_iff_ne_zero.mpr n20)
        (isUnit_iff_ne_zero.mpr n2) (isUnit_iff_ne_zero.mpr n22) (isUnit_iff_ne_zero.mpr n23)
        (isUnit_iff_ne_zero.mpr n25) (isUnit_iff_ne_zero.mpr n5) (isUnit_iff_ne_zero.mpr n7)
        (isUnit_iff_ne_zero.mpr n9) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr n15))
        (isUnit_iff_ne_zero.mpr eq12) ?_ ?_ ?_
      · simpa only [map_sub] using rows.1
      · simpa only [map_sub] using rows.2.1
      · simpa only [map_add,map_neg] using rows.2.2
  · refine readScaled43 nf J HH R (A*E*U) PC (permWords x z 1) uh ur ?_ ?_ perf
    · intro i
      apply (den i).2.1.mul_right_inj.mp
      linear_combination HH*(den i).2.2.2-R*(rel i).2
    · intro f hf
      apply partnerSpan43 A B C D E F G P Q S U V W H x y z nf form n2 n4 n5 n9 nW h1 h2 h3 f
      · rw [show x*z-z=permWords x z 1 0 by simp [permWords]; ring,hf]
      · rw [show x*z-z^2= -(permWords x z 1 1) by simp [permWords]; ring,map_neg,hf,neg_zero]
      · rw [show x*z-x= -(permWords x z 1 2) by simp [permWords]; ring,map_neg,hf,neg_zero]
      · rw [show x*z-x^2=permWords x z 1 3 by simp [permWords]; ring,hf]
      · rw [show x*z-x*z^2=permWords x z 1 4 by simp [permWords]; ring,hf]
      · rw [show x*z-x^2*z= -(permWords x z 1 5) by simp [permWords]; ring,map_neg,hf,neg_zero]

private theorem perfectTwist43 {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (top : T →ₗ[K] K) (nf : (Fin 6 → K) ≃ₗ[K] T) (J : T) (s : K)
    (eq : ∀ w, top w = nf.symm w 5)
    (perf : ∀ w : T, (∀ j, top (w*j) = 0) → w=0)
    (uj : IsUnit J) (nd : s ≠ 0) :
    ∀ w : T, (∀ j : T, nf.symm (J*(w*j)) 5 / s = 0) → w=0 := by
  intro w hw
  apply uj.mul_right_inj.mp
  rw [mul_zero]
  apply perf
  intro j
  rw [mul_assoc,eq]
  exact (div_eq_zero_iff.mp (hw j)).resolve_right nd

private theorem markedStart {T : Type} [CommRing T] (v z x y : T)
    (uz : IsUnit (v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1))) : IsUnit (v*z) := by
  simp only [IsUnit.mul_iff] at uz
  exact uz.1.1.1.1.1.1.1.mul uz.1.1.1.1.1.1.2

set_option maxHeartbeats 4200000 in
theorem Conway.Proofs.sixPointBlindReconstruction :
    Conway.Targets.sixPointWordSpan → Conway.Targets.sixPointTripleAdjoint → Conway.Targets.sixPointCriticalFrame →
    Conway.Targets.sixPointResidueProduct → Conway.Targets.sixPointResidueDuality →
    Conway.Targets.sixPointBlindReconstruction := by
  intro ws adj frame prod dual K _ _ σ sym diag rows pair triple A B C D E F G P Q S U V W H
  obtain ⟨c0,c1,c2,c3,c4,n1,n2,n3,n4,n5,n6,n7,n8,n9,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25⟩ := fromChannels K σ sym diag rows pair triple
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
  have hu : u * (1 - t * (p*t + q)) = 1 := 
    pivotSix A B C E F G U n1 n2 n3 n5 n6 n7 n11
  have sol := splitField A B C D E F G P Q S U V W H p q r s d J t a b c e k
    hp hq hr hs hd hJ ht ha hb hc he hk n3 nbg nj
  intro f0 f1 g0 g1 f g I T x y z ι L v Z R N Jreg db dc nb nc PB PC rank pre M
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
    c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 h1 h2 h3
  have orig1 := h1
  have orig2 := h2
  have orig3 := h3
  rw [sm1] at h1
  simp only [sm] at h1 h2 h3
  obtain ⟨ul,ev,uz,ur,r3,xn,zn⟩ :=
    markedRows (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) x y z
      ((isUnit_iff_ne_zero.mpr n13).map ι) h1 h2 h3 units
  have rep : ∀ (Y : Type) [CommRing Y] [Algebra K Y] (u w l : Y),
    (A • u+B • w+C • l+D • (1:Y)=0 ∧
     E • (u*w)+F • (u*l)+G • (w*l)+P • u+Q • w+S • l=0 ∧
     U • (u*w*l)+V • (u*w)+W • (u*l)+H • (w*l)=0) ↔
    ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ y = w ∧ ψ z = l := by
    intro Y _ _ u w l
    exact (sol Y u w l).trans (sixPointRep K A B C D p q r s d t a b c e k Y u w l)
  have uj : IsUnit Jreg := regularTwist Z R uz ur
  have repr2 := markedRep A B C D E F G P Q S U V W H x y z v rep ev ul h1 h2 r3
  obtain ⟨top,hn,perf,_⟩ := prod K p q r s d t a b c e k u hu
  have basis := frame K p q r s d t a b c e k u hu
  obtain ⟨nf,form,nfe⟩ := axiomSixNormal K f g basis
  refine ⟨rep,repr2,ul,ev,uz,ur,uj,xn,blindDenom x y z v R uz,nf,form,?_⟩
  intro ρ ObsB ObsC GB GC χ pole
  have eqtop := agreeTop K f g basis top (fun w => nf.symm w 5) hn nfe
  have nd := mul_ne_zero (mul_ne_zero n1 n5) n11
  have perfect : ∀ w : T, (∀ j : T, ρ (w*j)=0) → w=0 := by
    exact perfectTwist43 top nf Jreg (A*E*U) eqtop perf uj nd
  have both := bothBlind43 ws A B C D E F G P Q S U V W H x y z v R Jreg nf form
    c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25
    orig1 orig2 orig3 ev ur uz r3 (blindDenom x y z v R uz) perfect
  refine ⟨perfect,both.1,both.2,?_,?_⟩
  · intro n10 B0
    refine ⟨?_,?_⟩
    · have dz : d=0 := by simp [d,n10]
      have kz : k=0 := by simp [k,dz]
      have eqy : y^2 = ι p*x^2+ι r*x+(ι q*x+ι s)*y := by
        rw [dz,zero_smul,add_zero,sm1] at hy
        simpa only [ι, sm] using hy
      have eqx : x^3 = ι a*x^2+ι c*x+(ι t*x^2+ι b*x+ι e)*y := by
        rw [kz,zero_smul,add_zero,sm1] at hx
        simpa only [ι, sm] using hx
      have eq := specializedDet (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q)
        (ι U) (ι V) (ι W) (ι H) (ι p) (ι q) (ι r) (ι s) (ι J) (ι t) (ι a) (ι b) (ι c) (ι e)
        x y z h1 eqy eqx
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hp)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hq)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hr)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hs)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hJ)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι ht)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι ha)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hb)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι hc)
        (by simpa only [n10,dz,map_mul,map_zero,map_sub,map_neg,map_add,mul_zero,sub_zero,zero_add] using congrArg ι he)
      have dn : -(z*L)*N =
          (ι E*y+ι F*z+ι P)*L-(ι G*z+ι Q)*(ι W*z) := by
        unfold L
        linear_combination -((ι U*z+ι V)*x+ι H*z)*zn + (ι G*z+ι Q)*r3
      rw [dn]
      exact eq
    have result := (adj K A B C D E F G P Q S U V W H c0 c1 c2 c3 c4
      n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25).2.2
    let M1 := ι E*y+ι F*z+ι P+v*(ι G*z+ι Q)
    let N1 := -((ι F-ι A-ι C)*Ring.inverse (x-z) + (ι P-ι A-ι D)*Ring.inverse (x-1) +
      v*((ι G-ι B-ι C)*Ring.inverse (y-z)+(ι Q-ι B-ι D)*Ring.inverse (y-1)))
    obtain ⟨_,_,_,_,_,_,_,_,zn1,φ,tr,px,py,pz,pv,ker,htr,_,sig,nn,ann,read,sq⟩ := result
    have nz : N1=N := normalUnique v z N1 M1 (markedStart v z x y uz) zn1
    have et := agreeTop K f g basis tr (fun w => nf.symm w 5) htr nfe
    refine ⟨φ,px,py,pz,pv,ker,sig,?_,?_,?_,?_⟩
    · rw [← nz]
      exact nn
    · rw [← nz]
      exact ann
    · intro h j
      rw [← nz]
      change nf.symm (Jreg*(N1*(h*j))) 5/(A*E*U)=_
      rw [← et]
      exact read h j
    · rw [← nz]
      exact sq
  · intro tensor
    have pair := applyMixedDual dual K T A B C E F U p q r s d t a b c e k n1 n2 n3 n5 n6 n11 hu
      (AlgEquiv.refl : T ≃ₐ[K] T) nf Jreg PB PC M form perfect tensor
    exact ⟨pair.1,pair.2,poleReading nf Jreg N (A*E*U) PC M⟩
