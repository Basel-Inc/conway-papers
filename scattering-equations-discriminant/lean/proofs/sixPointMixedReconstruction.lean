import ConwayLane.DoubleCopy.Lemmas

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

set_option maxHeartbeats 1300000 in
private theorem fromChannels : 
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
  E+F+G+P+Q+S=2*(A+B+C+D) ∧ U=E+F+G-(A+B+C) ∧ V=E+P+Q-(A+B+D) ∧
  W=F+P+S-(A+C+D) ∧ H=G+Q+S-(B+C+D) ∧ A ≠ 0 ∧
  B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
  E ≠ 0 ∧ F ≠ 0 ∧ G ≠ 0 ∧
  P ≠ 0 ∧ Q ≠ 0 ∧ S ≠ 0 ∧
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
    triple 1 2 5 (by decide) (by decide),
    triple 1 3 5 (by decide) (by decide),
    triple 2 3 5 (by decide) (by decide),
    triple 1 4 5 (by decide) (by decide),
    triple 2 4 5 (by decide) (by decide),
    triple 3 4 5 (by decide) (by decide),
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
    apply triple 1 2 3 (by decide) (by decide)
    linear_combination e - (r0+r4-r1-r2-r3-r5)/2
  · intro e
    apply triple 1 2 4 (by decide) (by decide)
    linear_combination e - (r0+r3-r1-r2-r4-r5)/2
  · intro e
    apply triple 1 3 4 (by decide) (by decide)
    linear_combination e - (r0+r2-r1-r3-r4-r5)/2
  · intro e
    apply triple 2 3 4 (by decide) (by decide)
    linear_combination e - (r0+r1-r2-r3-r4-r5)/2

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

set_option linter.unusedVariables false in
set_option maxHeartbeats 2500000 in
private theorem closeSix (prev : Conway.Targets.sixPointResidueProduct)
    (K : Type) [Field K] (A B C D E F G P Q S U V W H p q r s d t a b c e k u : K)
    (c0 : E+F+G+P+Q+S=2*(A+B+C+D)) (c1 : U=E+F+G-(A+B+C)) (c2 : V=E+P+Q-(A+B+D)) (c3 : W=F+P+S-(A+C+D)) (c4 : H=G+Q+S-(B+C+D))
    (n1 : A ≠ 0) (n2 : B ≠ 0) (n3 : C ≠ 0) (n4 : D ≠ 0) (n5 : E ≠ 0) (n6 : F ≠ 0) (n7 : G ≠ 0) (n8 : P ≠ 0) (n9 : Q ≠ 0) (n10 : S ≠ 0) (n11 : U ≠ 0) (n12 : V ≠ 0) (n13 : W ≠ 0) (n14 : H ≠ 0) (n15 : A+B+C+D ≠ 0) (n16 : E-A-B ≠ 0) (n17 : F-A-C ≠ 0) (n18 : G-B-C ≠ 0) (n19 : P-A-D ≠ 0) (n20 : Q-B-D ≠ 0) (n21 : S-C-D ≠ 0) (n22 : U-A-B-C ≠ 0) (n23 : V-A-B-D ≠ 0) (n24 : W-A-C-D ≠ 0) (n25 : H-B-C-D ≠ 0)
    (distinct : ∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
       A • x+B • y+C • z+D • (1:R)=0 →
       E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 →
       U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0 →
       IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))))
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
    distinct T x y z h1 h2 h3
  have hpiv : D*U-(A+B+C)*(V+W+H) ≠ 0 := by
    intro hzero
    apply mul_ne_zero n15 n22
    linear_combination hzero + (A+B+C)*(c1+c2+c3+c4+2*c0)
  obtain ⟨top,hn,hp,hrec⟩ := prev K p q r s d t a b c e k u hu
  refine ⟨hvl,top,hn,hp,?_⟩
  exact hrec z A B C D E F G P Q S U V W H
    (isUnit_iff_ne_zero.mpr n1) (isUnit_iff_ne_zero.mpr n2) (isUnit_iff_ne_zero.mpr n3) (isUnit_iff_ne_zero.mpr n4) (isUnit_iff_ne_zero.mpr n5) (isUnit_iff_ne_zero.mpr n6) (isUnit_iff_ne_zero.mpr n7) (isUnit_iff_ne_zero.mpr n8) (isUnit_iff_ne_zero.mpr n9) (isUnit_iff_ne_zero.mpr n10) (isUnit_iff_ne_zero.mpr n11)
    (isUnit_iff_ne_zero.mpr hpiv) h1 h2 h3 hvl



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



private theorem inversePaths (T : Type) [CommRing T] (x y z : T)
    (hv : IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1)))) :
    let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
    let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
    ∀ j : Fin 6, (path j * endpt j) * Ring.inverse (path j * endpt j) = 1 ∧
      path j * Ring.inverse (path j) = 1 := by
  intro path endpt j
  simp only [IsUnit.mul_iff] at hv
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,⟨⟨h7,h8⟩,h9⟩⟩ := hv
  have h10 : IsUnit (y-x) := by simpa using h4.neg
  have h11 : IsUnit (z-x) := by simpa using h5.neg
  have h12 : IsUnit (z-y) := by simpa using h6.neg
  have both : IsUnit (path j * endpt j) := by
    fin_cases j <;> simp [path,endpt,IsUnit.mul_iff,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  exact ⟨Ring.mul_inverse_cancel _ both,Ring.mul_inverse_cancel _ (IsUnit.mul_iff.mp both).1⟩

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
  <;> ring

private theorem recoverSixPath {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (nf recov : (Fin 6 → K) ≃ₗ[K] T) (top : T →ₗ[K] K)
    (Z : T) (D : K) (path PC : Fin 6 → T)
    (inv : ∀ i : Fin 6, path i * PC i = 1)
    (eqtop : ∀ v : T, top v = nf.symm v 5)
    (pathid : ∀ h : T, ∀ i : Fin 6, recov.symm (path i * h) i = top (Z * h) / D) :
    Function.Bijective (fun w : T => fun j : Fin 6 => nf.symm (Z*(PC j*w)) 5 / D) := by
  suffices (fun w : T => fun j : Fin 6 => nf.symm (Z*(PC j*w)) 5 / D) = recov.symm from
    this.symm ▸ recov.symm.bijective
  funext w j
  have he := pathid (PC j * w) j
  rw [← mul_assoc,inv j,one_mul,eqtop] at he
  exact he.symm

set_option maxHeartbeats 3900000 in
set_option maxRecDepth 3000 in
theorem Conway.Proofs.sixPointMixedReconstruction :
    Conway.Targets.sixPointChannelReconstruction → Conway.Targets.sixPointCriticalFrame →
    Conway.Targets.sixPointResidueProduct → Conway.Targets.sixPointResidueDuality →
    Conway.Targets.sixPointMixedReconstruction := by
  intro channel frame prod dual K _ _ σ sym diag rows pair triple A B C D E F G P Q S U V W H
  obtain ⟨c0,c1,c2,c3,c4,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25⟩ := fromChannels K σ sym diag rows pair triple
  have hg := (channel K A B C D E F G P Q S U V W H c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25).1
  refine ⟨hg, ?_⟩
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
  refine ⟨sol, ?_⟩
  intro f0 f1 g0 g1 f g I T x y z Z path endpt PB PC rank pre M
  have hh := closeSix prod K A B C D E F G P Q S U V W H p q r s d t a b c e k u
    c0 c1 c2 c3 c4 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25
    (fun R _ _ w v j a1 a2 a3 => ((hg R w v j).mp ⟨a1,a2,a3⟩).1) hu sol
  obtain ⟨hz,top,hn,_,recov,_,pathid,perf,_⟩ := hh
  have inv := inversePaths T x y z hz
  have basis := frame K p q r s d t a b c e k u hu
  obtain ⟨nf,form,ev⟩ := axiomSixNormal K f g basis
  refine ⟨hz,inv,nf,form,?_⟩
  intro ρ L R GB GC
  have eqtop := agreeTop K f g basis top (fun w => nf.symm w 5) hn ev
  have perfect : ∀ w : T, (∀ j : T, ρ (w*j)=0) → w=0 := by
    intro w hw
    apply perf w
    intro j
    change top (Z*(w*j)) / (A*E*U) = 0
    rw [eqtop]
    exact hw j
  have rb : Function.Bijective R :=
    recoverSixPath nf recov top Z (A*E*U) path PC (fun j => (inv j).2) eqtop pathid
  refine ⟨perfect, rb, ?_⟩
  exact applyMixedDual dual K T A B C E F U p q r s d t a b c e k n1 n2 n3 n5 n6 n11 hu
    (AlgEquiv.refl : T ≃ₐ[K] T) nf Z PB PC M form perfect
