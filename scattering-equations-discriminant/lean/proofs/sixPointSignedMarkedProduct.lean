import ConwayLane.DoubleCopy.Lemmas

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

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
  (B*G)*p = -A*F ∧
  (B*G)*q = (C*E-B*F-A*G) ∧
  (B*G)*r = (C*P-D*F-A*S) ∧
  (B*G)*s = (C*Q-D*G-B*S) ∧
  (B*G)*d = -D*S ∧
  (A*F)*t = (C*E-B*F) ∧
  (A*B*U*F)*a = (A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F) ∧
  (A*B*U*F)*b = (B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*Q-D*G-B*S)+H*(C*E-B*F-A*G))) ∧
  (A*B*U*F)*c = (B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S)) ∧
  (A*B*U*F)*e = (B*G*H*D+B*H*(C*Q-D*G-B*S)) ∧
  (A*B*U*F)*k = -B*H*D*S := by
  intro p q r s d J t a b c e k
  dsimp only [p,q,r,s,d,J,t,a,b,c,e,k]

  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals ring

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


private theorem moveInv {K T Y : Type} [Field K] [CommRing T] [CommRing Y] [Algebra K T] [Algebra K Y]
    (l : T →ₐ[K] Y) (a : T) (ha : IsUnit a) :
    l (Ring.inverse a) = Ring.inverse (l a) := by
  apply (ha.map l).mul_right_inj.mp
  rw [←map_mul,Ring.mul_inverse_cancel a ha,map_one,Ring.mul_inverse_cancel (l a) (ha.map l)]

private theorem samePath {T : Type} [CommRing T] (d p n r L b : T)
    (hu : IsUnit d) (hl : IsUnit L) (h : d*p=n*r) (h' : d*b=n*L) :
    p = r*Ring.inverse L*b := by
  apply hu.mul_right_inj.mp
  rw [h,show d*(r*Ring.inverse L*b) = r*(d*b)*Ring.inverse L by ring,h',mul_assoc,
    mul_assoc,Ring.mul_inverse_cancel L hl,mul_one,mul_comm]

set_option maxHeartbeats 1200000 in
private theorem matchPaths44 {K T Y : Type} [Field K] [CommRing T] [CommRing Y]
    [Algebra K T] [Algebra K Y] (l : T →ₐ[K] Y) (x y z v : T) (PB PC : Fin 6 → T) :
  let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
  let R := (1-v)*(y-z)*(z-1)
  let Jreg := Z * Ring.inverse R ^ 2
  let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
    z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
  let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
    v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
  let nb : Fin 6 → T := ![1,1,x,1,x,1]
  let nc : Fin 6 → T := ![1,1,x,x,x,x]
  y=x*v → IsUnit Z → IsUnit R →
  (∀ i : Fin 6, IsUnit (db i) ∧ IsUnit (dc i) ∧
    db i * PB i = nb i*R ∧ dc i * PC i = nc i*R) →
  let a := l x
  let r := l v
  let c := l z
  let lb := (1-r)*c*(a-c)*(a-1)*(c-1)*(a*r-c)*(a*r-1)
  let lc := r*(c*(a-c)*(a-1)*(c-1))
  let L := (1-r)*(a*r-c)*(c-1)
  let bl : Fin 6 → Y := ![c*(r-1)*(a-1)*(r*a-c),-c*(r-1)*(a-c)*(r*a-1),
    -a*(r-1)*(c-1)*(r*a-c),-(a-c)*(r*a-1)*(r*a-c),
    -a*c*(r-1)*(c-1)*(r*a-1),c*(a-1)*(r*a-1)*(r*a-c)]
  let cr : Fin 6 → Y := ![c*(a-1),-c*(a-c),-a*(c-1),-a*(a-c),-a*c*(c-1),a*c*(a-1)]
  IsUnit lb ∧ IsUnit (r*(1-r)*c*(a-c)*(a-1)*(c-1)*(a*r-c)*(a*r-1)) ∧
  l Jreg=(r*lb)*(Ring.inverse L)^2 ∧
  (∀ i, l (PB i) = (L*Ring.inverse lb)*bl i) ∧
  (∀ i, l (PC i) = (L*Ring.inverse lc)*cr i) := by
  intro Z R Jreg db dc nb nc ev uz ur den a r c lb lc L bl cr
  let LB := (1-v)*z*(x-z)*(x-1)*(z-1)*(x*v-z)*(x*v-1)
  let LC := v*(z*(x-z)*(x-1)*(z-1))
  let B : Fin 6 → T := ![z*(v-1)*(x-1)*(v*x-z),-z*(v-1)*(x-z)*(v*x-1),
    -x*(v-1)*(z-1)*(v*x-z),-(x-z)*(v*x-1)*(v*x-z),
    -x*z*(v-1)*(z-1)*(v*x-1),z*(x-1)*(v*x-1)*(v*x-z)]
  let C : Fin 6 → T := ![z*(x-1),-z*(x-z),-x*(z-1),-x*(x-z),-x*z*(z-1),x*z*(x-1)]
  have eZ : Z=v*LB := by dsimp only [Z,LB]; rw [ev]; ac_rfl
  have ub : IsUnit LB := (IsUnit.mul_iff.mp (eZ ▸ uz : IsUnit (v*LB))).2
  have uc : IsUnit LC := by
    simp only [Z,IsUnit.mul_iff] at uz
    obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,h3⟩,_⟩,h4⟩,_⟩,h5⟩ := uz
    exact h1.mul (((h2.mul h3).mul h4).mul h5)
  have emB : l LB = lb := by simp only [LB,lb,a,c,r,map_mul,map_sub,map_one]
  have emC : l LC = lc := by simp only [LC,lc,a,c,r,map_mul,map_sub,map_one]
  have emR : l R = L := by simp only [R,L,ev,a,c,r,map_mul,map_sub,map_one]
  refine ⟨emB ▸ ub.map l,?_,?_,?_,?_⟩
  · have hh : IsUnit (r*lb) := (IsUnit.mul_iff.mp (show IsUnit (v*LB) by rw [←eZ]; exact uz)).1.map l |>.mul (emB ▸ ub.map l)
    rw [show r*(1-r)*c*(a-c)*(a-1)*(c-1)*(a*r-c)*(a*r-1)=r*lb by unfold lb; ac_rfl]
    exact hh
  · dsimp only [Jreg]
    rw [eZ,map_mul,map_mul,emB,map_pow,moveInv l R ur,emR]
  · intro i
    have hB : db i*B i=nb i*LB := by
      fin_cases i <;> simp [db,B,nb,LB,ev] <;> ring
    have hMB : l (B i) = bl i := by
      fin_cases i <;> simp [B,bl,a,r,c]
    rw [samePath _ _ _ _ _ _ (den i).1 ub (den i).2.2.1 hB,map_mul,map_mul,
      emR,moveInv l LB ub,emB,hMB]
  · intro i
    have hC : dc i*C i=nc i*LC := by
      fin_cases i <;> simp [dc,C,nc,LC] <;> ring
    have hMC : l (C i) = cr i := by
      fin_cases i <;> simp [C,cr,a,r,c]
    rw [samePath _ _ _ _ _ _ (den i).2.1 uc (den i).2.2.2 hC,map_mul,map_mul,
      emR,moveInv l LC uc,emC,hMC]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3600 in
private theorem applyTensor44 (tensor : Conway.Targets.sixPointTripleTensor)
    (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (A B C D E F G P Q S U V W H p q r s d t a b c e k : K)
    (x y z v : T) (PB PC : Fin 6 → T) (nC : C ≠ 0) :
  E+F+G+P+Q+S=2*(A+B+C+D) →
  U=E+F+G-(A+B+C) →
  V=E+P+Q-(A+B+D) →
  W=F+P+S-(A+C+D) →
  H=G+Q+S-(B+C+D) →
  IsUnit (B*G*C) → IsUnit (A*B*U*F) →
  B*G*p= -A*F → B*G*q=C*E-B*F-A*G → B*G*r=C*P-D*F-A*S →
  B*G*s=C*Q-D*G-B*S → B*G*d= -D*S → A*F*t=C*E-B*F →
  A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F →
  A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*Q-D*G-B*S)+H*(C*E-B*F-A*G)) →
  A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S) →
  A*B*U*F*e=B*G*H*D+B*H*(C*Q-D*G-B*S) → A*B*U*F*k= -B*H*D*S →
  let m := algebraMap K T
  m A*x+m B*(x*v)+m C*z+m D = 0 →
  m E*(x*(x*v))+m F*(x*z)+m G*((x*v)*z)+m P*x+m Q*(x*v)+m S*z=0 →
  ((m U*z+m V)*x+m H*z)*v+m W*z=0 →
  let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
  let R := (1-v)*(y-z)*(z-1)
  let Jreg := Z * Ring.inverse R ^ 2
  let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
    z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
  let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
    v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
  let nb : Fin 6 → T := ![1,1,x,1,x,1]
  let nc : Fin 6 → T := ![1,1,x,x,x,x]
  let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
  let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
    if rank i l < rank i h ∧ rank j l < rank j h then w else 0
  let M := fun j i : Fin 6 =>
    -((H + pre i j 1 0 (F-A-C) + pre i j 2 0 (P-A-D)) *
      (V + pre i j 0 1 (F-A-C) + pre i j 2 1 (S-C-D)) *
      (U + pre i j 0 2 (P-A-D) + pre i j 1 2 (S-C-D)))
  y=x*v → IsUnit Z → IsUnit R →
  (∀ i : Fin 6, IsUnit (db i) ∧ IsUnit (dc i) ∧
    db i * PB i = nb i*R ∧ dc i * PC i = nc i*R) →
  (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
      let i := algebraMap K Y
      let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
        (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
        (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
      l Jreg * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
        (A*B*U*F/C) • Bez) := by
  intro c0 c1 c2 c3 c4 u1 u2 hp hq hr hs hd ht ha hb hc he hk
  intro m H1 H2 H3 Z R Jreg db dc nb nc rank pre M ev uz ur den Y _ _ l h i Bez
  obtain ⟨ul,_,jl,pb,_⟩ := matchPaths44 l x y z v PB PC ev uz ur den
  obtain ⟨_,uh,_,_,pc⟩ := matchPaths44 h x y z v PB PC ev uz ur den
  have rows (f : T →ₐ[K] Y) :
      i A*f x+i B*(f x*f v)+i C*f z+i D=0 ∧
      i E*(f x*(f x*f v))+i F*(f x*f z)+i G*((f x*f v)*f z)+i P*f x+i Q*(f x*f v)+i S*f z=0 ∧
      f v*(i H*f z+(i U*f z+i V)*f x)+i W*f z=0 := by
    refine ⟨?_,?_,?_⟩
    · simpa only [m,i,map_add,map_mul,map_zero,AlgHom.commutes] using congrArg f H1
    · simpa only [m,i,map_add,map_mul,map_zero,AlgHom.commutes] using congrArg f H2
    · rw [mul_comm (f v),add_comm (i H*f z)]
      simpa only [m,i,map_add,map_mul,map_zero,AlgHom.commutes] using congrArg f H3
  have raw := tensor Y (l x) (l v) (l z) (h x) (h v) (h z)
    (i A) (i B) (i C) (i D) (i E) (i F) (i G) (i P) (i Q) (i S) (i U) (i V) (i W) (i H)
    (i p) (i q) (i r) (i s) (i d) (i t) (i a) (i b) (i c) (i e) (i k)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg i c0)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg i c1)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg i c2)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg i c3)
    (by simpa only [map_add,map_sub,map_mul,map_ofNat] using congrArg i c4)

    (rows h).1 (rows h).2.1 (rows h).2.2
    (rows l).1 (rows l).2.1 (rows l).2.2 ul uh
    (by simpa only [map_mul] using u1.map i) (by simpa only [map_mul] using u2.map i)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hp)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hq)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hr)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hs)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hd)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i ht)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i ha)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hb)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hc)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i he)
    (by simpa only [map_add,map_sub,map_mul,map_neg] using congrArg i hk)
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i3 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i4 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (l k : Fin 6 → ℕ) (v : Y) =>
    if l j < k j ∧ l i < k i then v else 0
  let K0 := fun j ii : Fin 6 =>
    -((i H+before j ii i3 i1 (i F-i A-i C)+before j ii i4 i1 (i P-i A-i D)) *
      (i V+before j ii i1 i3 (i F-i A-i C)+before j ii i4 i3 (i S-i C-i D)) *
      (i U+before j ii i1 i4 (i P-i A-i D)+before j ii i3 i4 (i S-i C-i D)))

  have h0 : i1 = fun j => rank j 0 := by funext j; fin_cases j <;> rfl
  have h3 : i3 = fun j => rank j 1 := by funext j; fin_cases j <;> rfl
  have h4 : i4 = fun j => rank j 2 := by funext j; fin_cases j <;> rfl
  have step (q0 : Prop) [Decidable q0] (b0 : K) :
      i (if q0 then b0 else 0) = if q0 then i b0 else 0 := by
    by_cases h0 : q0 <;> simp [h0]
  have hk0 (j k : Fin 6) : i (M k j)=K0 k j := by
    simp only [M,pre,K0,before,h0,h3,h4,map_add,map_mul,map_neg,map_sub,step,map_zero,and_comm]
  let bl : Fin 6 → Y := ![l z*(l v-1)*(l x-1)*(l v*l x-l z),-l z*(l v-1)*(l x-l z)*(l v*l x-1),
    -l x*(l v-1)*(l z-1)*(l v*l x-l z),-(l x-l z)*(l v*l x-1)*(l v*l x-l z),
    -l x*l z*(l v-1)*(l z-1)*(l v*l x-1),l z*(l x-1)*(l v*l x-1)*(l v*l x-l z)]
  let cr : Fin 6 → Y := ![h z*(h x-1),-h z*(h x-h z),-h x*(h z-1),-h x*(h x-h z),-h x*h z*(h z-1),h x*h z*(h x-1)]
  let LB := (1-l v)*l z*(l x-l z)*(l x-1)*(l z-1)*(l x*l v-l z)*(l x*l v-1)
  let LC := h v*(h z*(h x-h z)*(h x-1)*(h z-1))
  let L0 := (1-l v)*(l x*l v-l z)*(l z-1)
  let R0 := (1-h v)*(h x*h v-h z)*(h z-1)
  let Bp := fun j => L0*Ring.inverse LB*bl j
  let Cp := fun j => R0*Ring.inverse LC*cr j
  have ep (j : Fin 6) : l (PB j)=Bp j := pb j
  have eq (j : Fin 6) : h (PC j)=Cp j := pc j
  have sum : (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
      ∑ j : Fin 6, ∑ k : Fin 6, Bp j*K0 k j*Cp k := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def,ep,eq,show algebraMap K Y (M k j)=K0 k j from hk0 j k]
    ac_rfl
  have jc : l Jreg=(l v*LB)*(Ring.inverse L0)^2 := jl
  apply ((isUnit_iff_ne_zero.mpr nC).map i).mul_right_inj.mp
  rw [sum,jc,Algebra.smul_def,←mul_assoc (i C) (algebraMap K Y (A*B*U*F/C)) Bez]
  rw [show i C * algebraMap K Y (A*B*U*F/C) = i A*i B*i U*i F by
    change i C*i (A*B*U*F/C)=_
    rw [←map_mul,mul_div_cancel₀ _ nC,map_mul,map_mul,map_mul]]
  dsimp only [Bez]
  rw [ev,map_mul l x v,map_mul h x v]
  exact raw

private theorem markedSelf44 (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (x y z v : T) (ev : y=x*v) (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ w, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
      (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) :
    ∃! ψ : T →ₐ[K] T, ψ x=x ∧ ψ v=v ∧ ψ z=z := by
  refine ⟨AlgHom.id K T,⟨rfl,rfl,rfl⟩,?_⟩
  intro ψ h
  apply AlgHom.ext
  intro t
  obtain ⟨w,rfl⟩ := nf.surjective t
  change ψ (nf w) = nf w
  rw [form,ev]
  simp only [map_add,map_smul,map_mul,map_pow,map_one,h.1,h.2.1]

private theorem markedPower44 (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (x y : T) (nf : (Fin 6 → K) ≃ₗ[K] T)
    (form : ∀ w, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
      (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) :
    x^2 ≠ 0 := by
  intro h
  let u : Fin 6 → K := ![0,0,1,0,0,0]
  have eq : nf u = nf 0 := by
    rw [map_zero,form]
    simp [u,h]
  have e : (1:K)=0 := congrFun (nf.injective eq) 2
  exact one_ne_zero e

private theorem poleLoss44 (K T : Type) [Field K] [CommRing T] [Algebra K T]
    (x N : T) (φ : T →ₐ[K] K) (χ : K) (ρ : T → K) (ObsC : T → Fin 6 → K)
    (inj : Function.Injective ObsC) (nz : χ ≠ 0)
    (hker : ∀ h : T, φ h = 0 ↔ ∃ j : T, h = x*j)
    (htr : ∀ h j : T, ρ (N*(h*j)) = χ * φ h * φ j)
    (nx : N*x=0) (xx : x^2 ≠ 0) :
    (∀ g h : T, (ObsC (N*g) = ObsC (N*h) ↔ φ g = φ h)) ∧
    (∀ g h : T, ∃ a b : T, ObsC (N*a) = ObsC (N*g) ∧
      ObsC (N*b) = ObsC (N*h) ∧ a*b ≠ g*h) := by
  have e (t : T) : ρ (N*t) = χ*φ t := by simpa only [mul_one,map_one] using htr t 1
  have shift (g : T) : ObsC (N*(g+x))=ObsC (N*g) := by rw [mul_add,nx,add_zero]
  constructor
  · intro g h
    constructor
    · intro he
      apply mul_left_cancel₀ nz
      rw [←e,←e,inj he]
    · intro he
      have eq : φ (g-h) = 0 := by rw [map_sub,he,sub_self]
      obtain ⟨j,hj⟩ := (hker _).mp eq
      apply congrArg ObsC
      apply sub_eq_zero.mp
      rw [←mul_sub,hj,←mul_assoc,nx,zero_mul]
  · intro g h
    by_contra! bad
    have u := bad (g+x) h (shift g) rfl
    have w := bad g (h+x) rfl (shift h)
    have b := bad (g+x) (h+x) (shift g) (shift h)
    apply xx
    linear_combination b-u-w

set_option maxRecDepth 3800 in
set_option maxHeartbeats 8800000 in
theorem Conway.Proofs.sixPointSignedMarkedProduct :
    Conway.Targets.sixPointBlindReconstruction →
    Conway.Targets.sixPointTripleTensor →
    Conway.Targets.sixPointSignedMarkedProduct := by
  intro blind tensor K _ _ σ sym diag rows pair triple A B C D E F G P Q S U V W H
  intro p q r s d J t a b c e k f0 f1 g0 g1 f g I T x y z ι L v Z R N Jreg db dc nb nc PB PC rank pre M
  obtain ⟨c0,c1,c2,c3,c4,n1,n2,n3,n4,n5,n6,n7,n8,n9,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25⟩ :=
    fromChannels K σ sym diag rows pair triple
  obtain ⟨rep,marked,ul,ev,uz,ur,uj,xn,den,nf,form,perf,bijB,bijC,face,inv⟩ :=
    blind K σ sym diag rows pair triple
  refine ⟨?_,rep,marked,ul,ev,uz,ur,uj,xn,den,nf,form,?_⟩
  · intro R _ _ x v z ι
    exact chartRows (ι A) (ι B) (ι C) (ι D) (ι E) (ι F) (ι G) (ι P) (ι Q) (ι S) (ι U) (ι V) (ι W) (ι H) x v z
      (by simpa only [E,F,G,P,Q,S,map_add,map_sub,map_mul,map_ofNat] using congrArg ι c0)
      (by simpa only [E,F,G,P,Q,S,map_add,map_sub] using congrArg ι c1)
      (by simpa only [E,F,G,P,Q,S,map_add,map_sub] using congrArg ι c2)
      (by simpa only [E,F,G,P,Q,S,map_add,map_sub] using congrArg ι c3)
      (by simpa only [E,F,G,P,Q,S,map_add,map_sub] using congrArg ι c4)
      ((isUnit_iff_ne_zero.mpr n13).map ι)
  intro ρ ObsB ObsC GB GC χ pole
  have hh := (marked T x v z).mpr (markedSelf44 K T x y z v ev nf form)
  obtain ⟨hp,hq,hr,hs,hd,ht,ha,hb,hc,he,hk⟩ :=
    sixCyclicCoeffs K A B C D E F G P Q S U V W H n1 n2 n6 n7 n11
  have u1 : IsUnit (B*G*C) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero n2 n7) n3)
  have u2 : IsUnit (A*B*U*F) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n11) n6)
  have signed : (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
      let i := algebraMap K Y
      let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
        (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
        (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
      l Jreg * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
        (A*B*U*F/C) • Bez) := by
    unfold M
    rw [show σ 1 3 = F-A-C by dsimp only [F,A,C]; ring,
        show σ 1 4 = P-A-D by dsimp only [P,A,D]; ring,
        show σ 3 4 = S-C-D by dsimp only [S,C,D]; ring]
    exact applyTensor44 tensor K T A B C D E F G P Q S U V W H p q r s d t a b c e k
      x y z v PB PC n3 c0 c1 c2 c3 c4 u1 u2 hp hq hr hs hd ht ha hb hc he hk
      hh.1 hh.2.1 hh.2.2 ev uz ur den
  refine ⟨perf,bijB,bijC,?_,signed,inv signed⟩
  intro hS B0
  obtain ⟨det,φ,ex,ey,ez,evv,ker,nχ,nN,ann,trace,sq⟩ := face hS
  refine ⟨det,φ,ex,ey,ez,evv,ker,nχ,nN,ann,trace,sq,?_⟩
  have nx : N*x=0 := calc
    N*x = x*N := mul_comm N x
    _ = ι S := xn
    _ = ι 0 := congrArg ι hS
    _ = 0 := map_zero ι
  exact poleLoss44 K T x N φ χ ρ ObsC bijC.1 nχ ker trace nx (markedPower44 K T x y nf form)

