import Mathlib
import ConwayLane.DoubleCopy.Lemmas
set_option maxRecDepth 5000
set_option maxHeartbeats 1250000
set_option linter.all false

private theorem weightChange {R : Type} [CommRing R] (m d q r a k B N : R)
    (dd : q*N=216*m*a^3*B) (hc : 4*m*d^2*k * 27= -4*q*r) :
    q * (-(d^2)*k*N-8*r*a^3*B)=0 := by
  linear_combination -(d^2)*k*dd-2*a^3*B*hc

private theorem triad {R : Type} [CommRing R] (t x y u w z q l₁ l₂ B J H A G F n : R)
    (hc : (-1620-9*l₁)*(540+t*l₂)-t*l₁*(-155520-9*l₂)= -6480*q^2)
    (ha : q^2*t*(2*A+(42-5*x)*H)=(-1620-9*l₁)*F+t*l₁*n)
    (hb : 15*q^2*(2*G+(-32*t*x+x-2)*H)=(-155520-9*l₂)*F+(540+t*l₂)*n) :
  let a := 60*q^2
  let M := !![2*t,1,1; 2*t*x^2,x,1; 2*y^2,y,t] *
    !![a,0,0; -30*t*q^2*(42-5*x),30*(-1620-9*l₁),30*t*l₁;
       -30*q^2*(-32*t*x+x-2),2*(-155520-9*l₂),2*(540+t*l₂)] *
    !![16-3*w,-3*t,-2; B,0,0; (4320*(t+u)+72)*w-16128*(t+u)+9*J,q,0]
  q*M.det= -432*a^3*(x-1)*(t-y)*(t*x-y)*B ∧
  ((16-3*w)*(t-u)+(-3*t)*(x-w)+(-2)*(y-z)=H →
   B*(t-u)=F →
   ((4320*(t+u)+72)*w-16128*(t+u)+9*J)*(t-u)+q*(x-w)=n →
    M.mulVec ![t-u,x-w,y-z] = a • ![2*t*H+t*A+G,2*t*x^2*H+x*(t*A)+G,2*y^2*H+y*(t*A)+t*G]) := by
  intro a M
  let m := 2*(y-t)*(x-1)*(t*x-y)
  let U := !![2*t,1,1; 2*t*x^2,x,1; 2*y^2,y,t]
  let Z := !![a,0,0; -30*t*q^2*(42-5*x),30*(-1620-9*l₁),30*t*l₁;
       -30*q^2*(-32*t*x+x-2),2*(-155520-9*l₂),2*(540+t*l₂)]
  let L := !![16-3*w,-3*t,-2; B,0,0; (4320*(t+u)+72)*w-16128*(t+u)+9*J,q,0]
  have dd : q*M.det=216*m*a^3*B := by
    have du : U.det=m := by
      norm_num [U, Matrix.det_fin_three]
      unfold m
      ring
    have dz : Z.det = -6480*q^2*(60*a) := by
      norm_num [Z, Matrix.det_fin_three]
      linear_combination 60*a*hc
    have dl : L.det = -2*q*B := by
      norm_num [L, Matrix.det_fin_three]
      <;> ring
    change q * (U*Z*L).det = _
    rw [Matrix.det_mul, Matrix.det_mul,du,dz,dl]
    unfold a
    ring
  constructor
  · rw [dd]
    unfold m
    ring
  · intro h f k
    have lv : L.mulVec ![t-u,x-w,y-z] = ![H,F,n] := by
      funext i
      fin_cases i <;> norm_num [L,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      · linear_combination h
      · linear_combination f
      · linear_combination k
    have zv : Z.mulVec ![H,F,n] = a • ![H,t*A,G] := by
      funext i
      fin_cases i <;> norm_num [Z,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      · unfold a
        linear_combination -30*ha
      · unfold a
        linear_combination -2*hb
    have uv : U.mulVec ![H,t*A,G]= ![2*t*H+t*A+G,2*t*x^2*H+x*(t*A)+G,2*y^2*H+y*(t*A)+t*G] := by
      funext i
      fin_cases i <;> norm_num [U,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
    change (U*Z*L).mulVec _ = _
    rw [← Matrix.mulVec_mulVec,lv,← Matrix.mulVec_mulVec,zv,Matrix.mulVec_smul,uv]


theorem Conway.Proofs.ramifiedFaceAdjoint : Conway.Targets.sixPointRamifiedTrace → Conway.Targets.ramifiedFaceAdjoint := by
  intro T
  unfold Conway.Targets.ramifiedFaceAdjoint
  intro S mul D C e
  refine ⟨?_,?_,?_⟩
  · have ann : ∀ g : Fin 6 → ℚ, S g = 0 ↔ ∃ c : ℚ, g = c • C := by
      intro g
      constructor
      · intro h
        refine ⟨g 5 / (-4128768), ?_⟩
        have r (i : Fin 6) := congrFun h i
        have h1 := r 1
        have h2 := r 2
        have h3 := r 3
        have h4 := r 4
        have h5 := r 5
        norm_num [S] at h1 h2 h3 h4 h5
        funext j
        fin_cases j <;> norm_num [C] <;> linarith
      · rintro ⟨c,rfl⟩
        funext j
        fin_cases j <;> norm_num [S,C] <;> ring
    have im : ∀ g : Fin 6 → ℚ, (∃ v : Fin 6 → ℚ, S v = g) ↔ g 0 = 0 := by
      intro g
      constructor
      · rintro ⟨v,rfl⟩
        rfl
      · intro h
        refine ⟨![g 1,g 2,g 3,g 4,g 5,0], ?_⟩
        funext j
        fin_cases j <;> norm_num [S,h]
    have r (g : Fin 6 → ℚ) : mul g e = g 0 • e + g 1 • S e := by
      funext j
      fin_cases j <;> norm_num [mul,S,e,D] <;> ring
    have l (g : Fin 6 → ℚ) : mul C g = g 0 • C := by
      funext j
      fin_cases j <;> norm_num [mul,S,C] <;> ring
    have en : e 0 = 1 := by norm_num [e,D]
    have ez : e 1 = 0 := by norm_num [e,D]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, en, ez, ?_, ?_⟩
    · intro h
      have := congrFun h 1
      norm_num [C] at this
    · rw [l]
      norm_num [C]
    · intro h
      have := congrFun h 1
      norm_num [S,e,D] at this
    · funext j
      fin_cases j <;> norm_num [mul,S,e,D]
    · intro g
      refine ⟨?_, ann g, im g, l g, ?_, r g, ?_⟩
      · funext j
        fin_cases j <;> norm_num [mul,S,D] <;> ring
      · norm_num [mul,S,D,e] <;> ring
      · norm_num [mul,S,D,e] <;> ring
    · rw [r,en,ez,one_smul,zero_smul,add_zero]
    · funext j
      fin_cases j <;> norm_num [S,e,D,C]
    · intro g h
      constructor <;> norm_num [mul,S] <;> rfl
  
  · intro X F t l E
    have deg : F.natDegree = 6 := by
      unfold F X
      compute_degree!
    have hf : F ≠ 0 := by
      intro h
      rw [h] at deg
      simp at deg
    have zero : t^2*((8*t+1)*(16*t-1)*(8064*t^2+184*t+17))=0 := by
      have z : Polynomial.aeval (AdjoinRoot.root F) F=0 := by
        rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] <;> exact dvd_refl _
      change Polynomial.aeval t (Polynomial.X^2*((8*Polynomial.X+1)*(16*Polynomial.X-1)*
        (8064*Polynomial.X^2+184*Polynomial.X+17)) : Polynomial ℚ)=0 at z
      simpa [map_ofNat] using z
    refine ⟨?_,zero,?_⟩
    · let P := AdjoinRoot.powerBasis hf
      have hd : P.dim=6 := (AdjoinRoot.powerBasis_dim hf).trans deg
      let W := P.basis.reindex (finCongr hd)
      have we (i : Fin 6) : W i = t^(i:ℕ) := by
        unfold W
        rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
        rfl
      have eq : E = ⇑W.equivFun.symm := by
        funext v
        rw [Module.Basis.equivFun_symm_apply]
        norm_num [we,Fin.sum_univ_succ,Algebra.smul_def,E,l]
        <;> ring
      rw [eq]
      exact W.equivFun.symm.bijective
    · unfold Conway.Targets.sixPointRamifiedTrace at T
      let Q := 4320*t^2+72*t+9
      let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
      have u : IsUnit Q := (T.1 _ t 0 0).2.1 zero
      obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp u
      let x := i*(16128*t^2+18-9*t*P)
      let y := algebraMap ℚ (AdjoinRoot F) (1/2)*(-3*t*x+16*t+4)
      have h : Q*x=16128*t^2+18-9*t*P := by unfold x; rw [← mul_assoc,hi,one_mul]
      have k : (2:AdjoinRoot F)*algebraMap ℚ (AdjoinRoot F) (1/2) = 1 := by
        have v := congrArg (algebraMap ℚ (AdjoinRoot F)) (show (2:ℚ)*(1/2) = 1 by norm_num)
        simpa only [map_mul,map_one,map_ofNat] using v
      have j : -3*t*x+16*t-2*y+4=0 := by
        unfold y
        rw [← mul_assoc 2 _ _,k,one_mul]
        ring
      obtain ⟨_,_,cmp,f⟩ := T.1 _ t x y
      exact (f (cmp.mpr ⟨zero,h,j⟩)).1
  · intro R _ _ P Q H n f l E
    unfold Conway.Targets.sixPointRamifiedTrace at T
    have pos (k : ℕ) (hk : k ≠ 0) : IsUnit (k : R) := by
      have h : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
      simpa using h.map (algebraMap ℚ R)
    have cancel (v : R) (hv : IsUnit v) {b : R} (h : v*b=0) : b=0 := by
      rcases hv with ⟨c,rfl⟩
      simpa using congrArg (fun z : R => (↑(c⁻¹) : R)*z) h
    constructor
    · intro t
      let Z := fun x y : R => f t x y=0 ∧ IsUnit (x-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-y)
      have comp (x y : R) : Z x y ↔ t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ H t x y=0 := by
        have h := (T.1 R t x y).2.2.1
        constructor
        · rintro ⟨v,w⟩
          exact h.mp ⟨congrFun v 0,congrFun v 1,congrFun v 2,w⟩
        · intro h'
          have y' := h.mpr h'
          refine ⟨?_,y'.2.2.2⟩
          funext i
          fin_cases i
          · exact y'.1
          · exact y'.2.1
          · exact y'.2.2.1
      constructor
      · intro h
        have qu : IsUnit (Q t) := (T.1 R t 0 0).2.1 h
        obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp qu
        have tu : IsUnit (2:R) := pos 2 (by decide)
        obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp tu
        let x := i*(16128*t^2+18-9*t*P t)
        let y := j*(-3*t*x+16*t+4)
        have hx : Q t*x=16128*t^2+18-9*t*P t := by unfold x; rw [← mul_assoc,hi,one_mul]
        have hy : H t x y=0 := by
          unfold H y
          rw [← mul_assoc 2 j _,hj,one_mul]
          ring
        refine ⟨(x,y),(comp x y).mpr ⟨h,hx,hy⟩,?_⟩
        rintro ⟨w,z⟩ hz
        obtain ⟨_,a,b⟩ := (comp w z).mp hz
        have eq : w=x := by
          apply sub_eq_zero.mp
          apply cancel _ qu
          linear_combination a-hx
        apply Prod.ext eq
        change z=y
        apply sub_eq_zero.mp
        apply cancel _ tu
        unfold H at hy b
        linear_combination hy-b-3*t*eq
      · rintro ⟨⟨x,y⟩,h,_⟩
        exact ((comp x y).mp h).1
    intro t x y u w z J B q l₁ l₂ a M d r V
    let A := -27*t*x-5*x*y+6*x+42*y-76
    let G := -32*t*x*y+63*t*x+x*y-2*y
    let m := 2*(y-t)*(x-1)*(t*x-y)
    obtain ⟨ht,qu,cmp,hs⟩ := T.1 R t x y
    obtain ⟨h1,h2,h4,hm,ha,hb,hc,hr⟩ := ht
    change q^2*t*(2*A+(42-5*x)*H t x y)=(-1620-9*l₁)*(t^2*P t)+t*l₁*n t x at ha
    change 15*q^2*(2*G+(-32*t*x+x-2)*H t x y)=(-155520-9*l₂)*(t^2*P t)+(540+t*l₂)*n t x at hb
    change (-1620-9*l₁)*(540+t*l₂)-t*l₁*(-155520-9*l₂)= -6480*q^2 at hc
    change -2*r=m*d*(x*y*(y-t)*(t-1)*(y-t*x)) at hr
    have jd : (t-u)*J=t*P t-u*P u := by
      norm_num [J,E,l,D,P,map_ofNat]
      ring
    have bd : (t-u)*B=t^2*P t-u^2*P u := by
      have ed : E t (D 0) = t*P t := by norm_num [E,l,D,P,map_ofNat]; ring
      unfold B
      rw [ed]
      linear_combination u*jd
    have parts := triad t x y u w z q l₁ l₂ B J (H t x y) A G (t^2*P t) (n t x) hc ha hb
    have dt : q*M.det = -432*a^3*(x-1)*(t-y)*(t*x-y)*B := parts.1
    have dd : q*M.det=216*m*a^3*B := by
      rw [dt]
      unfold m
      ring
    refine ⟨bd, ?_, dt, ?_, ?_⟩
    · intro hu
      norm_num [B,hu,E,l,D,C,map_ofNat] <;> ring
    · intro hu hn hh
      have ww : Q u*w = 16128*u^2+18-9*u*P u := by
        unfold n at hn
        linear_combination hn
      have hw := (T.1 R u w z).2.2.1.mpr ⟨hu,ww,hh⟩
      have fz : f u w z = 0 := by
        funext i
        fin_cases i
        · exact hw.1
        · exact hw.2.1
        · exact hw.2.2.1
      have fx : f t x y = ![2*t*H t x y+t*A+G,2*t*x^2*H t x y+x*(t*A)+G,2*y^2*H t x y+y*(t*A)+t*G] := by
        funext i
        fin_cases i
        · exact h1
        · exact h2
        · exact h4
      rw [fz,sub_zero,fx]
      apply parts.2
      · unfold H at hh ⊢
        linear_combination -hh
      · linear_combination bd-hu
      · unfold n at hn ⊢
        unfold q
        unfold Q at hn ⊢
        linear_combination -hn+9*jd
    · intro hp hn hh
      have hq : IsUnit q := qu hp
      have xx : q*x = 16128*t^2+18-9*t*P t := by
        change q*x-16128*t^2-18+9*t*P t=0 at hn
        linear_combination hn
      obtain ⟨_,⟨ux,uy,ux1,uy1,ut1,uty,utx1,utxy,_⟩,hv,_,he⟩ := hs (cmp.mpr ⟨hp,xx,hh⟩)
      change V = -3*t*P t*((t-1)*(t-y)*(t*x-1)*(t*x-y)) at hv
      let b := q*x*y*(y-t)*(t-1)*(y-t*x)
      change 108*(x-1)*(t*x-1)*(1-y)*E t C = b*(3*t*P t) at he
      have ut : IsUnit (y-t) := by simpa using uty.neg
      have uj : IsUnit (y-t*x) := by simpa using utxy.neg
      have ui : IsUnit (1-y) := by simpa using uy1.neg
      have uf : IsUnit (1-x) := by simpa using ux1.neg
      have ud : IsUnit d := (ux1.mul utx1).mul ui
      have ur : IsUnit r :=
        ((((uf.mul ut1).mul uty).mul (((ux.mul ux1).mul utx1).mul utxy))).mul (((uy.mul ut).mul uj).mul uy1)
      have ub : IsUnit b := ((((hq.mul ux).mul uy).mul ut).mul ut1).mul uj
      have ud54 : IsUnit (54*d) := (show IsUnit (54:R) from pos 54 (by decide)).mul ud
      obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp ud54
      obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp (show IsUnit (2:R) from pos 2 (by decide))
      have hk : 54*d*(i*b)=b := by rw [← mul_assoc,hi,one_mul]
      have jets (h : t^2=0) : x=2+t ∧ y=2+5*t := by
        have hx : x = 2+t := by
          apply sub_eq_zero.mp
          apply cancel q hq
          have v : q*(2+t)-(16128*t^2+18-9*t*P t) =
              t^2*(9289728*t^3+792576*t^2-35424*t-7848) := by unfold q Q P; ring
          rw [h,zero_mul] at v
          linear_combination xx-v+16128*h
        refine ⟨hx,?_⟩
        apply sub_eq_zero.mp
        apply cancel 2 (pos 2 (by decide))
        unfold H at hh
        linear_combination -hh-3*t*hx-3*h
  
      refine ⟨(show IsUnit (60:R) from pos 60 (by decide)).mul (hq.pow 2),ud,ur,
        ⟨i*b,j*(-3*t*P t),(isUnit_of_mul_isUnit_right (show IsUnit (54*d*i) by rw [hi]; exact isUnit_one)).mul ub,hk,?_,?_,?_,?_,?_,?_⟩,jets⟩
      · have h1' : 4*m*d^2*(i*b) * 27= -4*q*r := by
          have v : 54*d*(i*b)=q*x*y*(y-t)*(t-1)*(y-t*x) := hk
          linear_combination 2*m*d*v-2*q*hr
        apply sub_eq_zero.mp
        apply cancel q hq
        exact weightChange m d q r a (i*b) B M.det dd h1'
      · rw [hv]
        linear_combination (t-1)*(t-y)*(t*x-1)*(t*x-y)*(-3*t*P t)*hj
      · linear_combination (-3*t*P t)*hj
      · apply sub_eq_zero.mp
        apply cancel (108*d) ((show IsUnit (108:R) from pos 108 (by decide)).mul ud)
        have he' : 108*d*E t C = b*(3*t*P t) := by unfold d; linear_combination he
        linear_combination -he' + (3*t*P t)*hk + (54*d*(i*b)*3*t*P t)*hj
      · intro h
        apply sub_eq_zero.mp
        apply cancel (54*d) ud54
        obtain ⟨hx,hy⟩ := jets h
        have v : 3*b-54*d*(-8-76*t)=0 := by
          unfold b d q Q
          rw [hx,hy]
          linear_combination (-259200*t^6+280800*t^5+2233332*t^4+717066*t^3-1658556*t^2-1205550*t-216756)*h
        linear_combination 3*hk+v
      · intro ht
        obtain ⟨hx,hy⟩ := jets ht
        have et : t*P t = -17*t := by
          unfold P
          linear_combination (-48-4416*t+88064*t^2+1032192*t^3)*ht
        constructor
        · linear_combination 2*(-3*t*P t)*hj-6*et-51*t*hx-51*ht
        intro hu
        have t3 : t^3=0 := by rw [pow_succ,ht,zero_mul]
        have t4 : t^4=0 := by rw [pow_succ,t3,zero_mul]
        have t5 : t^5=0 := by rw [pow_succ,t4,zero_mul]
        have u3 : u^3=0 := by rw [pow_succ,hu,zero_mul]
        have u4 : u^4=0 := by rw [pow_succ,u3,zero_mul]
        have bv : B = -17*(t+u)-48*t*u := by
          norm_num [B,J,E,l,D,map_ofNat,ht,t3,t4,t5,hu,u3,u4]
          <;> ring_nf <;> simp only [hu,zero_mul,mul_zero,add_zero,zero_add,sub_zero] <;> ring
        let β := 51*(t+u)-366*t*u
        have hb : 54*B= -(q*(y-t))*β := by
          rw [bv,hy]
          unfold β q Q
          rw [ht]
          linear_combination (9180-65880*u+14688*(t+u)-105408*t*u)*ht
        let L := x*y*(1-t)*(y-t*x)
        have kn : 54*d*(i*b)= -(q*(y-t))*L := by
          rw [hk]
          unfold b L
          ring
        apply sub_eq_zero.mp
        apply cancel 54 (pos 54 (by decide))
        change 54*(L*B-d*(i*b)*β)=0
        linear_combination L*hb-β*kn

