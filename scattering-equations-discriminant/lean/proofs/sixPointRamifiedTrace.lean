import Mathlib
import ConwayLane.DoubleCopy.Lemmas
set_option maxRecDepth 3000
set_option maxHeartbeats 8000000
set_option linter.all false

private theorem ramifiedElim :
∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
  let H := -3*t*x+16*t-2*y+4
  let A := -27*t*x-5*x*y+6*x+42*y-76
  let B := -32*t*x*y+63*t*x+x*y-2*y
  let Q := 4320*t^2+72*t+9
  let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  (H=0 ∧ t*A=0 ∧ B=0) ↔
    (t^2*P=0 ∧ Q*x=16128*t^2+18-9*t*P ∧ H=0 ∧ IsUnit Q) := by
  intro R _ _ t x y H A B Q P
  have pos (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
    have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using h.map (algebraMap ℚ R)
  have cancel (c : R) (hc : IsUnit c) {z : R} (h : c*z=0) : z=0 := by
    rcases hc with ⟨u,rfl⟩
    simpa using congrArg (fun v : R => (↑(u⁻¹) : R)*v) h
  let N := 16128*t^2+18
  let d := Q*x-N
  let c := 96*t-3
  let U := 15*t*x^2-260*t*x+672*t-8*x+16
  let V := 96*t^2*x^2-512*t^2*x-3*t*x^2+20*t*x-32*t+4*x-8
  let L := 15*t*(Q*x+N)+(-260*t-8)*Q
  let Z := 6220800*t^3*x-9953280*t^3-90720*t^2*x+17280*t^2+9720*t*x+237600*t-405*x+6210
  have ru : U = 2*A+(42-5*x)*H := by unfold U A H; ring
  have rv : V = 2*B+(-32*t*x+x-2)*H := by unfold V B H; ring
  have rd : 15*V-c*U=4*d := by unfold V c U d Q N; ring
  have rq : Q^2*U=d*L-1620*t*P := by unfold U d L N P Q; ring
  have re : 15*Q^2*V=540*(d+9*t*P)+Z*(t*d)-155520*(t^2*P) := by
    have rz : 4*Q^2+c*L=540+t*Z := by unfold L Q N c Z; ring
    calc
      _ = Q^2*(15*V-c*U)+c*(Q^2*U) := by ring
      _ = (4*Q^2+c*L)*d-1620*c*t*P := by rw [rd,rq]; ring
      _ = _ := by rw [rz]; unfold c; ring
  constructor
  · rintro ⟨h,a,b⟩
    have u : t*U=0 := by rw [ru,h]; linear_combination 2*a
    have v : V=0 := by rw [rv,h,b]; ring
    have w : t*d=0 := by
      apply cancel 4 (pos 4 (by decide))
      linear_combination -t*rd + 15*t*v - c*u
    have p : t^2*P=0 := by
      apply cancel 1620 (pos 1620 (by decide))
      linear_combination t*rq - Q^2*u + L*w
    have dd : d+9*t*P=0 := by
      apply cancel 540 (pos 540 (by decide))
      linear_combination -re + 15*Q^2*v - Z*w + 155520*p
    refine ⟨p,?_,h,?_⟩
    · unfold d N at dd
      linear_combination dd
    · have bz : Q*(1123693756416*t^5+100204871680*t^4-6850953728*t^3-245499968*t^2-1215000*t+151875) =
          1366875+(4702959360*t+96522336)*(t^2*P) := by unfold Q P; ring
      rw [p,mul_zero,add_zero] at bz
      exact isUnit_of_mul_isUnit_left (bz.symm ▸ (show IsUnit (1366875:R) from pos 1366875 (by decide)))
  · rintro ⟨p,e,h,q⟩
    have dd : d+9*t*P=0 := by unfold d N; rw [e]; ring
    have w : t*d=0 := by linear_combination t*dd-9*p
    have u : t*U=0 := by
      apply cancel (Q^2) (q.pow 2)
      linear_combination t*rq + L*w - 1620*p
    have v : V=0 := by
      apply cancel (15*Q^2) ((show IsUnit (15:R) from pos 15 (by decide)).mul (q.pow 2))
      rw [re,dd,w,p]
      ring
    refine ⟨h,?_,?_⟩
    · apply cancel 2 (pos 2 (by decide))
      rw [ru,h] at u
      linear_combination u
    · apply cancel 2 (pos 2 (by decide))
      rw [rv,h] at v
      linear_combination v

private theorem evalSix :
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let W : Fin 6 → Fin 6 → ℚ :=
  ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
    ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
    ![0, -2/3, -22/3, -576, 0, 0],
    ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
    ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
    ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
∀ (R : Type) [CommRing R] [Algebra ℚ R] (t : R),
  let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let l := algebraMap ℚ R
  let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  t^2*P=0 → (∀ g h : Fin 6 → ℚ, E (mul g h)=E g*E h) := by
  intro S mul W C R _ _ t P l E p
  have ea (g h : Fin 6 → ℚ) : E (g+h) = E g + E h := by
    simp only [E, Pi.add_apply, map_add]
    ring
  have es (c : ℚ) (g : Fin 6 → ℚ) : E (c • g) = l c * E g := by
    simp only [E, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  have st (g : Fin 6 → ℚ) : E (S g) = t * E g := by
    let j := l ((1032192:ℚ)⁻¹)
    have h : j * 1032192 = 1 := by
      have u := congrArg l (show (1032192:ℚ)⁻¹ * 1032192=1 by norm_num)
      simp only [map_mul,map_one,map_ofNat] at u
      exact u
    have hj : j * (17*t^2+48*t^3+4416*t^4-88064*t^5) = t^6 := by
      unfold P at p
      linear_combination -j*p+t^6*h
    have rr : E (S g) = l 0 + l (g 0)*t + l (g 1+17*g 5/1032192)*t^2 +
        l (g 2+48*g 5/1032192)*t^3 + l (g 3+4416*g 5/1032192)*t^4 +
        l (g 4-88064*g 5/1032192)*t^5 := rfl
    rw [rr]
    simp only [E,div_eq_mul_inv,map_mul,map_add,map_sub,map_zero,map_ofNat]
    unfold j at hj
    linear_combination l (g 5) * hj
  intro g h
  simp only [mul,ea,es,st]
  unfold E
  ring

private theorem sixMass :
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let W : Fin 6 → Fin 6 → ℚ :=
  ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
    ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
    ![0, -2/3, -22/3, -576, 0, 0],
    ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
    ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
    ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
  let H := -3*t*x+16*t-2*y+4
  let Q := 4320*t^2+72*t+9
  let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let f1 := (x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1))
  let f2 := (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1))
  let f4 := 4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)
  let D := (t-1)*(t-y)*(t*x-1)*(t*x-y)
  let V := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y) +
    x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
  let l := algebraMap ℚ R
  let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  t^2*P=0 → Q*x=16128*t^2+18-9*t*P → H=0 → IsUnit Q →
  f1=0 → f2=0 → IsUnit (x-1) → V= -3*t*P*D ∧ E C= -4*t*P ∧
  108*(x-1)*(t*x-1)*(1-y)*E C = Q*x*y*(y-t)*(t-1)*(y-t*x)*(3*t*P) := by
  intro S mul W C R _ _ t x y H Q P f1 f2 f4 D V l E p d h q i j ux
  have pos (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
    have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using h.map (algebraMap ℚ R)
  have cancel (c : R) (hc : IsUnit c) {z : R} (h : c*z=0) : z=0 := by
    rcases hc with ⟨u,rfl⟩
    simpa using congrArg (fun v : R => (↑(u⁻¹) : R)*v) h
  have tN : t*V=0 := by
    apply cancel (x-1) ux
    unfold V
    dsimp only [f1,f2] at i j
    linear_combination (t-1)*(t-y)*j-(t*x-1)*(t*x-y)*i
  have pN : P*V= -17*V := by
    unfold P
    linear_combination (1032192*t^3+88064*t^2-4416*t-48)*tN
  have px : P*(x-(2+t))=0 := by
    apply cancel Q q
    unfold Q P at d ⊢
    unfold P at p
    linear_combination ((8*t+1)*(16*t-1)*(8064*t^2+184*t+17))*d + (-9289728*t^3-792576*t^2+35424*t+7848)*p
  have py : P*(y-(2+5*t))=0 := by
    apply cancel 2 (pos 2 (by decide))
    unfold H at h
    linear_combination -P*h-3*t*px-3*p
  have nv : V= -3*t*P*D := by
    have N : P*(V-204*t)=0 := by
      unfold V
      linear_combination (27*t^4+27*t^3*x+43*t^3*y-9*t^3+43*t^2*x*y-63*t^2*x+37*t^2*y-145*t^2-7*t*x*y-28*t*y^2+13*t*y+55*t-8*y^2+15*y)*px + (43*t^4-17*t^3-28*t^2*y-289*t^2-64*t*y+47*t+20*y)*py + (242*t^3+46*t^2-1642*t-578)*p
    have J : P*(t*D-4*t)=0 := by
      unfold D
      linear_combination (t^6+t^5*x-t^5*y+t^5-t^4*x*y-t^4*x-2*t^4*y-3*t^4+t^3*x*y+t^3*y^2+4*t^3*y+t^3-t^2*y^2-t^2*y)*px + (-t^6+t^5+t^4*y+7*t^4+t^3*y-5*t^3-3*t^2*y-4*t^2+t*y+2*t)*py + (-4*t^5+6*t^4+36*t^3-16*t^2-28*t+2)*p
    apply sub_eq_zero.mp
    apply cancel 17 (pos 17 (by decide))
    linear_combination pN-N + 51*J
  have cc : E C= -4*t*P := by
    norm_num [E,C,P,map_ofNat]
    <;> ring
  have rc : 108*(x-1)*(t*x-1)*(1-y)*E C =
      Q*x*y*(y-t)*(t-1)*(y-t*x)*(3*t*P) := by
    rw [cc]
    unfold Q
    linear_combination (-12960*t^7*y-12960*t^6*x*y+12960*t^6*y^2-13176*t^6*y+12960*t^5*x*y^2+12744*t^5*x*y+26136*t^5*y^2+25677*t^5*y-12744*t^4*x*y^2+189*t^4*x*y-12960*t^4*y^3-38421*t^4*y^2+405*t^4*y-189*t^3*x*y^2+27*t^3*x*y+12744*t^3*y^3-594*t^3*y^2+486*t^3*y-432*t^3-27*t^2*x*y^2+432*t^2*x*y-432*t^2*x+189*t^2*y^3-81*t^2*y^2+432*t^2*y-432*t^2+27*t*y^3-432*t*y+432*t)*px + (51840*t^8+12960*t^7*y-76896*t^7-12744*t^6*y-415908*t^6-12960*t^5*y^2-77949*t^5*y+18846*t^5-13176*t^4*y^2+24597*t^4*y+311040*t^4+25677*t^3*y^2+52110*t^3*y+110214*t^3+405*t^2*y^2+918*t^2*y+2808*t^2+54*t*y^2+108*t*y-216*t)*py + (259200*t^7-280800*t^6-2233332*t^5-737586*t^4+1592892*t^3+1172718*t^2+233172*t+4104)*p
  exact ⟨nv,cc,rc⟩

private theorem sixWeights :
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let W : Fin 6 → Fin 6 → ℚ :=
  ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
    ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
    ![0, -2/3, -22/3, -576, 0, 0],
    ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
    ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
    ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
  let H := -3*t*x+16*t-2*y+4
  let Q := 4320*t^2+72*t+9
  let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let l := algebraMap ℚ R
  let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  t^2*P=0 → Q*x=16128*t^2+18-9*t*P → H=0 → IsUnit Q →
  IsUnit (x) ∧ IsUnit (y) ∧ IsUnit (x-1) ∧ IsUnit (y-1) ∧ IsUnit (t-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-1) ∧ IsUnit (t*x-y) ∧
  54*(y-1)*E (W 0) = Q*x*y*(y-t) ∧
  54*(t*x-1)*(y-1)*E (W 1) = -(Q*x*y)*(t-1)*(y-t*x) ∧
  54*E (W 2) = -t*(Q*x*y) ∧
  54*(x-1)*(y-1)*E (W 3) = -(Q*x*y)*(t-1)*(y-t*x) ∧
  54*(t*x-1)*E (W 4) = t*(Q*x)*(y-t*x) ∧
  54*(x-1)*(y-1)*E (W 5) = -(Q*x*y-t*(Q*x))*(y-t*x) := by
  intro S mul W C R _ _ t x y H Q P l E p d h q
  have pos (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
    have h0 : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using h0.map (algebraMap ℚ R)
  have cancel (c : R) (hc : IsUnit c) {z : R} (h0 : c*z=0) : z=0 := by
    rcases hc with ⟨u,rfl⟩
    simpa using congrArg (fun v : R => (↑(u⁻¹) : R)*v) h0
  have es (c : ℚ) (g : Fin 6 → ℚ) : E (c • g) = l c * E g := by
    simp only [E, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  let X := 16128*t^2+18-9*t*P
  let Y := 10368*t^3+9216*t^2+189*t+18
  let M := 31104*t^2+396*t+36
  have dx : Q*x=X := d
  have dy : Q*y=Y := by
    apply sub_eq_zero.mp
    apply cancel 2 (pos 2 (by decide))
    have b : (4+16*t)*Q-3*t*X-2*Y=27*(t^2*P) := by unfold Q X Y P; ring
    unfold H at h
    linear_combination -Q*h-3*t*dx+b+27*p
  have dm : Q*x*y=M := by
    apply sub_eq_zero.mp
    apply cancel Q q
    have b : X*Y-Q*M=(-93312*t^2-82944*t-1701)*(t^2*P) := by unfold X Y M Q P; ring
    rw [p,mul_zero] at b
    linear_combination b + Q*y*dx+X*dy
  have r0 : 54*(y-1)*E (W 0) = Q*x*y*(y-t) := by
    have e : 45*E (W 0) = -29933568*t^5-1521664*t^4+159680*t^3+48272*t^2+480*t+60 := by
      have k := es 45 (W 0)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(Y-Q)*E (W 0)=M*(Y-t*Q) := by
      apply sub_eq_zero.mp
      apply cancel 45 (pos 45 (by decide))
      have cert : 54*(Y-Q)*(-29933568*t^5-1521664*t^4+159680*t^3+48272*t^2+480*t+60)-45*(M*(Y-t*Q))=(-16236288*t^2-7107264*t+50544)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(Y-Q)*e+cert+(-16236288*t^2-7107264*t+50544)*p
    simp only [← dm,← dy,← dx] at k
    apply sub_eq_zero.mp
    apply cancel Q q
    linear_combination k
  have r1 : 54*(t*x-1)*(y-1)*E (W 1) = -(Q*x*y)*(t-1)*(y-t*x) := by
    have e : 15*E (W 1) = 14966784*t^5+760832*t^4-114400*t^3-15936*t^2-170*t-20 := by
      have k := es 15 (W 1)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(t*M-Y-t*X+Q)*E (W 1)=-M*(t-1)*(Y-t*X) := by
      apply sub_eq_zero.mp
      apply cancel 15 (pos 15 (by decide))
      have cert : 54*(t*M-Y-t*X+Q)*(14966784*t^5+760832*t^4-114400*t^3-15936*t^2-170*t-20)-15*(-M*(t-1)*(Y-t*X))=(7273857024*t^5+369764352*t^4-51399360*t^3-8282412*t^2-3779136*t+25272)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(t*M-Y-t*X+Q)*e+cert+(7273857024*t^5+369764352*t^4-51399360*t^3-8282412*t^2-3779136*t+25272)*p
    simp only [← dm,← dy,← dx] at k
    apply sub_eq_zero.mp
    apply cancel Q q
    linear_combination k
  have r2 : 54*E (W 2) = -t*(Q*x*y) := by
    have e : 3*E (W 2) = -1728*t^3-22*t^2-2*t := by
      have k := es 3 (W 2)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(1)*E (W 2)=-t*M := by
      apply sub_eq_zero.mp
      apply cancel 3 (pos 3 (by decide))
      have cert : 54*(1)*(-1728*t^3-22*t^2-2*t)-3*(-t*M)=(0)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(1)*e+cert+(0)*p
    simp only [← dm,← dy,← dx] at k
    linear_combination k
  have r3 : 54*(x-1)*(y-1)*E (W 3) = -(Q*x*y)*(t-1)*(y-t*x) := by
    have e : 15*E (W 3) = 1032192*t^5-169984*t^4-42880*t^3+8362*t^2+110*t+20 := by
      have k := es 15 (W 3)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(M-X-Y+Q)*E (W 3)=-M*(t-1)*(Y-t*X) := by
      apply sub_eq_zero.mp
      apply cancel 15 (pos 15 (by decide))
      have cert : 54*(M-X-Y+Q)*(1032192*t^5-169984*t^4-42880*t^3+8362*t^2+110*t+20)-15*(-M*(t-1)*(Y-t*X))=(501645312*t^4-78413184*t^3-25545132*t^2+4699620*t-66096)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(M-X-Y+Q)*e+cert+(501645312*t^4-78413184*t^3-25545132*t^2+4699620*t-66096)*p
    simp only [← dm,← dy,← dx] at k
    apply sub_eq_zero.mp
    apply cancel Q q
    linear_combination k
  have r4 : 54*(t*x-1)*E (W 4) = t*(Q*x)*(y-t*x) := by
    have e : 435*E (W 4) = -516096*t^5-560128*t^4-270240*t^3-2256*t^2-290*t := by
      have k := es 435 (W 4)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(t*X-Q)*E (W 4)=t*X*(Y-t*X) := by
      apply sub_eq_zero.mp
      apply cancel 435 (pos 435 (by decide))
      have cert : 54*(t*X-Q)*(-516096*t^5-560128*t^4-270240*t^3-2256*t^2-290*t)-435*(t*X*(Y-t*X))=(36369285120*t^6+3353757696*t^5+116624448*t^4+43953840*t^3+36142605*t^2+421119*t+34992)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(t*X-Q)*e+cert+(36369285120*t^6+3353757696*t^5+116624448*t^4+43953840*t^3+36142605*t^2+421119*t+34992)*p
    simp only [← dm,← dy,← dx] at k
    apply sub_eq_zero.mp
    apply cancel Q q
    linear_combination k
  have r5 : 54*(x-1)*(y-1)*E (W 5) = -(Q*x*y-t*(Q*x))*(y-t*x) := by
    have e : 87*E (W 5) = -5160960*t^5+1050624*t^4+222656*t^3-49008*t^2-696*t-116 := by
      have k := es 87 (W 5)
      simp only [map_ofNat] at k
      rw [← k]
      norm_num [E,W,map_ofNat]
      <;> ring
    have k : 54*(M-X-Y+Q)*E (W 5)=-(M-t*X)*(Y-t*X) := by
      apply sub_eq_zero.mp
      apply cancel 87 (pos 87 (by decide))
      have cert : 54*(M-X-Y+Q)*(-5160960*t^5+1050624*t^4+222656*t^3-49008*t^2-696*t-116)-87*(-(M-t*X)*(Y-t*X))=(7273857024*t^6+620587008*t^5-2539346112*t^4+493126704*t^3+142460937*t^2-26918325*t+382968)*(t^2*P) := by
        simp only [X,Y,M,Q,P]
        ring
      linear_combination 54*(M-X-Y+Q)*e+cert+(7273857024*t^6+620587008*t^5-2539346112*t^4+493126704*t^3+142460937*t^2-26918325*t+382968)*p
    simp only [← dm,← dy,← dx] at k
    apply sub_eq_zero.mp
    apply cancel Q q
    linear_combination k
  have unit0 : IsUnit (x) := by
    have a : (X)*(612898062336*t^5+21742151680*t^4-5690909888*t^3+96836272*t^2-3270375*t+384750)=6925500-(5516082561024*t^4+195679365120*t^3-51218188992*t^2-8705005776*t+447890913)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (X) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (6925500:R) from pos 6925500 (by decide)))
    have m : Q*(x)=X := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit1 : IsUnit (y) := by
    have a : (Y)*(818891958140928*t^5+58571167754240*t^4-5890055852224*t^3-62086177744*t^2-763536375*t+72717750)=1308919500-(-8225477258112*t^2-7198084972800*t-34805458251)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (Y) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (1308919500:R) from pos 1308919500 (by decide)))
    have m : Q*(y)=Y := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit2 : IsUnit (x-1) := by
    have a : (X-Q)*(3157096513536*t^5+82992158720*t^4-30870614848*t^3+658744592*t^2-23783625*t+2642625)=23783625-(28413868621824*t^4+746929428480*t^3-277835533632*t^2-30187637136*t+2138115159)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (X-Q) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (23783625:R) from pos 23783625 (by decide)))
    have m : Q*(x-1)=X-Q := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit3 : IsUnit (y-1) := by
    have a : (Y-Q)*(5603829202944*t^5+229151119360*t^4-50826811712*t^3+920750608*t^2-7502625*t+577125)=5194125-(-56288462976*t^2-24080015520*t+602032491)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (Y-Q) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (5194125:R) from pos 5194125 (by decide)))
    have m : Q*(y-1)=Y-Q := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit4 : IsUnit (t-1) := by
    have a : (t-1)*(-1032192*t^5-1120256*t^4-1115840*t^3-1115792*t^2-1115775*t-1115775)=1115775-(1)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (t-1) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (1115775:R) from pos 1115775 (by decide)))
    exact b
  have unit5 : IsUnit (t-y) := by
    have a : (t*Q-Y)*(-133680633053184*t^5-9417545265152*t^4+970976402560*t^3+9061119136*t^2+121196250*t-12119625)=218153250-(-783284959296*t^2-1172605305744*t-4358448144)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (t*Q-Y) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (218153250:R) from pos 218153250 (by decide)))
    have m : Q*(t-y)=t*Q-Y := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit6 : IsUnit (t*x-1) := by
    have a : (t*X-Q)*(-280977113088*t^5-15102627840*t^4+2342290304*t^3-16550176*t^2+195750*t-32625)=293625-(-2528794017792*t^5-135923650560*t^4+21080612736*t^3+4241315808*t^2-1312790634*t+16137027)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (t*X-Q) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (293625:R) from pos 293625 (by decide)))
    have m : Q*(t*x-1)=t*X-Q := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)
  have unit7 : IsUnit (t*x-y) := by
    have a : (t*X-Y)*(-485920588382208*t^5-23636655769600*t^4+4189047456704*t^3-49232179696*t^2+493441875*t-51941250)=934942500-(-4373285295439872*t^5-212729901926400*t^4+37701427110336*t^3+2268520808976*t^2-4433582439189*t+74855542509)*(t^2*P) := by
      simp only [X,Y,Q,P]
      ring
    rw [p,mul_zero,sub_zero] at a
    have b : IsUnit (t*X-Y) := isUnit_of_mul_isUnit_left (a.symm ▸ (show IsUnit (934942500:R) from pos 934942500 (by decide)))
    have m : Q*(t*x-y)=t*X-Y := by
      simp only [← dx,← dy] <;> ring
    exact isUnit_of_mul_isUnit_right (m.symm ▸ b)


  exact ⟨unit0,unit1,unit2,unit3,unit4,unit5,unit6,unit7,r0,r1,r2,r3,r4,r5⟩

private theorem orderedSixCalc :
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let W : Fin 6 → Fin 6 → ℚ :=
  ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
    ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
    ![0, -2/3, -22/3, -576, 0, 0],
    ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
    ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
    ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
let read := fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192
let obs := fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)
let A : Fin 6 → ℚ := ![6487/5130, -176207/119700, 45169/6463800, 1413107/2154600, 35263/3471300, -73681/115710]
Function.Bijective obs ∧
(∀ u v : Fin 6 → ℚ, read (mul u v) C = -4*u 0*v 0) ∧
(∃ g : Fin 6 → ℚ, obs g = A ∧
  g = ![1/2, -9, 5554317584/15351525, -21728141888/3070305, -189443319808/15351525, 144423927808/243675] ∧
  mul g g = ![1/4, -9, -808425658145696/5237095996125, -4287771215507008/1047419199225, 388400617434621952/5237095996125, 68275244264603648/83128507875] ∧
  read (mul g g) C = -1) := by
  intro S mul W C read obs A
  let M : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of
    ![![-29/45, 1/45, -7/5760, 167/138240, -29963/278691840, 559817/35115171840],
    ![29/30, -1/30, -11/26880, -7397/6773760, 2589361/27311800320, -201252091/13765147361280],
    ![0, 0, -1/1792, 439/10838016, -17723/2731180032, 7719277/11012117889024],
    ![1/15, -1/60, -257/241920, 274343/487710720, -2772047/61451550720, 3579351317/495545305006080],
    ![-1/870, -1/870, -3569/7015680, 29531/883975680, -40951781/7128379883520, 2121406661/3592703461294080],
    ![-5/87, 13/783, 737/902016, -35531/64945152, 5531399/130929426432, -114248111/16497107730432]]
  let I : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of
    ![![15/8, 7/4, -15, 55, -63/4, 441/8],
    ![165/8, 14, 510, 20, -1197/2, 315/8],
    ![1876442/5415, 351136/3249, -81797344/5415, 50273152/3249, 36118072/5415, 28424914/1805],
    ![100385912/5415, 48998272/3249, 187185536/5415, -779190272/3249, 174176032/5415, -420664616/1805],
    ![-203908352/1083, -385101824/3249, 3235213312/1083, -5982912512/3249, -2233142272/1083, -713791744/361],
    ![-4581685248/1805, -679641088/361, 27178991616/1805, 3295674368/361, -28225118208/1805, 13897562112/1805]]
  have om : obs = M.mulVec := by
    funext u i
    fin_cases i <;>
      norm_num [obs,read,mul,S,W,M,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  have mi : M * I = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M,I,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
  have im : I * M = 1 := mul_eq_one_comm.mp mi
  have bij : Function.Bijective obs := by
    rw [om]
    have a (g : Fin 6 → ℚ) : I.mulVec (M.mulVec g) = g := by
      rw [Matrix.mulVec_mulVec,im,Matrix.one_mulVec]
    have b (g : Fin 6 → ℚ) : M.mulVec (I.mulVec g) = g := by
      rw [Matrix.mulVec_mulVec,mi,Matrix.one_mulVec]
    exact ⟨Function.LeftInverse.injective a, Function.RightInverse.surjective b⟩
  have r (u v : Fin 6 → ℚ) : read (mul u v) C = -4*u 0*v 0 := by
    norm_num [read,mul,S,C,Matrix.vecHead]
    <;> ring
  refine ⟨bij,r,![1/2, -9, 5554317584/15351525, -21728141888/3070305, -189443319808/15351525, 144423927808/243675],?_,rfl,?_,?_⟩
  · rw [om]
    funext j
    fin_cases j <;> norm_num [M,A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · funext j
    fin_cases j <;> norm_num [mul,S]
  · rw [r]
    norm_num

theorem Conway.Proofs.sixPointRamifiedTrace : Conway.Targets.sixPointRamifiedTrace := by
  unfold Conway.Targets.sixPointRamifiedTrace
  intro S mul W C read obs A0
  refine ⟨?_,orderedSixCalc⟩
  intro R _ _ t x y H Q P f1 f2 f4 D V l E Z
  have pos (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
    have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using h.map (algebraMap ℚ R)
  have cancel (c : R) (hc : IsUnit c) {z : R} (h : c*z=0) : z=0 := by
    rcases hc with ⟨u,rfl⟩
    simpa using congrArg (fun v : R => (↑(u⁻¹) : R)*v) h
  have qu (p : t^2*P=0) : IsUnit Q := by
    have bz : Q*(1123693756416*t^5+100204871680*t^4-6850953728*t^3-245499968*t^2-1215000*t+151875) =
          1366875+(4702959360*t+96522336)*(t^2*P) := by unfold Q P; ring
    rw [p,mul_zero,add_zero] at bz
    exact isUnit_of_mul_isUnit_left (bz.symm ▸ (show IsUnit (1366875:R) from pos 1366875 (by decide)))
  let A := -27*t*x-5*x*y+6*x+42*y-76
  let B := -32*t*x*y+63*t*x+x*y-2*y
  have l1 : f1=2*t*H+t*A+B := by unfold f1 H A B; ring
  have l2 : f2=2*t*x^2*H+x*(t*A)+B := by unfold f2 H A B; ring
  have l4 : f4=2*y^2*H+y*(t*A)+t*B := by unfold f4 H A B; ring
  have cmp : Z ↔ t^2*P=0 ∧ Q*x=16128*t^2+18-9*t*P ∧ H=0 := by
    constructor
    · rintro ⟨a,b,c,ux,uy,uz⟩
      have i : 2*t*(x+1)*H+t*A=0 := by
        apply cancel (x-1) ux
        linear_combination b-l2-a+l1
      have j : 2*(y+t)*H+t*A=0 := by
        apply cancel (t-y) uy
        linear_combination t*(a-l1)-c+l4
      have h : H=0 := by
        apply cancel 2 (pos 2 (by decide))
        apply cancel (t*x-y) uz
        linear_combination i-j
      have v : t*A=0 := by rw [h] at i; linear_combination i
      have u : B=0 := by rw [h,v] at l1; linear_combination a-l1
      obtain ⟨p,d,h0,_⟩ := (ramifiedElim R t x y).mp ⟨h,v,u⟩
      exact ⟨p,d,h0⟩
    · rintro ⟨p,d,h⟩
      obtain ⟨_,a,b⟩ := (ramifiedElim R t x y).mpr ⟨p,d,h,qu p⟩
      change t*A=0 at a
      change B=0 at b
      obtain ⟨_,_,ux,_,_,uy,_,uz,_⟩ := sixWeights R t x y p d h (qu p)
      refine ⟨?_,?_,?_,ux,uy,uz⟩ <;> simp only [l1,l2,l4,h,a,b,mul_zero,add_zero,zero_add]
  refine ⟨?_,qu,cmp,fun z => ?_⟩
  · intro a b n L K m Dp r
    refine ⟨l1,l2,l4,?_,?_,?_,?_,?_⟩
    · unfold m; ring
    · unfold a n L H Q P; ring
    · unfold b K n H Q P; ring
    · unfold L K Q; ring
    · unfold r m Dp; ring
  obtain ⟨p,d,h⟩ := cmp.mp z
  exact ⟨evalSix R t p,sixWeights R t x y p d h (qu p),
    sixMass R t x y p d h (qu p) z.1 z.2.1 z.2.2.2.1⟩


