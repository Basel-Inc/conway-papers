import ConwayLane.DoubleCopy.Lemmas

namespace K40
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
abbrev V := Fin 6 → ℚ
abbrev M := Fin 6 → V
def S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
def mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
def W : Fin 6 → Fin 6 → ℚ :=
  ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
    ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
    ![0, -2/3, -22/3, -576, 0, 0],
    ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
    ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
    ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
def C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
def read := fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192
def obs := fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)
def A : Fin 6 → ℚ := ![6487/5130, -176207/119700, 45169/6463800, 1413107/2154600, 35263/3471300, -73681/115710]
def dot (u v : V) : ℚ := u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4+u 5*v 5
def p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def K : M :=
  let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
  let l : Fin 3 → ℚ := ![1,4,7/2]
  let r : Fin 3 → ℚ := ![1,4,9/2]
  let w : Fin 3 → ℚ := ![-1,2,-4]
  let a := fun i => (1/2:ℚ)*w i*l i*r i
  let s := fun j u v => if pos j u < pos j v then w u*w v*(l u-l v)*(r u-r v) else 0
  fun (i j : Fin 6) =>
    -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
    (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))
def kb (b : V) : V := fun i => dot (K i) b
def q : M :=
  ![![-1/2, 1/4, -4154332/38475, -155293072/38475, 379139584/7695, 137826304/225],
    ![1/4, -7/8, -3786278/89775, 223441432/89775, -34530560/3591, -378615808/1425],
    ![0, 1/4, -1370276/269325, 36094864/269325, 3410432/53865, -43012096/4275],
    ![0, 1/4, -471404/89775, -4895504/89775, 24278528/17955, 978944/75],
    ![0, 1/8, -25245578/6579225, 1442468824/46054575, 134857984/263169, 405407744/731025],
    ![0, -1/4, 47130556/9210915, 537384976/9210915, -2553046528/1842183, -1976356864/146205]]
def recov (b : V) : V := fun j => dot (fun i => q i j) (kb b)
def mass (b : V) : V := fun i => read (mul (q i) (recov b)) C
def n : V := ![0,1,48/17,4416/17,-88064/17,-1032192/17]
def r0 : V := ![15/8,7/4,-15,55,-63/4,441/8]
def r1 : V := ![165/8,14,510,20,-1197/2,315/8]

def unitVec (j : Fin 6) : V := fun i => if i=j then 1 else 0

def mat (m : M) : V →ₗ[ℚ] V where
  toFun v i := dot (m i) v
  map_add' a b := by
    funext i
    simp [dot]
    ring
  map_smul' a b := by
    funext i
    simp [dot]
    ring

def trans (m : M) : M := fun i j => m j i
def recL := (mat (trans q)).comp (mat K)
def obL : V →ₗ[ℚ] V where
  toFun := obs
  map_add' a b := by
    funext i
    simp only [obs, read, mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a b := by
    funext i
    simp only [obs, read, mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma expandV (v : V) :
    v = v 0 • unitVec 0 + v 1 • unitVec 1 + v 2 • unitVec 2 + v 3 • unitVec 3 +
        v 4 • unitVec 4 + v 5 • unitVec 5 := by
  funext i
  fin_cases i <;> norm_num [unitVec]

lemma closeL (f : V →ₗ[ℚ] V) (u : V) (j : Fin 6)
    (h : ∀ k : Fin 6, f (unitVec k) j = u k) (v : V) : f v j=dot u v := by
  conv_lhs => rw [expandV v]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, dot]
  ring

lemma invFin : ∀ i j : Fin 6, obs (recov (unitVec i)) j = unitVec i j := by
  decide +kernel

lemma oright (v : V) : obs (recov v)=v := by
  have h (i : Fin 6) : obL (recL (unitVec i))=unitVec i := funext (invFin i)
  change obL (recL v) = v
  conv_lhs => rw [expandV v]
  simp only [map_add,map_smul,h]
  exact (expandV v).symm

lemma invAll (v : V) : obs (recov v)=v ∧ recov (obs v)=v ∧
    recov v 0=dot r0 v ∧ recov v 1=dot r1 v := by
  have sur : Function.Surjective obL := fun v => ⟨recov v,oright v⟩
  have inj : Function.Injective obL := LinearMap.injective_iff_surjective.mpr sur
  refine ⟨oright v, inj (oright (obs v)), closeL recL _ _ ?_ _, closeL recL _ _ ?_ _⟩
  · change ∀ i : Fin 6, recov (unitVec i) 0=r0 i
    decide +kernel
  · change ∀ i : Fin 6, recov (unitVec i) 1=r1 i
    decide +kernel

lemma jet (g h : V) : mul g h 0 = g 0*h 0 ∧ mul g h 1=g 0*h 1+g 1*h 0 := by
  simp only [mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [S]

lemma cut (z : V) : read z C = -4*z 0 := by
  norm_num [read, mul,C,S]
  ring

lemma massRow (b : V) (i : Fin 6) : mass b i = -4*(q i 0*recov b 0) := by
  unfold mass
  rw [cut,(jet _ _).1]

lemma product (b c : V) :
    let g := recov b
    let h := recov c
    read (mul g h) C=dot (kb b) (mass c) ∧
    dot (kb b) (mass c)= -4*g 0*h 0 ∧
    mul g h 0=g 0*h 0 ∧ mul g h 1=g 0*h 1+g 1*h 0 := by
  have h : dot (kb b) (mass c)= -4*recov b 0*recov c 0 := by
    change dot (kb b) (mass c) = -4 * dot (fun i => q i 0) (kb b) * recov c 0
    simp only [dot, massRow]
    ring
  refine ⟨?_, h, jet _ _⟩
  rw [h,cut,(jet _ _).1]
  ring

lemma nil (b : V) : mass (b+obs n)=mass b ∧ recov (b+obs n) 1=recov b 1+1 := by
  have add : recov (b+obs n) = recov b+n := by
    change recL (b+obs n) = recL b+n
    rw [map_add, show recL (obs n)=n from (invAll n).2.1]
  constructor
  · funext i
    rw [massRow,massRow,add]
    simp [n]
  · rw [add]
    simp [n]

def o : V := ![1,0,0,0,0,0]
def T : V := ![0,1,0,0,0,0]
def Qv : V := ![9,72,4320,0,0,0]
def X : V := ![2,1,-371696/675,81409984/675,-112027648/135,-1103183872/75]
def Y : V := ![2,5,81424/225,416704/225,-3893248/45,-15941632/25]
def Y0 : V := ![4,16,0,0,0,0]
def X0 : V := ![18,153,16560,39744,-792576,-9289728]
def E {R : Type} [CommRing R] [Algebra ℚ R] (t : R) (g : V) : R :=
  let l := algebraMap ℚ R
  l (g 0)+l (g 1)*t+l (g 2)*t^2+l (g 3)*t^3+l (g 4)*t^4+l (g 5)*t^5
def P {R : Type} [CommRing R] (t : R) := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
def Q {R : Type} [CommRing R] (t : R) := 4320*t^2+72*t+9
section
variable {R : Type} [CommRing R] [Algebra ℚ R] (t : R)

lemma eAdd (u v : V) : E t (u+v)=E t u+E t v := by simp [E]; ring
lemma eSub (u v : V) : E t (u-v)=E t u-E t v := by simp [E]; ring
lemma eNeg (u : V) : E t (-u)= -E t u := by simp [E]; ring
lemma eSm (a : ℚ) (v : V) : E t (a • v)=algebraMap ℚ R a * E t v := by simp [E]; ring
lemma eOne : E t o=1 := by simp [E,o]
lemma eT : E t T=t := by simp [E,T]
lemma eQ : E t Qv=Q t := by norm_num [map_ofNat,E,Qv,Q]; ring
lemma eC : E t C= -4*t*P t := by norm_num [map_ofNat,E,C,P]; ring
lemma eX0 : E t X0=16128*t^2+18-9*t*P t := by norm_num [map_ofNat,E,X0,P]; ring
lemma eY0 : E t Y0=4+16*t := by norm_num [map_ofNat,E,Y0]
lemma eS (ht : t^2*P t=0) (v : V) : E t (S v) = t*E t v := by
  let a := v 5 / 1032192
  have hs : S v = ![0,v 0,v 1+17*a,v 2+48*a,v 3+4416*a,v 4-88064*a] := by
    ext i
    fin_cases i <;> simp [S,a] <;> ring
  have h5 : algebraMap ℚ R (v 5) = 1032192 * algebraMap ℚ R a := by
    have h : v 5 = 1032192*a := by dsimp [a]; ring
    exact (congrArg (algebraMap ℚ R) h).trans (by rw [map_mul,map_ofNat])
  rw [hs]
  simp [E,h5,map_ofNat]
  unfold P at ht
  linear_combination -(algebraMap ℚ R a)*ht
lemma eMul (ht : t^2*P t=0) (u v : V) : E t (mul u v)=E t u*E t v := by
  simp only [mul,eAdd,eSm,eS t ht]
  unfold E
  ring
end

def invAllV : V :=
  ![1/144,-35/288,335834841086886197827727/354425900841085057031250,
  -72002779913873350990178/1012645430974528734375,
  74008115996857415824656448/177212950420542528515625,
  1346901418871011671392768/148047577627855078125]
def U : V := mul T X
def AllV : V :=
  mul (mul (mul Qv X) Y) (mul (mul (mul (X-o) (Y-o)) (mul (T-o) (T-Y))) (mul (U-o) (U-Y)))
def zv : Fin 3 → V := ![T,o,Y]
def uv : Fin 3 → V := ![o,o,Y]
def vv : Fin 3 → V := ![o-X,o-U,Y-U]
def midv (i : Fin 6) := mul (zv (p i 0)-zv (p i 1)) (zv (p i 1)-zv (p i 2))
def Bv (i : Fin 6) := mul (mul (-(uv (p i 0))) (midv i)) (vv (p i 2))
def Dv (i : Fin 6) := mul (mul X (-(uv (p i 0)))) (midv i)
def dV := mul (mul (X-o) (U-o)) (o-Y)
def num := mul (mul (mul Qv X) Y) (mul (Y-T) (mul (T-o) (Y-U)))

lemma Xeq : ∀ k : Fin 6, mul Qv X k = X0 k := by decide +kernel
lemma Yeq : ∀ k : Fin 6, ((2:ℚ) • Y) k = (Y0 - (3:ℚ) • U) k := by decide +kernel
def uR : V :=
  ![0, 2, -162848/675, -833408/675, 7786496/135, 31883264/75]
lemma urep : U = uR := by apply funext; decide +kernel
def wholeA : V :=
  ![36, 396, 31104, 0, 0, 0]
lemma allA : mul X0 Y = wholeA := by apply funext; decide +kernel
def wholeB : V :=
  ![1, 6, 12868864/3375, 132281344/3375, -683081728/675, -3269066752/375]
lemma allB : mul (X-o) (Y-o) = wholeB := by apply funext; decide +kernel
def wholeC : V :=
  ![2, 2, 27629/75, 113984/75, -1284608/15, -15138816/25]
lemma allC : mul (T-o) (T-Y) = wholeC := by apply funext; decide +kernel
def wholeD : V :=
  ![2, -1, 1964312/2025, -7930048/2025, -65613824/405, -132694016/225]
lemma allD : mul (uR-o) (uR-Y) = wholeD := by apply funext; decide +kernel
def wholeBC : V :=
  ![2, 14, 39767084/5625, -50136286/5625, -1371243968/1125, -3567667712/625]
lemma allBC : mul wholeB wholeC = wholeBC := by apply funext; decide +kernel
def wholeBCD : V :=
  ![4, 26, 605840981/2025000, -199339160237/1012500, 81847606136/50625, 708385020224/28125]
lemma allBCD : mul wholeBC wholeD = wholeBCD := by apply funext; decide +kernel
def wholeR : V :=
  ![144, 2520, 4457430023/120000, 16090996771/2500, -270783338/125, -1244719520384/1875]
lemma allR : mul wholeA wholeBCD = wholeR := by apply funext; decide +kernel
lemma unitsV : ∀ k : Fin 6, mul AllV invAllV k=o k := by
  unfold AllV
  rw [show mul Qv X=X0 from funext Xeq,urep,allA,allB,allC,allD,allBC,allBCD,allR]
  decide +kernel
def midR : M :=
  ![![1, 4, 27554/75, 113984/75, -1284608/15, -15138816/25],
    ![-2, -14, -1012354/1125, -472384/1125, 40657408/225, 131203072/125],
    ![-2, -2, -27629/75, -113984/75, 1284608/15, 15138816/25],
    ![-2, -14, -1012354/1125, -472384/1125, 40657408/225, 131203072/125],
    ![-2, -2, -27629/75, -113984/75, 1284608/15, 15138816/25],
    ![1, 4, 27554/75, 113984/75, -1284608/15, -15138816/25]]
lemma maE (i : Fin 6) : midv i = midR i := by
  have h : ∀ i k : Fin 6, (midv i) k = (midR i) k := by decide +kernel
  exact funext (h i)
def preR : M :=
  ![![-1, -4, -27554/75, -113984/75, 1284608/15, 15138816/25],
    ![2, 14, 1012354/1125, 472384/1125, -40657408/225, -131203072/125],
    ![2, 2, 27629/75, 113984/75, -1284608/15, -15138816/25],
    ![2, 14, 1012354/1125, 472384/1125, -40657408/225, -131203072/125],
    ![4, 14, 158943/125, 136078/125, -6556736/25, -195503616/125],
    ![-2, -13, -112148/125, 11492/125, 4442496/25, 124056576/125]]
lemma preE (i : Fin 6) : mul (-(uv (p i 0))) (midR i) = preR i := by
  have h : ∀ i k : Fin 6, (mul (-(uv (p i 0))) (midR i)) k = (preR i) k := by decide +kernel
  exact funext (h i)
def bR : M :=
  ![![-2, -11, -233396/225, 897484/225, 7932032/45, 16636928/25],
    ![2, 10, 16752278/16875, -120035512/16875, -496038656/3375, -481531904/1875],
    ![4, 10, 375881/225, -455974/225, -14274752/45, -40452608/25],
    ![-2, -16, -117789754/16875, 37649216/16875, 4213815808/3375, 12018614272/1875],
    ![4, 6, 8771911/5000, -6055868/625, -34918784/125, -494613504/625],
    ![2, 15, 4334716/625, -3347164/625, -152405632/125, -3750792192/625]]
lemma bE (i : Fin 6) : mul (preR i) (![o-X,o-uR,Y-uR] (p i 2)) = bR i := by
  have h : ∀ i k : Fin 6, (mul (preR i) (![o-X,o-uR,Y-uR] (p i 2))) k = (bR i) k := by decide +kernel
  exact funext (h i)
def dR : M :=
  ![![-2, -9, -4857704/1125, -41969984/1125, 247390208/225, 1131855872/125],
    ![4, 30, 132975064/16875, -30563456/16875, -4823676928/3375, -13986660352/1875],
    ![4, 6, 4791164/1125, 180182144/1125, -459926528/225, -3074097152/125],
    ![4, 30, 132975064/16875, -30563456/16875, -4823676928/3375, -13986660352/1875],
    ![8, 32, 7644796/625, 94261016/625, -429953792/125, -19537201152/625],
    ![-4, -28, -4895456/625, 3404624/625, 174618112/125, 4371075072/625]]
def xdR : M :=
  ![![-2, -1, 371696/675, -81409984/675, 112027648/135, 1103183872/75],
    ![-2, -1, 371696/675, -81409984/675, 112027648/135, 1103183872/75],
    ![-2, -1, 371696/675, -81409984/675, 112027648/135, 1103183872/75],
    ![-2, -1, 371696/675, -81409984/675, 112027648/135, 1103183872/75],
    ![-4, -12, -4077248/1125, -181860608/1125, 433872896/225, 3008036864/125],
    ![-4, -12, -4077248/1125, -181860608/1125, 433872896/225, 3008036864/125]]
lemma xdE (i : Fin 6) : mul X (-(uv (p i 0))) = xdR i := by
  have h : ∀ i k : Fin 6, (mul X (-(uv (p i 0)))) k = (xdR i) k := by decide +kernel
  exact funext (h i)
lemma dE (i : Fin 6) : mul (xdR i) (midR i) = dR i := by
  have h : ∀ i k : Fin 6, (mul (xdR i) (midR i)) k = (dR i) k := by decide +kernel
  exact funext (h i)
def cyR : V :=
  ![-1, 1, -36907088/10125, -738285248/10125, 2549221376/2025, 14604713984/1125]
lemma cyE : mul (X-o) (uR-o) = cyR := by apply funext; decide +kernel
def dtR : V :=
  ![1, 4, 203737448/50625, -1541752192/50625, -5101930496/10125, -651198464/5625]
lemma dtE : mul cyR (o-Y) = dtR := by apply funext; decide +kernel
def nm2 : V :=
  ![-2, -1, -27794/45, -113984/45, 1284608/9, 5046272/5]
lemma nm2E : mul (T-o) (Y-uR) = nm2 := by apply funext; decide +kernel
def nm3 : V :=
  ![-4, -10, -375881/225, 455974/225, 14274752/45, 40452608/25]
lemma nm3E : mul (Y-T) nm2 = nm3 := by apply funext; decide +kernel
def nmR : V :=
  ![-144, -1944, -3447279/40, 1091142/5, -10815984, -339462144/5]
lemma nmE : mul wholeA nm3 = nmR := by apply funext; decide +kernel
lemma bvEq : ∀ i k : Fin 6, ((54:ℚ) • mul (Bv i) (W i)) k =
    mul num (if p i 1=0 then T else o) k := by
  have h : ∀ i k : Fin 6, ((54:ℚ) • mul (bR i) (W i)) k =
      mul nmR (if p i 1=0 then T else o) k := by decide +kernel
  intro i
  unfold num Bv vv
  rw [show mul Qv X=X0 from funext Xeq,urep,allA,nm2E,nm3E,nmE,maE,preE,bE]
  exact h i
lemma dvEq : ∀ i k : Fin 6, mul (Dv i) (q i) k =
    mul dV (if p i 0=0 then o else T) k := by
  have h : ∀ i k : Fin 6, mul (dR i) (q i) k =
      mul dtR (if p i 0=0 then o else T) k := by decide +kernel
  intro i
  unfold Dv dV
  rw [urep,cyE,dtE,maE,xdE,dE]
  exact h i

section
variable {R : Type} [CommRing R] [Algebra ℚ R] (t x y : R)
omit [Algebra ℚ R] in
lemma uPair (a b : R) : IsUnit (a*b) ↔ IsUnit a ∧ IsUnit b :=
  ⟨fun h => ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_left (mul_comm a b ▸ h : IsUnit (b*a))⟩,fun h => h.1.mul h.2⟩

lemma xyUnits (ht : t^2*P t=0) (hx : Q t*x=16128*t^2+18-9*t*P t)
    (hy : -3*t*x+16*t-2*y+4=0) :
    E t X=x ∧ E t Y=y ∧ IsUnit (Q t) ∧ IsUnit x ∧ IsUnit y ∧ IsUnit (x-1) ∧
    IsUnit (y-1) ∧ IsUnit (t-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-1) ∧ IsUnit (t*x-y) := by
  have h : IsUnit (E t AllV) := by
    apply isUnit_of_mul_isUnit_left (y := E t invAllV)
    rw [← eMul t ht,show mul AllV invAllV = o from funext unitsV,eOne]
    exact isUnit_one
  simp only [AllV,U,eMul t ht,eQ,eSub,eOne,eT,uPair] at h
  have hq := h.1.1.1
  have ex : E t X=x := by
    apply hq.mul_left_cancel
    rw [hx,←eQ,←eMul t ht,show mul Qv X=X0 from funext Xeq,eX0]
  have ey : E t Y=y := by
    have he := congrArg (E t) (show (2:ℚ) • Y=Y0-(3:ℚ) • U from funext Yeq)
    rw [eSm,eSub,eY0,eSm,U,eMul t ht,eT,ex,map_ofNat,map_ofNat] at he
    have hu : IsUnit (2:R) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ R)
    apply hu.mul_left_cancel
    linear_combination he+hy
  rw [ex,ey] at h
  exact ⟨ex,ey,hq,h.1.1.2,h.1.2,h.2.1.1.1,h.2.1.1.2,h.2.1.2.1,h.2.1.2.2,h.2.2.1,h.2.2.2⟩

def z : Fin 3 → R := ![t,1,y]
def u : Fin 3 → R := ![1,1,y]
def v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
def d := (x-1)*(t*x-1)*(1-y)
def mid (i : Fin 6) := (z t y (p i 0)-z t y (p i 1))*(z t y (p i 1)-z t y (p i 2))
def B (i : Fin 6) := -(u y (p i 0))*mid t y i*v t x y (p i 2)
def D (i : Fin 6) := x*(-(u y (p i 0)))*mid t y i

omit [Algebra ℚ R] in
lemma raw (i : Fin 6) :
    -(z t y (p i 0))*mid t y i*(z t y (p i 2)-t*x) =
      (if p i 1=0 then 1 else t)*B t x y i ∧
    t*x*(-(z t y (p i 0)))*mid t y i=t*(if p i 0=0 then t else 1)*D t x y i := by
  fin_cases i <;> constructor <;> norm_num [z,p,B,D,u,v] <;> ring

omit [Algebra ℚ R] in
lemma unitsBD (i : Fin 6) (hx : IsUnit x) (hy : IsUnit y) (hx' : IsUnit (x-1))
    (hy' : IsUnit (y-1)) (ht' : IsUnit (t-1)) (hty : IsUnit (t-y))
    (htu : IsUnit (t*x-1)) (htuy : IsUnit (t*x-y)) :
    IsUnit (B t x y i) ∧ IsUnit (D t x y i) := by
  have rev {a b : R} (h : IsUnit (a-b)) : IsUnit (b-a) := by simpa using h.neg
  have h1 := rev hx'
  have h2 := rev hy'
  have h3 := rev ht'
  have h4 := rev hty
  have h5 := rev htu
  have h6 := rev htuy
  fin_cases i <;> simp [B,D,u,v,z,p,mid,hx,hy,hy',ht',hty,h1,h2,h3,h4,h5,h6]

lemma path (ht : t^2*P t=0) (ex : E t X=x) (ey : E t Y=y) (i : Fin 6) :
    54*B t x y i*E t (W i) = Q t*x*y*(y-t)*(t-1)*(y-t*x)*(if p i 1=0 then t else 1) ∧
    D t x y i*E t (q i) = d t x y*(if p i 0=0 then 1 else t) := by
  have ez (j : Fin 3) : E t (zv j)=z t y j := by
    fin_cases j <;> simp [zv,z,eT,eOne,ey]
  have eu (j : Fin 3) : E t (uv j)=u y j := by
    fin_cases j <;> simp [uv,u,eOne,ey]
  have ev (j : Fin 3) : E t (vv j)=v t x y j := by
    fin_cases j <;> simp [vv,v,eSub,eOne,eT,U,eMul t ht,ex,ey]
  have em : E t (midv i)=mid t y i := by
    simp only [midv,eMul t ht,eSub,ez,mid]
  have eb : E t (Bv i)=B t x y i := by
    simp only [Bv,eMul t ht,eNeg,eu,em,ev,B]
  have ed : E t (Dv i)=D t x y i := by
    simp only [Dv,eMul t ht,eNeg,eu,em,ex,D]
  have hb := congrArg (E t) (show (54:ℚ) • mul (Bv i) (W i) =
      mul num (if p i 1=0 then T else o) from funext (bvEq i))
  have hd := congrArg (E t) (show mul (Dv i) (q i) =
      mul dV (if p i 0=0 then o else T) from funext (dvEq i))
  simp only [eSm,map_ofNat,num,dV,U,eMul t ht,eb,ed,eQ,eSub,eT,eOne,ex,ey,apply_ite (E t)] at hb hd
  constructor
  · rw [mul_assoc,hb]
    ring
  · exact hd
end


lemma a0 : recov A 0 = 1/2 := by rw [(invAll A).2.2.1]; decide +kernel
lemma a1 : recov A 1 = -9 := by rw [(invAll A).2.2.2]; decide +kernel
lemma pin : mass A = ![1,-1/2,0,0,0,0] := by
  funext i
  rw [massRow,a0]
  fin_cases i <;> decide +kernel
lemma p0 : mul (recov A) (recov A) 0=1/4 := by
  rw [(jet _ _).1,a0]
  norm_num
lemma p1 : mul (recov A) (recov A) 1= -9 := by
  rw [(jet _ _).2,a0,a1]
  norm_num
lemma p2 : dot (kb A) (mass A)= -1 := by
  rw [(product A A).2.1,a0]
  norm_num
lemma pA : recov A=![1/2,-9,5554317584/15351525,-21728141888/3070305,-189443319808/15351525,144423927808/243675] := by
  apply funext
  decide +kernel
lemma nobs : obs n = ![-4/51,4/51,0,-4/51,0,4/51] := by apply funext; decide +kernel
lemma n2 : mul n n=0 := by apply funext; decide +kernel
lemma ns : S n=0 := by apply funext; decide +kernel
lemma v0 : (fun i => q i 0) = ![-1/2,1/4,0,0,0,0] := by apply funext; decide +kernel
lemma v1 : (fun i => q i 1) = ![1/4,-7/8,1/4,1/4,1/8,-1/4] := by apply funext; decide +kernel



end K40
open K40
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 15000 in
theorem Conway.Proofs.ramifiedMixedInverse : Conway.Targets.ramifiedMixedInverse := by
  unfold Conway.Targets.ramifiedMixedInverse
  refine ⟨K40.S,K40.mul,K40.W,K40.C,K40.read,K40.obs,K40.A,K40.dot,K40.p,K40.K,K40.kb,K40.n,K40.q,K40.recov,K40.mass,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ?_,invAll,product,v0,v1,ns,n2,nobs,nil,pA,pin,p0,p1,p2⟩
  · intro R _ _ t x y
    refine ⟨?_,?_,?_⟩
    · ring
    · exact raw t x y
    · intro ht hx hy
      obtain ⟨ex,ey,hq,xu,yu,x1,y1,t1,ty,u1,uy⟩ := xyUnits t x y ht hx hy
      have yy : IsUnit (1-y) := by simpa using y1.neg
      refine ⟨eMul t ht,hq,(x1.mul u1).mul yy,eC t,?_⟩
      intro i
      have pair := unitsBD t x y i xu yu x1 y1 t1 ty u1 uy
      exact ⟨pair.1,pair.2,path t x y ht ex ey i⟩
