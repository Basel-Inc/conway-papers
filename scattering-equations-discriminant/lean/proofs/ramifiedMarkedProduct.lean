import Mathlib
import ConwayLane.DoubleCopy.Lemmas
set_option linter.all false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option Elab.async false

private theorem table41 (R : Type) [CommRing R] (t x y : R) :
let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
let L : Fin 3 → Fin 5 := ![1,3,4]
let bpath := fun i => ![(0:Fin 5),L (p i 0),L (p i 1),L (p i 2),2]
let cpath := fun i => ![(2:Fin 5),0,L (p i 0),L (p i 1),L (p i 2)]
let S : Fin 10 → Finset (Fin 4) :=
    ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
let E : Fin 5 → Fin 5 → Fin 10 :=
    ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
let z : Fin 3 → R := ![t,1,y]
let u : Fin 3 → R := ![1,1,y]
let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
let d := (x-1)*(t*x-1)*(1-y)
let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
let B := fun i => -(u (p i 0))*mid i*v (p i 2)
let D := fun i => x*(-(u (p i 0)))*mid i
let row := fun (σ : Fin 5 → Fin 5) (i : Fin 4) => E (σ i.castSucc) (σ i.succ)
let cnt := fun σ => ∑ i : Fin 4, if S (row σ i) ⊆ S 4 then 0 else (1 : ℕ)
let h : Fin 10 → R := ![1,x-1,1-t*x,y-1,x,1-t,y-t*x,1,y-t,y]
let val := fun (σ : Fin 5 → Fin 5) => ∏ i : Fin 4, (if σ i.castSucc < σ i.succ then (1:R) else -1)*h (row σ i)
∀ i : Fin 6,
  Function.Bijective (bpath i) ∧ Function.Bijective (cpath i) ∧
  (cnt (bpath i)-2 = if p i 1=0 then 2 else 1) ∧
  (cnt (cpath i)-2 = if p i 0=0 then 0 else 1) ∧
  val (bpath i)=B i ∧ val (cpath i)=D i := by
  intro p L bpath cpath S E z u v d mid B D row cnt h val i
  have perm : ∀ i, Function.Bijective (bpath i) ∧ Function.Bijective (cpath i) := by
    unfold bpath cpath p L
    intro j
    fin_cases j <;> simp only [← Finite.injective_iff_bijective]
    all_goals unfold Function.Injective; decide
  have count : ∀ i, (cnt (bpath i)-2 = if p i 1=0 then 2 else 1) ∧
      (cnt (cpath i)-2 = if p i 0=0 then 0 else 1) := by
    unfold cnt row E S bpath cpath p L
    simp only [Fin.sum_univ_succ]
    intro j
    fin_cases j <;> decide
  refine ⟨(perm i).1,(perm i).2,(count i).1,(count i).2,?_⟩
  fin_cases i <;> constructor <;>
    norm_num [val,row,h,E,bpath,cpath,L,p,B,D,u,v,mid,z,Fin.prod_univ_succ] <;> ring

private theorem linkWords41 (R : Type) [CommRing R] [Algebra ℚ R] (t x y κ : R)
    (word : Equiv.Perm (Fin 5) → R) (W q : Fin 6 → R) :
let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
let L : Fin 3 → Fin 5 := ![1,3,4]
let bpath := fun i => ![(0:Fin 5),L (p i 0),L (p i 1),L (p i 2),2]
let cpath := fun i => ![(2:Fin 5),0,L (p i 0),L (p i 1),L (p i 2)]

let S : Fin 10 → Finset (Fin 4) :=
    ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
let E : Fin 5 → Fin 5 → Fin 10 :=
    ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
let z : Fin 3 → R := ![t,1,y]
let u : Fin 3 → R := ![1,1,y]
let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
let d := (x-1)*(t*x-1)*(1-y)
let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
let B := fun i => -(u (p i 0))*mid i*v (p i 2)
let D := fun i => x*(-(u (p i 0)))*mid i

let Q := 4320*t^2+72*t+9
(∀ σ : Equiv.Perm (Fin 5),
      let r := fun i : Fin 4 => E (σ i.castSucc) (σ i.succ)
      let m := ∑ i : Fin 4, if S (r i) ⊆ S 4 then 0 else (1 : ℕ)
      let d : Fin 10 → R := ![1,x-1,1-t*x,y-1,x,1-t,y-t*x,1,y-t,y]
      let b := ∏ i : Fin 4, (if σ i.castSucc < σ i.succ then (1:R) else -1)*d (r i)
      2 ≤ m ∧ IsUnit b ∧ b * word σ =
        (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * (t^(m-2)*(x-1)*(1-t*x)*(y-1))) →
54*d*κ=Q*x*y*(y-t)*(t-1)*(y-t*x) →
(∀ i : Fin 6, IsUnit (B i) ∧ IsUnit (D i) ∧
  54*B i*W i=Q*x*y*(y-t)*(t-1)*(y-t*x)*(if p i 1=0 then t else 1) ∧
  D i*q i=d*(if p i 0=0 then 1 else t)) →
∀ i : Fin 6,
  IsUnit (B i) ∧ IsUnit (D i) ∧
  B i*W i=κ*d*(if p i 1=0 then t else 1) ∧ D i*q i=d*(if p i 0=0 then 1 else t) ∧
  ∃ σ τ : Equiv.Perm (Fin 5), (σ : Fin 5 → Fin 5)=bpath i ∧ (τ : Fin 5 → Fin 5)=cpath i ∧
    κ * word σ=(↑(↑(Equiv.Perm.sign σ) : ℤ) : R)*t*W i ∧
    word τ=(↑(↑(Equiv.Perm.sign τ) : ℤ) : R)*q i := by
  intro p L bpath cpath S E z u v d mid B D Q hw hk hp i
  let row := fun (σ : Fin 5 → Fin 5) (i : Fin 4) => E (σ i.castSucc) (σ i.succ)
  let cnt := fun σ => ∑ i : Fin 4, if S (row σ i) ⊆ S 4 then 0 else (1 : ℕ)
  let h : Fin 10 → R := ![1,x-1,1-t*x,y-1,x,1-t,y-t*x,1,y-t,y]
  let val := fun (σ : Fin 5 → Fin 5) => ∏ i : Fin 4, (if σ i.castSucc < σ i.succ then (1:R) else -1)*h (row σ i)
  
  obtain ⟨ub,ud,hb,hd⟩ := hp i
  have hb' : B i*W i=κ*d*(if p i 1=0 then t else 1) := by
    have unit : IsUnit (54:R) := by
      have pos (k : ℕ) (hk : k ≠ 0) : IsUnit (k : R) := by
        have h : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
        simpa using h.map (algebraMap ℚ R)
      exact pos 54 (by decide)
    apply unit.mul_left_cancel
    rw [← mul_assoc 54, hb, ← hk]
    ring
  obtain ⟨pb,pc,cb,cc,vb,vc⟩ := table41 R t x y i
  let σ := Equiv.ofBijective (bpath i) pb
  let τ := Equiv.ofBijective (cpath i) pc
  have rw1 : val (bpath i)*word σ=(↑(↑(Equiv.Perm.sign σ) : ℤ) : R)*
      (t^(cnt (bpath i)-2)*(x-1)*(1-t*x)*(y-1)) := (hw σ).2.2
  have rw2 : val (cpath i)*word τ=(↑(↑(Equiv.Perm.sign τ) : ℤ) : R)*
      (t^(cnt (cpath i)-2)*(x-1)*(1-t*x)*(y-1)) := (hw τ).2.2
  change val (bpath i)=B i at vb
  change val (cpath i)=D i at vc
  change cnt (bpath i)-2 = if p i 1=0 then 2 else 1 at cb
  change cnt (cpath i)-2 = if p i 0=0 then 0 else 1 at cc
  rw [cb,vb] at rw1
  rw [cc,vc] at rw2
  refine ⟨ub,ud,hb',hd,σ,τ,rfl,rfl,?_,?_⟩
  · apply ub.mul_left_cancel
    rw [show B i*(κ*word σ)=κ*(B i*word σ) by ring, rw1, mul_left_comm (B i), hb']
    unfold d
    by_cases h : p i 1=0 <;> simp only [h,if_true,if_false] <;> ring
  · apply ud.mul_left_cancel
    rw [rw2, mul_left_comm (D i), hd]
    unfold d
    by_cases h : p i 0=0 <;> simp only [h,if_true,if_false] <;> ring

private theorem geometry41 : Conway.Targets.sixPointIntervalChart →
    Conway.Targets.sixPointRamifiedTrace → Conway.Targets.ramifiedFaceAdjoint →
let V := Fin 6 → ℚ
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
∀ W q : Fin 6 → V,
(∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
    let l := algebraMap ℚ R
    let E := fun g : V => l (g 0)+l (g 1)*t+l (g 2)*t^2+l (g 3)*t^3+l (g 4)*t^4+l (g 5)*t^5
    let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := 4320*t^2+72*t+9
    let z : Fin 3 → R := ![t,1,y]
    let u : Fin 3 → R := ![1,1,y]
    let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
    let d := (x-1)*(t*x-1)*(1-y)
    let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
    let B := fun i => -(u (p i 0))*mid i*v (p i 2)
    let D := fun i => x*(-(u (p i 0)))*mid i
    (0-t)*(t-t*x)*(t*x-1)*(1-y)=t^2*d ∧
    (∀ i : Fin 6,
      -(z (p i 0))*mid i*(z (p i 2)-t*x)=(if p i 1=0 then 1 else t)*B i ∧
      t*x*(-(z (p i 0)))*mid i=t*(if p i 0=0 then t else 1)*D i) ∧
    (t^2*P=0 → Q*x=16128*t^2+18-9*t*P → -3*t*x+16*t-2*y+4=0 →
      (∀ g h : V, E (mul g h)=E g*E h) ∧
      IsUnit Q ∧ IsUnit d ∧ E C= -4*t*P ∧
      ∀ i : Fin 6, IsUnit (B i) ∧ IsUnit (D i) ∧
        54*B i*E (W i)=Q*x*y*(y-t)*(t-1)*(y-t*x)*(if p i 1=0 then t else 1) ∧
        D i*E (q i)=d*(if p i 0=0 then 1 else t))) →
∀ (R : Type) [CommRing R] [Algebra ℚ R],
  let S : Fin 10 → Finset (Fin 4) :=
    ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
  let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
  let split := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
  let N := fun C : Fin 10 → Fin 4 → R =>
    (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
    (∀ a b c : Fin 10, split a b c →
       C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
  let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
  let U := fun t x y : R => IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧
    IsUnit (y-1) ∧ IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y
  let G := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
    let w := fun a : Fin 10 => if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
    ∀ (a : Fin 10) (i : Fin 4), (∑ j ∈ S a, w a j) * C a i = if i ∈ S a then w a i else 0
  let J := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
    C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
  let E : Fin 5 → Fin 5 → Fin 10 :=
    ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
  let word := fun (C : Fin 10 → Fin 4 → R) (σ : Equiv.Perm (Fin 5)) =>
    (Matrix.of (fun i : Fin 4 => C (E (σ i.castSucc) (σ i.succ)))).det
  let P := fun t : R => (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let Q := fun t : R => 4320*t^2+72*t+9
  let H := fun t x y : R => -3*t*x+16*t-2*y+4
  let l := algebraMap ℚ R
  let eval := fun (t : R) (g : Fin 6 → ℚ) => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  let L : Fin 3 → Fin 5 := ![1,3,4]
  let bpath := fun i => ![(0:Fin 5),L (p i 0),L (p i 1),L (p i 2),2]
  let cpath := fun i => ![(2:Fin 5),0,L (p i 0),L (p i 1),L (p i 2)]
  let pts := fun t x y : R => U t x y ∧
    ∃! c : Fin 10 → Fin 4 → R, N c ∧ θ c=0 ∧ J c t x y
  (∀ t : R, t^2*P t=0 ↔ ∃! a : R × R, pts t a.1 a.2) ∧
  (∀ t x y : R, pts t x y ↔ t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ H t x y=0) ∧
  ∀ c : Fin 10 → Fin 4 → R, N c → θ c=0 →
  ∃ t x y : R, J c t x y ∧ (∀ t' x' y', J c t' x' y' → t'=t ∧ x'=x ∧ y'=y) ∧
    U t x y ∧ G c t x y ∧ (c 9 0 ∣ t ∧ t ∣ c 9 0) ∧ pts t x y ∧
    let z : Fin 3 → R := ![t,1,y]
    let u : Fin 3 → R := ![1,1,y]
    let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
    let d := (x-1)*(t*x-1)*(1-y)
    let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
    let B := fun i => -(u (p i 0))*mid i*v (p i 2)
    let D := fun i => x*(-(u (p i 0)))*mid i
    let num := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y)+x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
    IsUnit (Q t) ∧ IsUnit d ∧ eval t C= -4*t*P t ∧
    (∀ g h : V, eval t (mul g h)=eval t g*eval t h) ∧
    ∃ κ h : R, IsUnit κ ∧ 54*d*κ=Q t*x*y*(y-t)*(t-1)*(y-t*x) ∧
      2*(t-1)*(t-y)*(t*x-1)*(t*x-y)*h=num ∧ 2*h= -3*t*P t ∧ κ*(-h)=eval t C ∧
      (t^2=0 → x=2+t ∧ y=2+5*t ∧ 3*κ= -8-76*t ∧ 4*h=51*t*x) ∧
      ∀ i : Fin 6,
        IsUnit (B i) ∧ IsUnit (D i) ∧
        B i*eval t (W i)=κ*d*(if p i 1=0 then t else 1) ∧ D i*eval t (q i)=d*(if p i 0=0 then 1 else t) ∧
        ∃ σ τ : Equiv.Perm (Fin 5), (σ : Fin 5 → Fin 5)=bpath i ∧ (τ : Fin 5 → Fin 5)=cpath i ∧
          κ * word c σ=(↑(↑(Equiv.Perm.sign σ) : ℤ) : R)*t*eval t (W i) ∧
          word c τ=(↑(↑(Equiv.Perm.sign τ) : ℤ) : R)*eval t (q i) := by
  intro orbit trace face V S mul C p W q paths R _ _ iv s split N θ U G J E word P Q H l ev L bpath cpath pts
  have o := orbit R
  have cmp (t x y : R) : pts t x y ↔ t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ H t x y=0 :=
    (o.2.2.2.2.2.2.1 t x y).symm.trans (trace.1 R t x y).2.2.1
  refine ⟨?_,cmp,?_⟩
  · intro t
    refine ((face.2.2 R).1 t).trans ?_
    apply existsUnique_congr
    intro a
    refine Iff.trans ?_ (o.2.2.2.2.2.2.1 t a.1 a.2)
    constructor
    · rintro ⟨e,h⟩
      exact ⟨congrFun e 0,congrFun e 1,congrFun e 2,h⟩
    · rintro ⟨e,f,g,h⟩
      refine ⟨?_,h⟩
      funext i
      fin_cases i
      · exact e
      · exact f
      · exact g
  intro c nc tc
  obtain ⟨t,x,y,jc,uc,gc,zc,un⟩ := o.2.2.2.2.2.1 c nc tc
  have pc : pts t x y := (o.2.2.2.2.2.2.1 t x y).mp zc
  have dv : c 9 0 ∣ t ∧ t ∣ c 9 0 := by
    have tm := jc.2.2
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (show IsUnit y from uc.2.2.2.2.2.2.2)
    exact ⟨⟨y,tm.trans (mul_comm _ _)⟩,⟨a,by rw [tm,mul_right_comm,ha,one_mul]⟩⟩
  obtain ⟨ht,hx,hy⟩ := (cmp t x y).mp pc
  have hn : Q t*x-16128*t^2-18+9*t*P t=0 := by rw [hx]; ring
  have fc := ((face.2.2 R).2 t x y 0 0 0).2.2.2.2 ht hn hy
  obtain ⟨κ,h,hκ,hk,_,hnm,hs,he,hjet,hv⟩ := fc.2.2.2.1
  have inv := (paths R t x y).2.2 ht hx hy
  refine ⟨t,x,y,jc,un,uc,gc,dv,pc,?_⟩
  intro z u v d mid B D num
  refine ⟨inv.2.1,inv.2.2.1,inv.2.2.2.1,inv.1,κ,h,hκ,hk,hnm,hs,he,?_,?_⟩
  · intro h2
    exact ⟨(fc.2.2.2.2 h2).1,(fc.2.2.2.2 h2).2,hjet h2,(hv h2).1⟩
  exact linkWords41 R t x y κ (word c) (fun i => ev t (W i)) (fun i => ev t (q i))
    (o.2.2.1 c t x y uc gc).2.2 hk inv.2.2.2.2

private theorem physical41 : Conway.Targets.orderedPhysicalSixCuts →
let A : Fin 6 → ℚ := ![6487/5130,-176207/119700,45169/6463800,1413107/2154600,35263/3471300,-73681/115710]
let l : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
let r : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
let k : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
let ar := fun i => (l i,(1:ℚ))
let br := fun i => (k i*r i,k i)
let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
  [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
let cuts := fun w : List (Fin 6) =>
  ((List.range 6).flatMap fun j =>
    let h := w.drop j ++ w.take j
    [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
    (uv.1.filter neg).length == 1
let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
let row := fun (a b : Fin 6 → ℚ × ℚ) (η : ℚ × ℚ) (c : ℚ) (w : List (Fin 6)) =>
  let terms := (cuts w).map fun uv =>
    let I := uv.1
    let J := uv.2
    let col := fun (e : ℚ × ℚ) =>
      (I.map fun i => ((a i).1*((b i).1*e.1+(b i).2*e.2),
        (a i).2*((b i).1*e.1+(b i).2*e.2))).sum
    let v := col η
    let s := det (col (1,0)) (col (0,1))
    let cyc := fun L : List (Fin 6) =>
      let z := L.map a
      (List.zipWith det (v::z) (z++[v])).prod
    let num := det (a ((I.filter neg).getD 0 0)) v *
      det (a ((J.filter neg).getD 0 0)) (a ((J.filter neg).getD 1 0))
    let den := s*cyc I*cyc J
    ((J.filter neg).length == 2 && den != 0, num^4 / den)
  (terms.all Prod.fst,c*(terms.map Prod.snd).sum)
let b := fun p q : (ℚ × ℚ) × ℚ × ℚ => det p.1 q.1*det p.2 q.2
let pf := fun (z : ℚ) (p q r e f g h : (ℚ × ℚ) × ℚ × ℚ) =>
  let A := -b e q-b e r/z
  let B := -b e f
  let C := -b e r/z
  let D := -b e g/z
  let E := b f p
  let F := b p r/z
  let G := b g p/z
  let H := b f r/(1-z)
  let I := b f g/(1-z)
  let J := b g p/z+b g q/(z-1)
  (z-1)*(b h e*(E*J-F*I+G*H)-(b h q+b h r)*(B*J-C*I+D*H)+
    b h f*(A*J-C*G+D*F)-b h r*(A*I-B*G+D*E)+b h g*(A*H-B*F+C*E))
let a := ar
let c := br
let w : ℚ × ℚ := (-1,1)
let P : (ℚ × ℚ) × ℚ × ℚ := ((1,0),1,0)
let M : (ℚ × ℚ) × ℚ × ℚ := ((1,0),-(1:ℚ),-(0:ℚ))
let T : (ℚ × ℚ) × ℚ × ℚ := ((1,0),(-1)*1,(-1)*0)
let p := fun i => (a i,c i)
let minus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
  (q.1,1*w.1/det q.2 w,1*w.2/det q.2 w)
let plus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
  ((w.1/det w q.1,w.2/det w q.1),q.2)
let L := fun e => pf 2 (p 0) (p 1) (p 2) (minus (p 0)) (minus (p 1)) (plus (p 2)) e
let R := fun e => pf 2 P (p 3) (p 4) e (minus (p 3)) (plus (p 4)) (plus (p 5))
let X := -b (p 0) (p 2)/2^2-b (p 1) (p 2)/(2-1)^2
let Y := -b P (p 4)/2^2-b (p 3) (p 4)/(2-1)^2
let out := fun η => words.map (row a c η (-1/2))
let guard := fun q : (ℚ × ℚ) × ℚ × ℚ =>
  det q.2 w * det w q.1 != 0 && b (plus q) q == 0 && b (minus q) q == 0
let mass := fun q : (ℚ × ℚ) × ℚ × ℚ => (q.1.1*q.2.1,q.1.1*q.2.2,q.1.2*q.2.1,q.1.2*q.2.2)
let pair := fun i j => b (p i) (p j)
let hard : List (Fin 6) := [0,1,2,3,4]
let isolated := hard.all fun i =>
  ((hard ++ [5]).all fun j => i == j || pair i j != 0) &&
  (hard.all fun j => (hard ++ [5]).all fun h =>
    !(i == 0 && i < j && j < h) ||
      ((pair i j+pair i h+pair j h == 0) == (j == 1 && h == 2)))
let U := (1/2)*L (plus T)
let V₀ := (1/2)*R (minus P)
words.map (fun w => (cuts w).length) = [6,8,6,8,8,8] ∧
out (2,13)=List.ofFn (fun i => (true,A i)) ∧ out (5,19)=List.ofFn (fun i => (true,A i)) ∧
b (plus T) (minus P) = -1 ∧ b (minus T) (plus P)= -1 ∧
b (plus T) (plus P)=0 ∧ b (minus T) (minus P)=0 ∧
L (minus T)=0 ∧ R (plus P)=0 ∧
X=1/4 ∧ Y= -1 ∧ U=1/8 ∧ V₀= -2 ∧
isolated = true ∧
(mass (p 0)+mass (p 1)+mass (p 2) == mass P) = true ∧
(mass (p 3)+mass (p 4)+mass (p 5) == mass M) = true ∧
[p 0,p 1,p 2,p 3,p 4,p 5,P,M,T].all guard = true ∧
M=T ∧ (2:ℚ) / b (plus T) (minus P) = -2 ∧
(2:ℚ) / b (minus T) (plus P) = -2 ∧
(∀ i : Fin 10,
    let l₀ : Fin 10 → Fin 6 := ![0,1,2,3,0,1,2,0,1,0]
    let r₀ : Fin 10 → Fin 6 := ![1,2,3,4,2,3,4,3,4,4]
    2*pair (l₀ i) (r₀ i) = ![-1,-1,8,4,2,-36,-15,32,70,-63] i) ∧
(∀ i : Fin 6,
    let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
    let lab : Fin 3 → Fin 6 := ![1,3,4]
    words.getD i.val [] = [0,lab (perm i 0),lab (perm i 1),lab (perm i 2),2,5]) := by
  intro h
  unfold Conway.Targets.orderedPhysicalSixCuts at h
  intro A l r k ar br words neg cuts det row b pf a c w P M T p minus plus L R X Y out guard mass pair hard isolated U V₀
  have cv (a b : ℚ) (h : (a == b) = true) : a = b := eq_of_beq h
  have scale : (-1/(1/2)) * (-(-1)*(1/2)) * (1/2) = (-1/2 : ℚ) := by norm_num
  have ht := h.2.2
  have val := ht.1
  have e1 := ht.2.2.2.2.2.2.1
  have e2 := ht.2.2.2.2.2.2.2.1
  refine ⟨h.1,?_,?_,?_⟩
  · unfold out; rw [← scale]; exact e1
  · unfold out; rw [← scale]; exact e2
  simp only [Bool.and_eq_true] at val
  refine ⟨cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.1.2,
    cv _ _ val.1.1.1.1.1.1.1.2,
    ht.2.1,val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [M,T]
  · exact (congrArg (fun v : ℚ => 2/v) (cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)).trans (by norm_num)
  · exact (congrArg (fun v : ℚ => 2/v) (cv _ _ val.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)).trans (by norm_num)
  · intro i ll rr
    fin_cases i <;> norm_num [pair,b,det,p,a,c,ar,br,l,r,k,ll,rr]
  · intro i perm lab
    fin_cases i <;> rfl

private theorem regular41 : Conway.Targets.sixPointRamifiedTrace →
    Conway.Targets.ramifiedFaceAdjoint →
let V := Fin 6 → ℚ
let S := fun v : Fin 6 → ℚ =>
  ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
    v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
let mul := fun u v : Fin 6 → ℚ =>
  u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
  u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
(let X : Polynomial ℚ := Polynomial.X
let F := X^2*((8*X+1)*(16*X-1)*(8064*X^2+184*X+17))
let t := AdjoinRoot.root F
let l := algebraMap ℚ (AdjoinRoot F)
let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
  l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
let Q := 4320*t^2+72*t+9
Function.Bijective E ∧ t^2*P=0 ∧ (∀ g h : V, E (mul g h) = E g * E h) ∧
∃ (x y : AdjoinRoot F) (k h : V),
  Q*x=16128*t^2+18-9*t*P ∧ -3*t*x+16*t-2*y+4=0 ∧
  54*((x-1)*(t*x-1)*(1-y))*E k=Q*x*y*(y-t)*(t-1)*(y-t*x) ∧
  2*E h=3*t*P ∧ Function.Bijective (mul k) ∧ mul k h=C ∧
  ∀ g : V, (mul (mul g h) k) 5 / 1032192 = (mul g C) 5 / 1032192) := by
  intro tr face V S mul C X F t l E P Q
  have bij : Function.Bijective E := face.2.1.1
  have root : t^2*P=0 := face.2.1.2.1
  have hom : ∀ g h : V, E (mul g h) = E g * E h := face.2.1.2.2
  obtain ⟨⟨x,y⟩,⟨e,r⟩,_⟩ := ((face.2.2 (AdjoinRoot F)).1 t).mp root
  have n := ((tr.1 (AdjoinRoot F) t x y).2.2.1.mp
    ⟨congrFun e 0, congrFun e 1, congrFun e 2,r⟩).2
  have hx : Q*x=16128*t^2+18-9*t*P := n.1
  have hn : Q*x-16128*t^2-18+9*t*P=0 := by rw [hx]; ring
  have fc := ((face.2.2 (AdjoinRoot F)).2 t x y 0 0 0).2.2.2.2 root hn n.2
  obtain ⟨κ,h,uk,hk,_,_,hh,hc,_⟩ := fc.2.2.2.1
  obtain ⟨a,ha⟩ := bij.2 κ
  obtain ⟨b,hb⟩ := bij.2 (-h)
  have cc : mul a b=C := bij.1 (by rw [hom,ha,hb]; exact hc)
  refine ⟨bij,root,hom,x,y,a,b,hx,n.2,?_,?_,⟨?_,?_⟩,cc,?_⟩
  · rw [ha]
    exact hk
  · change 2*h = -3*t*P at hh
    rw [hb]
    linear_combination -hh
  · intro g j eq
    apply bij.1
    have v := congrArg E eq
    rw [hom,hom,ha] at v
    exact uk.mul_left_cancel v
  · intro g
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp uk
    obtain ⟨j,hj⟩ := bij.2 (u*E g)
    exact ⟨j,bij.1 (by rw [hom,ha,hj,← mul_assoc,hu,one_mul])⟩
  · intro g
    have v : mul (mul g b) a = mul g C := by
      apply bij.1
      rw [← cc,hom,hom,hom,hom]
      ring
    rw [v]

private theorem core41 (reg : ((Fin 6 → ℚ) → (Fin 6 → ℚ) → (Fin 6 → ℚ)) → (Fin 6 → ℚ) → Prop)
    (regok :
        let S := fun v : Fin 6 → ℚ =>
          ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
            v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
        let mul := fun u v : Fin 6 → ℚ =>
          u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
          u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
        let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
        reg mul C)
    (A : Fin 6 → ℚ) (X Y U V₀ : ℚ) (ha : A=![6487/5130,-176207/119700,45169/6463800,1413107/2154600,35263/3471300,-73681/115710])
    (hx : X=1/4) (hy : Y= -1) (hu : U=1/8) (hv : V₀= -2) :
    Conway.Targets.sixPointIntervalChart → Conway.Targets.ramifiedMixedInverse →
    Conway.Targets.ramifiedFaceAdjoint → Conway.Targets.sixPointRamifiedTrace →
let V := Fin 6 → ℚ
∃ (S : V → V) (mul : V → V → V) (W : Fin 6 → V) (C : V) (read : V → V → ℚ) (obs : V → V) (dot : V → V → ℚ) (p : Fin 6 → Fin 3 → Fin 3) (K : Fin 6 → V) (kb : V → V) (n : V) (q : Fin 6 → V) (recov : V → V) (mass : V → V),
  S = (fun v : Fin 6 → ℚ =>
      ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
        v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]) ∧
  mul = (fun u v : Fin 6 → ℚ =>
      u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
      u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))) ∧
  C = (![0, 68, 192, 17664, -352256, -4128768]) ∧
  read = (fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192) ∧
  obs = (fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)) ∧
  dot = (fun (u v : V) => u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4+u 5*v 5) ∧
  p = (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]) ∧
  K = (let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
    let l : Fin 3 → ℚ := ![1,4,7/2]
    let r : Fin 3 → ℚ := ![1,4,9/2]
    let w : Fin 3 → ℚ := ![-1,2,-4]
    let a := fun i => (1/2:ℚ)*w i*l i*r i
    let s := fun j u v => if pos j u < pos j v then w u*w v*(l u-l v)*(r u-r v) else 0
    fun (i j : Fin 6) =>
      -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
      (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))) ∧
  kb = (fun (b : V) (i : Fin 6) => dot (K i) b) ∧
  n = (![0,1,48/17,4416/17,-88064/17,-1032192/17]) ∧
  recov = (fun (b : V) (j : Fin 6) => dot (fun i => q i j) (kb b)) ∧
  mass = (fun (b : V) (i : Fin 6) => read (mul (q i) (recov b)) C) ∧
(∀ (R : Type) [CommRing R] [Algebra ℚ R],
  let S : Fin 10 → Finset (Fin 4) :=
    ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
  let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
  let split := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
  let N := fun C : Fin 10 → Fin 4 → R =>
    (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
    (∀ a b c : Fin 10, split a b c →
       C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
  let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
  let U := fun t x y : R => IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧
    IsUnit (y-1) ∧ IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y
  let G := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
    let w := fun a : Fin 10 => if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
    ∀ (a : Fin 10) (i : Fin 4), (∑ j ∈ S a, w a j) * C a i = if i ∈ S a then w a i else 0
  let J := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
    C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
  let E : Fin 5 → Fin 5 → Fin 10 :=
    ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
  let word := fun (C : Fin 10 → Fin 4 → R) (σ : Equiv.Perm (Fin 5)) =>
    (Matrix.of (fun i : Fin 4 => C (E (σ i.castSucc) (σ i.succ)))).det
  let P := fun t : R => (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let Q := fun t : R => 4320*t^2+72*t+9
  let H := fun t x y : R => -3*t*x+16*t-2*y+4
  let l := algebraMap ℚ R
  let eval := fun (t : R) (g : Fin 6 → ℚ) => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  let L : Fin 3 → Fin 5 := ![1,3,4]
  let bpath := fun i => ![(0:Fin 5),L (p i 0),L (p i 1),L (p i 2),2]
  let cpath := fun i => ![(2:Fin 5),0,L (p i 0),L (p i 1),L (p i 2)]
  let pts := fun t x y : R => U t x y ∧
    ∃! c : Fin 10 → Fin 4 → R, N c ∧ θ c=0 ∧ J c t x y
  (∀ t : R, t^2*P t=0 ↔ ∃! a : R × R, pts t a.1 a.2) ∧
  (∀ t x y : R, pts t x y ↔ t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ H t x y=0) ∧
  ∀ c : Fin 10 → Fin 4 → R, N c → θ c=0 →
  ∃ t x y : R, J c t x y ∧ (∀ t' x' y', J c t' x' y' → t'=t ∧ x'=x ∧ y'=y) ∧
    U t x y ∧ G c t x y ∧ (c 9 0 ∣ t ∧ t ∣ c 9 0) ∧ pts t x y ∧
    let z : Fin 3 → R := ![t,1,y]
    let u : Fin 3 → R := ![1,1,y]
    let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
    let d := (x-1)*(t*x-1)*(1-y)
    let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
    let B := fun i => -(u (p i 0))*mid i*v (p i 2)
    let D := fun i => x*(-(u (p i 0)))*mid i
    let num := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y)+x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
    IsUnit (Q t) ∧ IsUnit d ∧ eval t C= -4*t*P t ∧
    (∀ g h : V, eval t (mul g h)=eval t g*eval t h) ∧
    ∃ κ h : R, IsUnit κ ∧ 54*d*κ=Q t*x*y*(y-t)*(t-1)*(y-t*x) ∧
      2*(t-1)*(t-y)*(t*x-1)*(t*x-y)*h=num ∧ 2*h= -3*t*P t ∧ κ*(-h)=eval t C ∧
      (t^2=0 → x=2+t ∧ y=2+5*t ∧ 3*κ= -8-76*t ∧ 4*h=51*t*x) ∧
      ∀ i : Fin 6,
        IsUnit (B i) ∧ IsUnit (D i) ∧
        B i*eval t (W i)=κ*d*(if p i 1=0 then t else 1) ∧ D i*eval t (q i)=d*(if p i 0=0 then 1 else t) ∧
        ∃ σ τ : Equiv.Perm (Fin 5), (σ : Fin 5 → Fin 5)=bpath i ∧ (τ : Fin 5 → Fin 5)=cpath i ∧
          κ * word c σ=(↑(↑(Equiv.Perm.sign σ) : ℤ) : R)*t*eval t (W i) ∧
          word c τ=(↑(↑(Equiv.Perm.sign τ) : ℤ) : R)*eval t (q i)) ∧
C ≠ 0 ∧ mul C C=0 ∧
(∀ g : V, (S g=0 ↔ ∃ c : ℚ, g=c • C) ∧ ((∃ u : V, S u=g) ↔ g 0=0) ∧ mul C g=g 0 • C) ∧
(∃ D : Fin 6 → V, ∀ g : V, (fun i => read g (D i)) = g) ∧
reg mul C ∧

(∀ b : V, obs (recov b)=b ∧ recov (obs b)=b ∧
    recov b 0 = dot ![15/8,7/4,-15,55,-63/4,441/8] b ∧
    recov b 1 = dot ![165/8,14,510,20,-1197/2,315/8] b) ∧
  (∀ b c : V,
    let g := recov b
    let h := recov c
    read (mul g h) C = dot (kb b) (mass c) ∧
    dot (kb b) (mass c) = -4*g 0*h 0 ∧
    mul g h 0=g 0*h 0 ∧ mul g h 1=g 0*h 1+g 1*h 0) ∧
  (fun i => q i 0) = ![-1/2,1/4,0,0,0,0] ∧
  (fun i => q i 1) = ![1/4,-7/8,1/4,1/4,1/8,-1/4] ∧
  S n=0 ∧ mul n n=0 ∧ obs n= ![-4/51,4/51,0,-4/51,0,4/51] ∧
  (∀ b : V, mass (b+obs n)=mass b ∧ recov (b+obs n) 1=recov b 1+1) ∧

recov A= ![1/2,-9,5554317584/15351525,-21728141888/3070305,-189443319808/15351525,144423927808/243675] ∧
  mass A= ![1,-1/2,0,0,0,0] ∧
  recov A 0=1/2 ∧ recov A 1= -9 ∧ recov A 0= -2*(U*V₀) ∧
  mul (recov A) (recov A) 0=1/4 ∧ mul (recov A) (recov A) 1= -9 ∧
  mul (recov A) (recov A) = ![1/4, -9, -808425658145696/5237095996125, -4287771215507008/1047419199225, 388400617434621952/5237095996125, 68275244264603648/83128507875] ∧
  read (mul (recov A) (recov A)) C = 4*(-U^2/X)*(-V₀^2/Y) ∧
  read (mul (recov A) (recov A)) C = -1 := by
  intro orbit kernel face trace V
  subst A
  unfold Conway.Targets.ramifiedMixedInverse at kernel
  obtain ⟨S,mul,W,C,read,obs,a,dot,p,K,kb,n,q,recov,mass,
    hs,hm,hw,hc,hr,ho,ha,hd,hp,hk,hb,hn,hrec,hms,paths,iv,prod,q0,q1,
    sn,mn,on,loss,ga,ma,m0,m1,dotA⟩ := kernel
  subst a
  let arr : V := ![6487/5130,-176207/119700,45169/6463800,1413107/2154600,35263/3471300,-73681/115710]
  change recov arr = _ at ga
  have aux := face.1.2.2.2.2.1
  refine ⟨S,mul,W,C,read,obs,dot,p,K,kb,n,q,recov,mass,
    hs,hm,hc,hr,ho,hd,hp,hk,hb,hn,hrec,hms,?_,?_,?_,?_,?_,?_,
    iv,prod,q0,q1,sn,mn,on,loss,ga,ma,congrFun ga 0,congrFun ga 1,?_,m0,m1,?_,?_,?_⟩
  · rw [hm,hs,hc,hp] at paths ⊢
    exact geometry41 orbit trace face W q paths
  · rw [hc]
    exact face.1.1
  · rw [hm,hs,hc]
    exact face.1.2.1
  · rw [hm,hs,hc]
    intro g
    exact ⟨(aux g).2.1,(aux g).2.2.1,(aux g).2.2.2.1⟩
  · rw [hr,hm,hs]
    exact ⟨_,fun g => (aux g).1⟩
  · rw [hm,hs,hc]
    exact regok
  · rw [hu,hv]
    refine (congrFun ga 0).trans ?_
    change (1/2:ℚ) = _
    norm_num
  · obtain ⟨g,_,hg,sq,_⟩ := trace.2.2.2
    rw [hg] at sq
    rw [ga,hm,hs]
    exact sq
  · rw [hu,hv,hx,hy]
    refine (prod arr arr).1.trans (dotA.trans ?_)
    norm_num
  · exact (prod arr arr).1.trans dotA

private theorem readSixGuarded (f : Fin 6 → ℚ) (w : List (Bool × ℚ))
    (h : w = List.ofFn (fun i => (true,f i))) :
    (fun i : Fin 6 => (w.getD i.val (false,0)).2) = f := by
  subst w
  funext i
  fin_cases i <;> rfl

theorem Conway.Proofs.ramifiedMarkedProduct :
  Conway.Targets.sixPointIntervalChart →
  Conway.Targets.orderedPhysicalSixCuts →
  Conway.Targets.ramifiedMixedInverse →
  Conway.Targets.ramifiedFaceAdjoint →
  Conway.Targets.sixPointRamifiedTrace →
  Conway.Targets.ramifiedMarkedProduct := by
  intro orbit phy kernel face trace
  unfold Conway.Targets.ramifiedMarkedProduct
  intro l r k ar br words neg cuts det row b pf a c w P M T p minus plus L R X Y out guard mass pair hard isolated U V₀ A
  have hp := physical41 phy
  have ae : A = ![6487/5130,-176207/119700,45169/6463800,1413107/2154600,35263/3471300,-73681/115710] := readSixGuarded _ _ hp.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  constructor
  · rw [ae]
    exact hp
  intro V reg
  exact core41 reg (regular41 trace face) A X Y U V₀ ae e.1 e.2.1 e.2.2.1 e.2.2.2.1 orbit kernel face trace
