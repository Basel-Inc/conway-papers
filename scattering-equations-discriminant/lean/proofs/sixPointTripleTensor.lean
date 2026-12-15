import ConwayLane.DoubleCopy.Lemmas
import Mathlib


set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LatticeTriple
abbrev Row (R : Type) := R × R × R
variable {R : Type} [CommRing R]

def hit (u : Row R) (x y z : R) : R := u.1*x + u.2.1*y + u.2.2*z
def vol (u v w : Row R) : R :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1) + u.2.2*(v.1*w.2.1-v.2.1*w.1)
def lin (l m n : Row R) (a b c : R) : Row R :=
  (a*l.1+b*m.1+c*n.1,a*l.2.1+b*m.2.1+c*n.2.1,a*l.2.2+b*m.2.2+c*n.2.2)
def skew (x y z : R) (u : Row R) : Prop :=
  ∃ b c d : R, u.1 = -y*b-z*c ∧ u.2.1=x*b-z*d ∧ u.2.2=x*c+y*d
lemma lin_hit (l m n : Row R) (a b c x y z : R) :
    hit (lin l m n a b c) x y z = a*hit l x y z+b*hit m x y z+c*hit n x y z := by
  unfold hit lin
  dsimp only
  ring
lemma vol_lin (l m n a b c : Row R) :
    vol (lin l m n a.1 a.2.1 a.2.2) (lin l m n b.1 b.2.1 b.2.2)
      (lin l m n c.1 c.2.1 c.2.2) = vol a b c * vol l m n := by
  simp only [vol,lin]
  ring
lemma replace (x y z : R) (u v w r : Row R)
    (a : skew x y z (u-r)) (b : hit v x y z=0) (c : hit w x y z=0) :
    vol u v w = vol r v w := by
  obtain ⟨i,j,k,p,q,s⟩ := a
  simp only [Prod.fst_sub, Prod.snd_sub] at p q s
  unfold hit at b c
  unfold vol
  linear_combination
    (v.2.1*w.2.2-v.2.2*w.2.1)*p - (v.1*w.2.2-v.2.2*w.1)*q +
    (v.1*w.2.1-v.2.1*w.1)*s + (-i*w.2.2+j*w.2.1-k*w.1)*b +
    (i*v.2.2-j*v.2.1+k*v.1)*c
lemma cycle (u v w : Row R) : vol u v w = vol v w u := by unfold vol; ring
lemma compare (x y z : R) (u v w r s t : Row R)
    (a : skew x y z (u-r)) (b : skew x y z (v-s)) (c : skew x y z (w-t))
    (d : hit r x y z=0) (e : hit s x y z=0) (f : hit t x y z=0) :
    vol u v w=vol r s t := by
  have hh (a b : Row R) (h : skew x y z (a-b)) (j : hit b x y z=0) : hit a x y z=0 := by
    obtain ⟨i,m,k,p,q,o⟩ := h
    simp only [Prod.fst_sub,Prod.snd_sub] at p q o
    unfold hit at j ⊢
    linear_combination x*p+y*q+z*o+j
  rw [replace x y z u v w r a (hh v s b e) (hh w t c f),cycle r,
    replace x y z v w r s b (hh w t c f) d,cycle s,replace x y z w r s t c d e,cycle t]
open Polynomial
def ev (x : R) (u : Row R[X]) : Row R := ((u.1).eval x,(u.2.1).eval x,(u.2.2).eval x)
lemma X_mul_injective {a b : R[X]} (h : X*a=X*b) : a=b := by
  ext i
  simpa only [coeff_X_mul] using congrArg (fun p : R[X] => p.coeff (i+1)) h
lemma universal (f : R → R → R → Row R)
    (F : R[X] → R[X] → R[X] → Row R[X])
    (nat : ∀ t a b c, ev t (F a b c) = f (eval t a) (eval t b) (eval t c))
    (van : ∀ a b c, hit (F a b c) a b c=0)
    (x y z : R) : skew x y z (f x y z) := by
  have base : (f 0 0 z).2.2=0 := by
    have g := van 0 0 X
    simp only [hit, mul_zero, add_zero, zero_add] at g
    rw [mul_comm] at g
    have g' : (F 0 0 X).2.2=0 := by apply X_mul_injective; rw [g,mul_zero]
    have h := nat z 0 0 X
    simp only [eval_zero,eval_X] at h
    rw [← h]
    simp [ev,g']
  let G := F 0 X (C z)
  have g : hit G 0 X (C z)=0 := van _ _ _
  have v (t : R) : ev t G=f 0 t z := by simp [G,nat]
  have g0 : G.2.2.coeff 0=0 := by
    rw [← v 0] at base
    simpa [ev, coeff_zero_eq_eval_zero] using base
  obtain ⟨k,hk⟩ := X_dvd_iff.mpr g0
  have g2 : G.2.1= -C z*k := by
    simp only [hit,mul_zero,zero_add] at g
    apply X_mul_injective
    linear_combination g - C z*hk
  have p2 : (f 0 y z).2.1= -z*(eval y k) := by rw [← v]; simp [ev,g2]
  have p3 : (f 0 y z).2.2= y*(eval y k) := by rw [← v]; simp [ev,hk]
  let L := F X (C y) (C z)
  have j (t : R) : ev t L=f t y z := by simp [L,nat]
  have e2 : (L.2.1 - C (-z*(eval y k))).coeff 0=0 := by
    rw [← j 0] at p2
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_C,sub_eq_zero]; exact p2
  have e3 : (L.2.2 - C (y*(eval y k))).coeff 0=0 := by
    rw [← j 0] at p3
    simpa [ev, coeff_zero_eq_eval_zero, sub_eq_zero] using p3
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr e2
  obtain ⟨c,hc⟩ := X_dvd_iff.mpr e3
  have d : L.1= -C y*b-C z*c := by
    apply X_mul_injective
    have r : hit L X (C y) (C z)=0 := van _ _ _
    simp only [hit,map_mul,map_neg] at hb hc r
    linear_combination r-C y*hb-C z*hc
  refine ⟨eval x b, eval x c, eval y k, ?_,?_,?_⟩
  · rw [← j]; simp [ev,d]
  · rw [← j]
    have w := congrArg (eval x) hb
    simp only [eval_sub,eval_C,eval_mul,eval_X] at w
    simp only [ev]
    linear_combination w
  · rw [← j]
    have w := congrArg (eval x) hc
    simp only [eval_sub,eval_C,eval_mul,eval_X] at w
    simp only [ev]
    linear_combination w

lemma bridge (f : R → R → R → Row R) (F : R[X] → R[X] → R[X] → Row R[X])
    (u v w : R) (nat : ∀ t a b c, ev t (F a b c) = f (eval t a) (eval t b) (eval t c))
    (van : ∀ a b c, hit (F a b c) (a-C u) (b-C v) (c-C w)=0)
    (x y z : R) : skew (x-u) (y-v) (z-w) (f x y z) := by
  have h := universal (fun a b c => f (a+u) (b+v) (c+w))
    (fun a b c => F (a+C u) (b+C v) (c+C w))
    (by intros; simp only [nat,eval_add,eval_C])
    (by intro a b c; simpa only [add_sub_cancel_right] using van (a+C u) (b+C v) (c+C w))
    (x-u) (y-v) (z-w)
  simpa only [sub_add_cancel] using h
def diff1 (A B C0 : R) : Row R := (A,B,C0)
def diff2 (E F G P Q S u v y z : R) : Row R := (E*y+F*z+P,E*u+G*z+Q,F*u+G*v+S)
def diff3 (U V W H u v y z : R) : Row R := (U*y*z+V*y+W*z,U*u*z+V*u+H*z,U*u*v+W*u+H*v)
lemma hitSub (p q : Row R) (a b c : R) :
    hit (p-q) a b c=hit p a b c-hit q a b c := by
  simp only [hit,Prod.fst_sub,Prod.snd_sub]; ring
def ker (H W V L M N : R) : Fin 6 → Fin 6 → R :=
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
    if p j < q j ∧ p i < q i then a else 0
  let K := fun j i : Fin 6 =>
    -((H+before j i i2 i1 L+before j i i3 i1 M) *
      (W+before j i i1 i2 L+before j i i3 i2 N) *
      (V+before j i i1 i3 M+before j i i2 i3 N))
  K

def bw (x r z : R) : Fin 6 → R :=
  ![z*(r-1)*(x-1)*(r*x-z), -z*(r-1)*(x-z)*(r*x-1), -x*(r-1)*(z-1)*(r*x-z),
    -(x-z)*(r*x-1)*(r*x-z), -x*z*(r-1)*(z-1)*(r*x-1), z*(x-1)*(r*x-1)*(r*x-z)]
def cw (u w : R) : Fin 6 → R :=
  ![w*(u-1),-w*(u-w),-u*(w-1),-u*(u-w),-u*w*(w-1),u*w*(u-1)]
def qw (u a b c d e f : R) : Fin 6 → R :=
  ![e*(a+u*(b+c))*(d-f),d*(a+u*(b+c))*(e+f),e*(a+c*u)*(b+d-f),
    a*(c+e)*(b+d-f),d*(a+b*u)*(c+e+f),a*(b+d)*(c+e+f)]
def da (x r z a b c : R) : Row R :=
  ((1-r)*(b*z*(x-1)+c*(x-z)), -a*(x-1)*(x-z), b*x*(r-1)*(x-1))
def db (x r z u a d e : R) : Row R :=
  (r*(r-1)*(d*z*(r*x-1)+e*(r*x-z)),
   -a*(r*x-z)*(r*x-1)+u*(r-1)*(d*z*(r*x-1)+e*(r*x-z)),
   -d*r*x*(r-1)*(r*x-1))
def dc (x r z u b d f : R) : Row R :=
  (-z*(z-1)*(b*(r*x-z)+d*r*(x-z)), -d*u*z*(x-z)*(z-1),
    b*x*(r*x-z)*(z-1)+d*r*x*(x-z)*(z-1)+f*(x-z)*(r*x-z))
def chi (x r z : R) := -(1-r)*(x-z)*(r*x-z)
def lcmR (u w : R) := w*(u-w)*(u-1)*(w-1)

def br1 (A B C0 r u : R) : Row R := (A+r*B,u*B,C0)
def br2 (E F G P Q S r u s z y : R) : Row R :=
  (E*y+F*z+P+r*(E*u+G*z+Q),u*(E*u+G*z+Q),F*u+G*(u*s)+S)
def br3 (U V W H r u s z : R) : Row R :=
  (r*(U*z+V),u*(U*z+V)+H*z,s*(H+U*u)+W)
lemma rowhits (x r z u s w A B C0 D E F G P Q S U V W H : R)
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0) :
    hit (br1 A B C0 r u) (x-u) (r-s) (z-w) = A*x+B*(x*r)+C0*z+D ∧
    hit (br2 E F G P Q S r u s z (x*r)) (x-u) (r-s) (z-w) = E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z ∧
    hit (br3 U V W H r u s z) (x-u) (r-s) (z-w) = r*(H*z+(U*z+V)*x)+W*z := by
  simp only [hit,br1,br2,br3]
  refine ⟨?_,?_,?_⟩
  · linear_combination -e1
  · linear_combination -e2
  · linear_combination -e3
lemma signedReg (x r z A B C0 D E F G P Q S U V W H : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D)) :
    -(H*(1-r)*(x-z)*(x-1)+(E-A-B)*(x-z)*(x-1)+(F-A-C0)*x*(1-r)*(x-1)+(P-A-D)*x*(1-r)*(x-z)) =
      x*(A*x+B*(x*r)+C0*z+D) -(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+(r*(H*z+(U*z+V)*x)+W*z) ∧
    -(W*(r-1)*(x*r-z)*(x*r-1)+(E-A-B)*r*(x*r-z)*(x*r-1)+(G-B-C0)*(x*r)*(r-1)*(x*r-1)+(Q-B-D)*(x*r)*(r-1)*(x*r-z)) =
      x*r^2*(A*x+B*(x*r)+C0*z+D)-r*(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+(r*(H*z+(U*z+V)*x)+W*z) ∧
    -(V*(z-1)*(z-x)*(z-x*r)+(F-A-C0)*z*(z-1)*(z-x*r)+(G-B-C0)*z*(z-1)*(z-x)+(S-C0-D)*z*(z-x)*(z-x*r)) =
      z^2*(A*x+B*(x*r)+C0*z+D)-z*(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+x*(r*(H*z+(U*z+V)*x)+W*z) := by
  have ss : S = 2*(A+B+C0+D)-E-F-G-P-Q := by linear_combination ar
  rw [au,av,aw,ah,ss]
  exact ⟨by ring,by ring,by ring⟩
lemma dhits (x r z u s w A B C0 D E F G P Q S U V W H a b c d e f : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (h12 : E-A-B=(1-s)*a)
    (h13 : F-A-C0=(u-w)*b)
    (h14 : P-A-D=(u-1)*c)
    (h23 : G-B-C0=(u*s-w)*d)
    (h24 : Q-B-D=(u*s-1)*e)
    (h34 : S-C0-D=(w-1)*f)
    (hH : H= -a-u*(b+c))
    (hW : W=s*(a-u*(d+e)))
    (hV : V=w*(b+d-f))
    (hU : U=c+e+f)
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0) :
    hit ((da x r z a b c) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) x (-1) 1) (x-u) (r-s) (z-w) = 0 ∧
    hit ((db x r z u a d e) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (x*r^2) (-r) 1) (x-u) (r-s) (z-w) = 0 ∧
    hit ((dc x r z u b d f) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (z^2) (-z) x) (x-u) (r-s) (z-w) = 0 := by
  obtain ⟨p1,p2,p3⟩ := rowhits x r z u s w A B C0 D E F G P Q S U V W H e1 e2 e3
  obtain ⟨g1,g2,g3⟩ := signedReg x r z A B C0 D E F G P Q S U V W H ar au av aw ah
  simp only [hitSub,lin_hit,p1,p2,p3]
  refine ⟨?_,?_,?_⟩
  · rw [show x*(A*x+B*(x*r)+C0*z+D)+ -1*(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+1*(r*(H*z+(U*z+V)*x)+W*z) = -(H*(1-r)*(x-z)*(x-1)+(E-A-B)*(x-z)*(x-1)+(F-A-C0)*x*(1-r)*(x-1)+(P-A-D)*x*(1-r)*(x-z)) by rw [g1]; ring]
    rw [hH,h12,h13,h14]
    simp only [hit,da]
    ring
  · rw [show x*r^2*(A*x+B*(x*r)+C0*z+D)+ -r*(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+1*(r*(H*z+(U*z+V)*x)+W*z) = -(W*(r-1)*(x*r-z)*(x*r-1)+(E-A-B)*r*(x*r-z)*(x*r-1)+(G-B-C0)*(x*r)*(r-1)*(x*r-1)+(Q-B-D)*(x*r)*(r-1)*(x*r-z)) by rw [g2]; ring,hW,h12,h23,h24]
    simp only [hit,db]
    ring
  · rw [show z^2*(A*x+B*(x*r)+C0*z+D)+ -z*(E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z)+x*(r*(H*z+(U*z+V)*x)+W*z) = -(V*(z-1)*(z-x)*(z-x*r)+(F-A-C0)*z*(z-1)*(z-x*r)+(G-B-C0)*z*(z-1)*(z-x)+(S-C0-D)*z*(z-x)*(z-x*r)) by rw [g3]; ring,hV,h13,h23,h34]
    simp only [hit,dc]
    ring
lemma solve (u s w A B C0 D E F G P Q S U V W H a b c d e f : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (h12 : E-A-B=(1-s)*a)
    (h13 : F-A-C0=(u-w)*b)
    (h14 : P-A-D=(u-1)*c)
    (h23 : G-B-C0=(u*s-w)*d)
    (h24 : Q-B-D=(u*s-1)*e)
    (h34 : S-C0-D=(w-1)*f)
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0)
    (gap : IsUnit ((1-s)*(u-w)*(u-1)*(u*s-w)*(u*s-1)*(w-1))) :
    H= -a-u*(b+c) ∧
    W=s*(a-u*(d+e)) ∧
    V=w*(b+d-f) ∧
    U=c+e+f := by
  obtain ⟨h1,h2,h3⟩ := signedReg u s w A B C0 D E F G P Q S U V W H ar au av aw ah
  simp only [e1,e2,e3,mul_zero,sub_self,add_zero,h12,h13,h14,h23,h24,h34] at h1 h2 h3
  simp only [IsUnit.mul_iff] at gap
  obtain ⟨⟨⟨⟨⟨j1,j2⟩,j3⟩,j4⟩,j5⟩,j6⟩ := gap
  have hH : H= -a-u*(b+c) := by
    apply ((j1.mul j2).mul j3).mul_right_inj.mp
    linear_combination -h1
  have hW : W=s*(a-u*(d+e)) := by
    apply ((j1.mul j4).mul j5).mul_right_inj.mp
    linear_combination h2
  have hV : V=w*(b+d-f) := by
    apply ((j2.mul j4).mul j6).mul_right_inj.mp
    linear_combination -h3
  refine ⟨hH,hW,hV,?_⟩
  have eq : H+W+V+U+(E-A-B)+(F-A-C0)+(P-A-D)+(G-B-C0)+(Q-B-D)+(S-C0-D)=0 := by
    linear_combination ah+aw+av+au+3*ar
  rw [hH,hW,hV,h12,h13,h14,h23,h24,h34] at eq
  linear_combination eq
lemma skewreg (x r z u s w A B C0 D E F G P Q S U V W H a b c d e f : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (h12 : E-A-B=(1-s)*a)
    (h13 : F-A-C0=(u-w)*b)
    (h14 : P-A-D=(u-1)*c)
    (h23 : G-B-C0=(u*s-w)*d)
    (h24 : Q-B-D=(u*s-1)*e)
    (h34 : S-C0-D=(w-1)*f)
    (hH : H= -a-u*(b+c))
    (hW : W=s*(a-u*(d+e)))
    (hV : V=w*(b+d-f))
    (hU : U=c+e+f)
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0) :
    skew (x-u) (r-s) (z-w) ((da x r z a b c) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) x (-1) 1) ∧
    skew (x-u) (r-s) (z-w) ((db x r z u a d e) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (x*r^2) (-r) 1) ∧
    skew (x-u) (r-s) (z-w) ((dc x r z u b d f) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (z^2) (-z) x) := by
  have mar : (C E)+(C F)+(C G)+(C P)+(C Q)+(C S)=2*((C A)+(C B)+(C C0)+(C D)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) ar
  have mau : (C U)=(C E)+(C F)+(C G)-((C A)+(C B)+(C C0)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) au
  have mav : (C V)=(C E)+(C P)+(C Q)-((C A)+(C B)+(C D)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) av
  have maw : (C W)=(C F)+(C P)+(C S)-((C A)+(C C0)+(C D)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) aw
  have mah : (C H)=(C G)+(C Q)+(C S)-((C B)+(C C0)+(C D)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) ah
  have mh12 : (C E)-(C A)-(C B)=(1-(C s))*(C a) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h12
  have mh13 : (C F)-(C A)-(C C0)=((C u)-(C w))*(C b) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h13
  have mh14 : (C P)-(C A)-(C D)=((C u)-1)*(C c) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h14
  have mh23 : (C G)-(C B)-(C C0)=((C u)*(C s)-(C w))*(C d) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h23
  have mh24 : (C Q)-(C B)-(C D)=((C u)*(C s)-1)*(C e) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h24
  have mh34 : (C S)-(C C0)-(C D)=((C w)-1)*(C f) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) h34
  have mhH : (C H)= -(C a)-(C u)*((C b)+(C c)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) hH
  have mhW : (C W)=(C s)*((C a)-(C u)*((C d)+(C e))) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) hW
  have mhV : (C V)=(C w)*((C b)+(C d)-(C f)) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) hV
  have mhU : (C U)=(C c)+(C e)+(C f) := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) hU
  have me1 : (C A)*(C u)+(C B)*((C u)*(C s))+(C C0)*(C w)+(C D)=0 := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) e1
  have me2 : (C E)*((C u)*((C u)*(C s)))+(C F)*((C u)*(C w))+(C G)*(((C u)*(C s))*(C w))+(C P)*(C u)+(C Q)*((C u)*(C s))+(C S)*(C w)=0 := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) e2
  have me3 : (C s)*((C H)*(C w)+((C U)*(C w)+(C V))*(C u))+(C W)*(C w)=0 := by simpa only [map_add,map_sub,map_mul,map_neg,map_zero,map_one,map_ofNat] using congrArg (C : R →+* R[X]) e3
  have go (x r z : R[X]) := dhits x r z (C u) (C s) (C w) (C A) (C B) (C C0) (C D) (C E) (C F) (C G) (C P) (C Q) (C S) (C U) (C V) (C W) (C H) (C a) (C b) (C c) (C d) (C e) (C f) mar mau mav maw mah mh12 mh13 mh14 mh23 mh24 mh34 mhH mhW mhV mhU me1 me2 me3
  refine ⟨?_,?_,?_⟩
  · refine bridge (fun x r z => (da x r z a b c) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) x (-1) 1)
      (fun x r z => (da x r z (C a) (C b) (C c)) - lin (br1 (C A) (C B) (C C0) r (C u)) (br2 (C E) (C F) (C G) (C P) (C Q) (C S) r (C u) (C s) z (x*r)) (br3 (C U) (C V) (C W) (C H) r (C u) (C s) z) x (-1) 1) u s w ?_ (fun x r z => (go x r z).1) x r z
    intro t i j k
    simp only [ev,Prod.fst_sub,Prod.snd_sub,da,db,dc,br1,br2,br3,lin,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
  · refine bridge (fun x r z => (db x r z u a d e) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (x*r^2) (-r) 1)
      (fun x r z => (db x r z (C u) (C a) (C d) (C e)) - lin (br1 (C A) (C B) (C C0) r (C u)) (br2 (C E) (C F) (C G) (C P) (C Q) (C S) r (C u) (C s) z (x*r)) (br3 (C U) (C V) (C W) (C H) r (C u) (C s) z) (x*r^2) (-r) 1) u s w ?_ (fun x r z => (go x r z).2.1) x r z
    intro t i j k
    simp only [ev,Prod.fst_sub,Prod.snd_sub,da,db,dc,br1,br2,br3,lin,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
  · refine bridge (fun x r z => (dc x r z u b d f) - lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (z^2) (-z) x)
      (fun x r z => (dc x r z (C u) (C b) (C d) (C f)) - lin (br1 (C A) (C B) (C C0) r (C u)) (br2 (C E) (C F) (C G) (C P) (C Q) (C S) r (C u) (C s) z (x*r)) (br3 (C U) (C V) (C W) (C H) r (C u) (C s) z) (z^2) (-z) x) u s w ?_ (fun x r z => (go x r z).2.2) x r z
    intro t i j k
    simp only [ev,Prod.fst_sub,Prod.snd_sub,da,db,dc,br1,br2,br3,lin,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
lemma volreg (x r z u s w A B C0 D E F G P Q S U V W H a b c d e f : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (h12 : E-A-B=(1-s)*a)
    (h13 : F-A-C0=(u-w)*b)
    (h14 : P-A-D=(u-1)*c)
    (h23 : G-B-C0=(u*s-w)*d)
    (h24 : Q-B-D=(u*s-1)*e)
    (h34 : S-C0-D=(w-1)*f)
    (hH : H= -a-u*(b+c))
    (hW : W=s*(a-u*(d+e)))
    (hV : V=w*(b+d-f))
    (hU : U=c+e+f)
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0)
    (d1 : A*x+B*(x*r)+C0*z+D=0)
    (d2 : E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z=0)
    (d3 : r*(H*z+(U*z+V)*x)+W*z=0) :
    vol (da x r z a b c) (db x r z u a d e) (dc x r z u b d f) =
      chi x r z * vol (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) := by
  obtain ⟨p1,p2,p3⟩ := rowhits x r z u s w A B C0 D E F G P Q S U V W H e1 e2 e3
  rw [d1] at p1
  rw [d2] at p2
  rw [d3] at p3
  obtain ⟨j1,j2,j3⟩ := skewreg x r z u s w A B C0 D E F G P Q S U V W H a b c d e f ar au av aw ah h12 h13 h14 h23 h24 h34 hH hW hV hU e1 e2 e3
  rw [compare _ _ _ _ _ _ _ _ _ j1 j2 j3 (by rw [lin_hit,p1,p2,p3]; ring) (by rw [lin_hit,p1,p2,p3]; ring) (by rw [lin_hit,p1,p2,p3]; ring)]
  rw [vol_lin (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) (x,-1,1) (x*r^2,-r,1) (z^2,-z,x)]
  congr 1
  simp only [chi,vol]
  ring
lemma shift (x r z u s A B C0 D E F G P Q S U V W H : R)
    (d3 : r*(H*z+(U*z+V)*x)+W*z=0) :
    vol (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) =
      vol (diff1 A B C0) (diff2 E F G P Q S u (u*s) (x*r) z) (diff3 U V W H u (u*s) (x*r) z) := by
  simp only [vol,br1,br2,br3,diff1,diff2,diff3]
  linear_combination -(B*(F*u+G*(u*s)+S)-C0*(E*u+G*z+Q))*d3
lemma rc (u w a b c d e f : R) (i : Fin 6) :
    ∑ j : Fin 6, ker (-a-u*(b+c)) (w*(b+d-f)) (c+e+f) ((u-w)*b) ((u-1)*c) ((w-1)*f) j i * cw u w j =
      lcmR u w * qw u a b c d e f i := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ,ker,cw,qw,lcmR,Matrix.cons_val] <;> ring
set_option maxHeartbeats 17000000 in
lemma ld (x r z u a b c d e f : R) :
    chi x r z * (∑ i : Fin 6, bw x r z i * qw u a b c d e f i) =
    vol (da x r z a b c) (db x r z u a d e) (dc x r z u b d f) := by
  simp [Fin.sum_univ_succ,chi,vol,da,db,dc,bw,qw,Matrix.cons_val]
  ring
def raw (x r z u w H V U L M N : R) :=
    ∑ i : Fin 6, ∑ j : Fin 6, bw x r z i * ker H V U L M N j i * cw u w j
lemma tree (x r z u w a b c d e f : R) :
    chi x r z * raw x r z u w (-a-u*(b+c)) (w*(b+d-f)) (c+e+f) ((u-w)*b) ((u-1)*c) ((w-1)*f) =
      lcmR u w * vol (da x r z a b c) (db x r z u a d e) (dc x r z u b d f) := by
  rw [← ld,mul_left_comm (lcmR u w)]
  congr 1
  unfold raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [mul_assoc,← Finset.mul_sum,rc]
  ring

lemma witnesses (a y : R) (h : IsUnit a) : ∃ z : R, y = a*z := by
  refine ⟨Ring.inverse a * y,?_⟩
  rw [← mul_assoc,Ring.mul_inverse_cancel _ h,one_mul]

lemma direct (x r z u s w A B C0 D E F G P Q S U V W H : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (e1 : A*u+B*(u*s)+C0*w+D=0)
    (e2 : E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0)
    (e3 : s*(H*w+(U*w+V)*u)+W*w=0)
    (d1 : A*x+B*(x*r)+C0*z+D=0)
    (d2 : E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z=0)
    (d3 : r*(H*z+(U*z+V)*x)+W*z=0)
    (gap : IsUnit ((1-s)*(u-w)*(u-1)*(u*s-w)*(u*s-1)*(w-1)))
    (unit : IsUnit (chi x r z)) :
    raw x r z u w H V U (F-A-C0) (P-A-D) (S-C0-D) =
      lcmR u w * vol (br1 A B C0 r u) (br2 E F G P Q S r u s z (x*r)) (br3 U V W H r u s z) := by
  have gp := gap
  simp only [IsUnit.mul_iff] at gp
  obtain ⟨⟨⟨⟨⟨j1,j2⟩,j3⟩,j4⟩,j5⟩,j6⟩ := gp
  obtain ⟨a,h12⟩ := witnesses _ (E-A-B) j1
  obtain ⟨b,h13⟩ := witnesses _ (F-A-C0) j2
  obtain ⟨c,h14⟩ := witnesses _ (P-A-D) j3
  obtain ⟨d,h23⟩ := witnesses _ (G-B-C0) j4
  obtain ⟨e,h24⟩ := witnesses _ (Q-B-D) j5
  obtain ⟨f,h34⟩ := witnesses _ (S-C0-D) j6
  obtain ⟨hH,hW,hV,hU⟩ := solve u s w A B C0 D E F G P Q S U V W H a b c d e f ar au av aw ah h12 h13 h14 h23 h24 h34 e1 e2 e3 gap
  have vr := volreg x r z u s w A B C0 D E F G P Q S U V W H a b c d e f ar au av aw ah h12 h13 h14 h23 h24 h34 hH hW hV hU e1 e2 e3 d1 d2 d3
  apply unit.mul_right_inj.mp
  conv_lhs => rw [hH,hV,hU,h13,h14,h34,tree,vr]
  ring
lemma balance (i j k : Row R) (x r z : R) (a : hit i x r z = 0) (b : hit j x r z = 0) (c : hit k x r z = 0) :
    x * vol i j k = 0 ∧ r * vol i j k = 0 ∧ z * vol i j k = 0 := by
  unfold hit at a b c
  unfold vol
  refine ⟨?_,?_,?_⟩
  · linear_combination (j.2.1*k.2.2-j.2.2*k.2.1)*a + (k.2.1*i.2.2-k.2.2*i.2.1)*b + (i.2.1*j.2.2-i.2.2*j.2.1)*c
  · linear_combination (j.2.2*k.1-j.1*k.2.2)*a + (k.2.2*i.1-k.1*i.2.2)*b + (i.2.2*j.1-i.1*j.2.2)*c
  · linear_combination (j.1*k.2.1-j.2.1*k.1)*a + (k.1*i.2.1-k.2.1*i.1)*b + (i.1*j.2.1-i.2.1*j.1)*c
def frame (x r z : R) := (1-r)*(x*r-z)*(z-1)
lemma balframe (x r z u s w L : R)
    (g : (x-u)*L=0 ∧ (r-s)*L=0 ∧ (z-w)*L=0) :
    r*frame u s w * L = s*frame x r z * L := by
  obtain ⟨j1,j2,j3⟩ := g
  unfold frame
  linear_combination (1-s)*(w-1)*(u*s-w)*j2 -
    s*((1-s)*(w-1)*s*j1+((1-s)*(w-1)*x-(x*r-w)*(w-1))*j2+
      ((1-r)*(x*r-z)-(1-r)*(w-1))*j3)
def lcmL (x r z : R) := (1-r)*z*(x-z)*(x-1)*(z-1)*(x*r-z)*(x*r-1)
def blind (x r z : R) (i : Fin 6) := (frame x r z * Ring.inverse (lcmL x r z))*bw x r z i
def side (u s w : R) (j : Fin 6) := (frame u s w * Ring.inverse (s*lcmR u w))*cw u w j
lemma twist (x r z u s w H V U L M N T : R)
    (hL : IsUnit (lcmL x r z)) (hR : IsUnit (s*lcmR u w))
    (hF : IsUnit (frame x r z)) (ba : r*frame u s w*T=s*frame x r z*T)
    (hm : raw x r z u w H V U L M N=lcmR u w*T) :
    (r*lcmL x r z)*(Ring.inverse (frame x r z))^2 *
       (∑ i : Fin 6, ∑ j : Fin 6, blind x r z i * ker H V U L M N j i * side u s w j) = T := by
  have factor : (∑ i : Fin 6, ∑ j : Fin 6, blind x r z i * ker H V U L M N j i * side u s w j) =
      (frame x r z * Ring.inverse (lcmL x r z))*(frame u s w * Ring.inverse (s*lcmR u w)) *
        raw x r z u w H V U L M N := by
    unfold raw
    simp only [Finset.mul_sum,blind,side]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [factor,hm]
  calc
    _ = (lcmL x r z * Ring.inverse (lcmL x r z)) * (frame x r z * Ring.inverse (frame x r z)) *
      (Ring.inverse (frame x r z) * Ring.inverse (s*lcmR u w)*lcmR u w) * (r*frame u s w*T) := by ring
    _ = (frame x r z * Ring.inverse (frame x r z)) *
        (s*lcmR u w * Ring.inverse (s*lcmR u w))*T := by
      rw [ba,Ring.mul_inverse_cancel _ hL]
      conv_lhs => rw [Ring.mul_inverse_cancel _ hF]
      ring
    _ = T := by rw [Ring.mul_inverse_cancel _ hF,Ring.mul_inverse_cancel _ hR,one_mul,one_mul]
def scale (a : R) (p : Row R) : Row R := (a*p.1,a*p.2.1,a*p.2.2)
def rf (p q r s u v x y : R) : Row R :=
  (-(p*(x+u)+q*y+r), y+v-q*u-s, 0)
def rg (t a b c e u x y : R) : Row R :=
  (x^2+x*u+u^2-a*(x+u)-c-(t*(x+u)+b)*y, -(t*u^2+b*u+e), 0)
def m2 (A B C0 F G S p q r s u v x y : R) : Row R :=
  lin (diff1 A B C0) (rf p q r s u v x y) (0,0,0) (F*x+G*y+S) (-(B*G)) 0
def m3 (A B C0 F G U W H p q r s t a b c e u v x y : R) : Row R :=
  lin (diff1 A B C0) (rf p q r s u v x y) (rg t a b c e u x y)
    (B*G*(U*x*y+W*x+H*y)) (-(B*(U*x+H)*(B*G))) (A*B*U*F)
lemma hitScale (p : Row R) (a x y z : R) :
    hit (scale a p) x y z = a * hit p x y z := by
  simp only [hit,scale]; ring
lemma hlin (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R)
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (ef : v^2-(p*u^2+r*u+d+(q*u+s)*v)=0)
    (eg : u^3-(a*u^2+c*u+k)-(t*u^2+b*u+e)*v=0) :
    hit (diff1 A B C0) (x-u) (y-v) (z-w)=A*x+B*y+C0*z+D ∧
    hit (diff2 E F G P Q S u v y z) (x-u) (y-v) (z-w)=
      E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z ∧
    hit (diff3 U V W H u v y z) (x-u) (y-v) (z-w)=
      U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z) ∧
    hit (rf p q r s u v x y) (x-u) (y-v) (z-w)=y^2-(p*x^2+r*x+d+(q*x+s)*y) ∧
    hit (rg t a b c e u x y) (x-u) (y-v) (z-w)=x^3-(a*x^2+c*x+k)-(t*x^2+b*x+e)*y := by
  simp only [hit,diff1,diff2,diff3,rf,rg]
  exact ⟨by linear_combination -e1,by linear_combination -e2,by linear_combination -e3,
    by linear_combination -ef,by linear_combination -eg⟩
lemma exactrow (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R)
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (ef : v^2-(p*u^2+r*u+d+(q*u+s)*v)=0)
    (eg : u^3-(a*u^2+c*u+k)-(t*u^2+b*u+e)*v=0)
    (hp : B*G*p= -A*F) (hq : B*G*q=C0*E-B*F-A*G)
    (hr : B*G*r=C0*P-D*F-A*S) (hs : B*G*s=C0*Q-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
 :
    hit (scale C0 (diff2 E F G P Q S u v y z) - m2 A B C0 F G S p q r s u v x y) (x-u) (y-v) (z-w)=0 ∧
    hit (scale (B*G*C0) (diff3 U V W H u v y z) - m3 A B C0 F G U W H p q r s t a b c e u v x y) (x-u) (y-v) (z-w)=0 := by
  obtain ⟨j1,j2,j3,j4,j5⟩ := hlin x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k e1 e2 e3 ef eg
  simp only [hitSub,hitScale,m2,m3,lin_hit,j1,j2,j3,j4,j5,zero_mul,add_zero]
  constructor
  · linear_combination -(x^2*hp+x*hr+hd+x*y*hq+y*hs)
  · linear_combination -B*(U*x+H)*(x^2*hp+x*hr+hd+x*y*hq+y*hs)+x^2*ha+x*hc'+hk+x^2*y*ht+x*y*hb'+y*he

lemma compareH (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R)
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (ef : v^2-(p*u^2+r*u+d+(q*u+s)*v)=0)
    (eg : u^3-(a*u^2+c*u+k)-(t*u^2+b*u+e)*v=0)
    (hp : B*G*p= -A*F) (hq : B*G*q=C0*E-B*F-A*G)
    (hr : B*G*r=C0*P-D*F-A*S) (hs : B*G*s=C0*Q-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
 :
    skew (x-u) (y-v) (z-w) (scale C0 (diff2 E F G P Q S u v y z) - m2 A B C0 F G S p q r s u v x y) ∧
    skew (x-u) (y-v) (z-w) (scale (B*G*C0) (diff3 U V W H u v y z) - m3 A B C0 F G U W H p q r s t a b c e u v x y) := by
  have je1 : (C A)*(C u)+(C B)*(C v)+(C C0)*(C w)+(C D)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) e1
  have je2 : (C E)*((C u)*(C v))+(C F)*((C u)*(C w))+(C G)*((C v)*(C w))+(C P)*(C u)+(C Q)*(C v)+(C S)*(C w)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) e2
  have je3 : (C U)*((C u)*(C v)*(C w))+(C V)*((C u)*(C v))+(C W)*((C u)*(C w))+(C H)*((C v)*(C w))=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) e3
  have jef : (C v)^2-((C p)*(C u)^2+(C r)*(C u)+(C d)+((C q)*(C u)+(C s))*(C v))=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) ef
  have jeg : (C u)^3-((C a)*(C u)^2+(C c)*(C u)+(C k))-((C t)*(C u)^2+(C b)*(C u)+(C e))*(C v)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) eg
  have jhp : (C B)*(C G)*(C p)= -(C A)*(C F) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hp
  have jhq : (C B)*(C G)*(C q)=(C C0)*(C E)-(C B)*(C F)-(C A)*(C G) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hq
  have jhr : (C B)*(C G)*(C r)=(C C0)*(C P)-(C D)*(C F)-(C A)*(C S) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hr
  have jhs : (C B)*(C G)*(C s)=(C C0)*(C Q)-(C D)*(C G)-(C B)*(C S) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hs
  have jhd : (C B)*(C G)*(C d)= -(C D)*(C S) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hd
  have jht : (C A)*(C B)*(C U)*(C F)*(C t)=(C B)*(C G)*(C U)*(C A)+(C B)*(C U)*((C C0)*(C E)-(C B)*(C F)-(C A)*(C G)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) ht
  have jha : (C A)*(C B)*(C U)*(C F)*(C a)=(C A)*(C B)*(C G)*(C W)+(C B)*(C U)*((C C0)*(C P)-(C D)*(C F)-(C A)*(C S))-(C B)*(C H)*(C A)*(C F) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) ha
  have jhb' : (C A)*(C B)*(C U)*(C F)*(C b)=(C B)*(C G)*((C B)*(C W)+(C U)*(C D)+(C H)*(C A)-(C C0)*(C V))+(C B)*((C U)*((C C0)*(C Q)-(C D)*(C G)-(C B)*(C S))+(C H)*((C C0)*(C E)-(C B)*(C F)-(C A)*(C G))) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hb'
  have jhc' : (C A)*(C B)*(C U)*(C F)*(C c)=(C B)*(C G)*(C W)*(C D)-(C B)*(C U)*(C D)*(C S)+(C B)*(C H)*((C C0)*(C P)-(C D)*(C F)-(C A)*(C S)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hc'
  have jhe : (C A)*(C B)*(C U)*(C F)*(C e)=(C B)*(C G)*(C H)*(C D)+(C B)*(C H)*((C C0)*(C Q)-(C D)*(C G)-(C B)*(C S)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) he
  have jhk : (C A)*(C B)*(C U)*(C F)*(C k)= -(C B)*(C H)*(C D)*(C S) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hk
  have hh (i j l : R[X]) := exactrow i j l (C u) (C v) (C w) (C A) (C B) (C C0) (C D) (C E) (C F) (C G) (C P) (C Q) (C S) (C U) (C V) (C W) (C H) (C p) (C q) (C r) (C s) (C d) (C t) (C a) (C b) (C c) (C e) (C k)
    je1 je2 je3 jef jeg jhp jhq jhr jhs jhd jht jha jhb' jhc' jhe jhk
  constructor
  · refine bridge (fun x y z => scale C0 (diff2 E F G P Q S u v y z) - m2 A B C0 F G S p q r s u v x y)
      (fun x y z => scale (C C0) (diff2 (C E) (C F) (C G) (C P) (C Q) (C S) (C u) (C v) y z) - m2 (C A) (C B) (C C0) (C F) (C G) (C S) (C p) (C q) (C r) (C s) (C u) (C v) x y) u v w ?_ (fun a b c => (hh a b c).1) x y z
    intro tx a1 b1 c1
    simp only [ev,Prod.fst_sub,Prod.snd_sub,scale,m2,m3,lin,rf,rg,diff1,diff2,diff3,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one,eval_zero] <;> rfl
  · refine bridge (fun x y z => scale (B*G*C0) (diff3 U V W H u v y z) - m3 A B C0 F G U W H p q r s t a b c e u v x y)
      (fun x y z => scale ((C B)*(C G)*(C C0)) (diff3 (C U) (C V) (C W) (C H) (C u) (C v) y z) - m3 (C A) (C B) (C C0) (C F) (C G) (C U) (C W) (C H) (C p) (C q) (C r) (C s) (C t) (C a) (C b) (C c) (C e) (C u) (C v) x y) u v w ?_ (fun a b c => (hh a b c).2) x y z
    intro tx a1 b1 c1
    simp only [ev,Prod.fst_sub,Prod.snd_sub,scale,m2,m3,lin,rf,rg,diff1,diff2,diff3,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one,eval_zero] <;> rfl

def bez (x y u v p q r s t a b c e : R) :=
  (x^2+x*u+u^2-a*(x+u)-c-(t*(x+u)+b)*y)*(y+v-q*u-s) -
    (t*u^2+b*u+e)*(p*(x+u)+q*y+r)
lemma volM (x y u v A B C0 F G S U W H p q r s t a b c e : R) :
    vol (diff1 A B C0) (m2 A B C0 F G S p q r s u v x y)
      (m3 A B C0 F G U W H p q r s t a b c e u v x y) =
      B*G*C0*(A*B*U*F)*bez x y u v p q r s t a b c e := by
  have h (l m n : Row R) (i j k o f : R) :
      vol l (lin l m (0,0,0) i (-j) 0) (lin l m n k o f) = -j*f*vol l m n := by
    simp only [vol,lin]; ring
  unfold m2 m3
  rw [h]
  simp only [vol,diff1,rf,rg,bez]
  ring
lemma volS (u v w : Row R) (a b : R) :
    vol u (scale a v) (scale b w)=b*(a*vol u v w) := by
  simp only [vol,scale]; ring
lemma elim (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R)
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (ef : v^2-(p*u^2+r*u+d+(q*u+s)*v)=0)
    (eg : u^3-(a*u^2+c*u+k)-(t*u^2+b*u+e)*v=0)
    (hp : B*G*p= -A*F) (hq : B*G*q=C0*E-B*F-A*G)
    (hr : B*G*r=C0*P-D*F-A*S) (hs : B*G*s=C0*Q-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)

    (d1 : A*x+B*y+C0*z+D=0)
    (d2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (d3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0)
    (unit : IsUnit (B*G*C0)) :
    C0 * vol (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z)
      = A*B*U*F * bez x y u v p q r s t a b c e := by
  have r0 : skew (x-u) (y-v) (z-w) (diff1 A B C0-diff1 A B C0) := by
    exact ⟨0,0,0,by simp,by simp,by simp⟩
  obtain ⟨r2,r3⟩ := compareH x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k e1 e2 e3 ef eg hp hq hr hs hd ht ha hb' hc' he hk
  obtain ⟨e2',e3'⟩ := exactrow x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k e1 e2 e3 ef eg hp hq hr hs hd ht ha hb' hc' he hk
  obtain ⟨h1,h2,h3,_,_⟩ := hlin x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k e1 e2 e3 ef eg
  rw [d1] at h1
  rw [hitSub,hitScale,h2,d2,mul_zero,zero_sub,neg_eq_zero] at e2'
  rw [hitSub,hitScale,h3,d3,mul_zero,zero_sub,neg_eq_zero] at e3'
  have hv := compare _ _ _ _ _ _ _ _ _ r0 r2 r3 h1 e2' e3'
  rw [volS,volM] at hv
  apply unit.mul_right_inj.mp
  linear_combination hv


lemma eqns (x y z A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R)
    (ha1 : IsUnit A) (hf1 : IsUnit F) (hu1 : IsUnit U) (hc : IsUnit C0) (hb : IsUnit B) (hg : IsUnit G)
    (hp : B*G*p= -A*F) (hq : B*G*q=C0*E-B*F-A*G)
    (hr : B*G*r=C0*P-D*F-A*S) (hs : B*G*s=C0*Q-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
 :
    let h1 := A*x+B*y+C0*z+D
    let h2 := E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z
    let h3 := U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)
    let f := y^2-(p*x^2+r*x+d+(q*x+s)*y)
    let g := x^3-(a*x^2+c*x+k)-(t*x^2+b*x+e)*y
    C0*h2=(F*x+G*y+S)*h1-B*G*f ∧
    B*G*C0*h3=B*G*(U*x*y+W*x+H*y)*h1-B*(U*x+H)*(B*G*f)+A*B*U*F*g ∧
    (h1=0 ∧ h2=0 ∧ h3=0 ↔ h1=0 ∧ f=0 ∧ g=0) := by
  intro h1 h2 h3 f g
  have e2 : C0*h2=(F*x+G*y+S)*h1-B*G*f := by
    dsimp only [h2,h1,f]
    linear_combination -(x^2*hp+x*hr+hd+x*y*hq+y*hs)
  have e3 : B*G*C0*h3=B*G*(U*x*y+W*x+H*y)*h1-B*(U*x+H)*(B*G*f)+A*B*U*F*g := by
    dsimp only [h1,h3,f,g]
    linear_combination -B*(U*x+H)*(x^2*hp+x*hr+hd+x*y*hq+y*hs)+x^2*ha+x*hc'+hk+x^2*y*ht+x*y*hb'+y*he
  refine ⟨e2,e3,?_⟩
  constructor
  · rintro ⟨hl,hx,hy⟩
    have hff : f=0 := by
      apply (hb.mul hg).mul_right_inj.mp
      rw [hl,hx,mul_zero,mul_zero,zero_sub] at e2
      linear_combination e2
    refine ⟨hl,hff,?_⟩
    apply (((ha1.mul hb).mul hu1).mul hf1).mul_right_inj.mp
    rw [hl,hff,hy] at e3
    linear_combination -e3
  · rintro ⟨hl,hf,hg'⟩
    refine ⟨hl,hc.mul_right_inj.mp ?_,((hb.mul hg).mul hc).mul_right_inj.mp ?_⟩
    · rw [hl,hf] at e2
      linear_combination e2
    · rw [hl,hf,hg'] at e3
      linear_combination e3




end LatticeTriple
open LatticeTriple
theorem Conway.Proofs.sixPointTripleTensor : Conway.Targets.sixPointTripleTensor := by
  unfold Conway.Targets.sixPointTripleTensor
  intro R _ x r z u s w A B C0 D E F G P Q S U V W H p q m n d t a b c e k ar au av aw ah
    e1 e2 e3 d1 d2 d3 gl gr unit uj hp hq hm hn hd ht0 ha hb' hc' he hk
  have lf : IsUnit (lcmL x r z) := gl
  simp only [IsUnit.mul_iff] at gl gr
  obtain ⟨⟨⟨⟨⟨⟨l1,l2⟩,l3⟩,l4⟩,l5⟩,l6⟩,l7⟩ := gl
  obtain ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,r2⟩,r3⟩,r4⟩,r5⟩,r6⟩,r7⟩ := gr
  have fg : IsUnit (frame x r z) := (l1.mul l6).mul l5
  have rf' : IsUnit (s*lcmR u w) := r0.mul (((r2.mul r3).mul r4).mul r5)
  have cg : IsUnit (chi x r z) := ((l1.neg).mul l3).mul (by simpa only [mul_comm x r] using l6)
  have hr := direct x r z u s w A B C0 D E F G P Q S U V W H ar au av aw ah
    e1 e2 e3 d1 d2 d3 (((((r1.mul r3).mul r4).mul r6).mul r7).mul r5) cg
  obtain ⟨w1,w2,w3⟩ := rowhits x r z u s w A B C0 D E F G P Q S U V W H e1 e2 e3
  rw [d1] at w1
  rw [d2] at w2
  rw [d3] at w3
  have bal := balframe _ _ _ _ _ _ _ (balance _ _ _ _ _ _ w1 w2 w3)
  have mid := twist x r z u s w H V U (F-A-C0) (P-A-D) (S-C0-D) _ lf rf' fg bal hr
  rw [shift x r z u s A B C0 D E F G P Q S U V W H d3] at mid
  have ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G) := by linear_combination B*U*ht0
  have hbg := isUnit_of_mul_isUnit_left unit
  have hb := isUnit_of_mul_isUnit_left hbg
  have hg := isUnit_of_mul_isUnit_right hbg
  have hc := isUnit_of_mul_isUnit_right unit
  have hf := isUnit_of_mul_isUnit_right uj
  have hu' := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left uj)
  have ha' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left uj))
  have e3' : U*(u*(u*s)*w)+V*(u*(u*s))+W*(u*w)+H*(u*s*w)=0 := by linear_combination u*e3
  have d3' : U*(x*(x*r)*z)+V*(x*(x*r))+W*(x*z)+H*(x*r*z)=0 := by linear_combination x*d3
  obtain ⟨_,ef,eg⟩ := (eqns u (u*s) w A B C0 D E F G P Q S U V W H p q m n d t a b c e k
    ha' hf hu' hc hb hg hp hq hm hn hd ht ha hb' hc' he hk).2.2.mp ⟨e1,e2,e3'⟩
  have result := elim x (x*r) z u (u*s) w A B C0 D E F G P Q S U V W H p q m n d t a b c e k
    e1 e2 e3' ef eg hp hq hm hn hd ht ha hb' hc' he hk d1 d2 d3' unit
  rw [← mid] at result
  exact result
