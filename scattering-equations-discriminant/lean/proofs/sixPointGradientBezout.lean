import ConwayLane.DoubleCopy.Lemmas
import Mathlib

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LatticeSix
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
def pair (p q r u v w : R) : Row R :=
    (-p*(u-v)*(u-w)+q*(v-1)*u*(u-w)+r*(w-1)*u*(u-v),
     -q*u*(u-1)*(u-w),-r*u*(u-1)*(u-v))
lemma pairhit (x y z u v w p q r H I J L : R)
    (h : p*u=H) (i : q*(u-v)=I) (j : r*(u-w)=J) (l : -(p+q+r)*(u-1)=L) :
    hit (pair p q r x y z) (x-u) (y-v) (z-w) =
      -(H*(x-1)*(x-y)*(x-z)+I*x*(x-1)*(x-z)+J*x*(x-1)*(x-y)+L*x*(x-y)*(x-z)) := by
  rw [← h,← i,← j,← l]
  simp only [hit,pair]
  ring
lemma edge (u v w p q r H I J L : R)
    (h : p*u=H) (i : q*(u-v)=I) (j : r*(u-w)=J)
    (e : -(H*(u-1)*(u-v)*(u-w)+I*u*(u-1)*(u-w)+J*u*(u-1)*(u-v)+L*u*(u-v)*(u-w))=0)
    (hu : IsUnit u) (hv : IsUnit (u-v)) (hw : IsUnit (u-w)) :
    -(p+q+r)*(u-1)=L := by
  rw [← h,← i,← j] at e
  apply ((hu.mul hv).mul hw).mul_right_inj.mp
  linear_combination e
def diff1 (A B C0 : R) : Row R := (A,B,C0)
def diff2 (E F G P Q S u v y z : R) : Row R := (E*y+F*z+P,E*u+G*z+Q,F*u+G*v+S)
def diff3 (U V W H u v y z : R) : Row R := (U*y*z+V*y+W*z,U*u*z+V*u+H*z,U*u*v+W*u+H*v)
def expr (i : R) (l m n : Row R) : Row R := lin l m n (i^2) (-i) 1

def alt2 (l : Row R) : Row R := (l.2.1,l.1,l.2.2)
def alt3 (l : Row R) : Row R := (l.2.1,l.2.2,l.1)
lemma alt2hit (l : Row R) (x y z : R) : hit (alt2 l) x y z = hit l y x z := by
  simp only [hit,alt2]; ring
lemma alt3hit (l : Row R) (x y z : R) : hit (alt3 l) x y z = hit l z x y := by
  simp only [hit,alt3]; ring

lemma hits (x y z u v w A B C0 D E F G P Q S U V W H : R)
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0) :
    (∀ i : R, hit (expr i (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z))
      (x-u) (y-v) (z-w) = i^2*(A*x+B*y+C0*z+D) -
        i*(E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z)+(U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z))) := by
  intro i
  unfold expr
  rw [lin_hit]
  simp only [hit,diff1,diff2,diff3]
  linear_combination -i^2*e1+i*e2-e3

lemma signed (x y z A B C0 D E F G P Q S U V W H : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0)) (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D)) (ah : H=G+Q+S-(B+C0+D)) :
  let val := fun i : R => i^2*(A*x+B*y+C0*z+D) -
        i*(E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z)+(U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z));
  -(H*(x-1)*(x-y)*(x-z)+(E-A-B)*x*(x-1)*(x-z)+(F-A-C0)*x*(x-1)*(x-y)+(P-A-D)*x*(x-y)*(x-z)) = val x ∧
  -(W*(y-1)*(y-x)*(y-z)+(E-A-B)*y*(y-1)*(y-z)+(G-B-C0)*y*(y-1)*(y-x)+(Q-B-D)*y*(y-x)*(y-z)) = val y ∧
  -(V*(z-1)*(z-x)*(z-y)+(F-A-C0)*z*(z-1)*(z-y)+(G-B-C0)*z*(z-1)*(z-x)+(S-C0-D)*z*(z-x)*(z-y)) = val z := by
  have ss : S = 2*(A+B+C0+D)-E-F-G-P-Q := by linear_combination ar
  dsimp only
  rw [au,av,aw,ah,ss]
  exact ⟨by ring,by ring,by ring⟩

lemma hitSub (p q : Row R) (a b c : R) :
    hit (p-q) a b c=hit p a b c-hit q a b c := by
  simp only [hit,Prod.fst_sub,Prod.snd_sub]; ring
lemma row1 (x y z u v w A B C0 D E F G P Q S U V W H p q r : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (h : p*u=H)
    (I : q*(u-v)=E-A-B)
    (J : r*(u-w)=F-A-C0)
    (L : -(p+q+r)*(u-1)=P-A-D) :
    skew (x-u) (y-v) (z-w) (pair p q r x y z - expr x (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z)) := by
  refine bridge (fun x y z => pair p q r x y z - expr x (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z))
    (fun x y z => pair (C p) (C q) (C r) x y z - expr x (diff1 (C A) (C B) (C C0)) (diff2 (C E) (C F) (C G) (C P) (C Q) (C S) (C u) (C v) y z) (diff3 (C U) (C V) (C W) (C H) (C u) (C v) y z)) u v w ?_ ?_ x y z
  · intro t X0 Y0 Z0
    simp only [ev,Prod.fst_sub,Prod.snd_sub,expr,lin,pair,alt2,alt3,diff1,diff2,diff3,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
  intro a b c
  have mar : (C E)+(C F)+(C G)+(C P)+(C Q)+(C S)=2*((C A)+(C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ar
  have mau : (C U)=(C E)+(C F)+(C G)-((C A)+(C B)+(C C0)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) au
  have mav : (C V)=(C E)+(C P)+(C Q)-((C A)+(C B)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) av
  have maw : (C W)=(C F)+(C P)+(C S)-((C A)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) aw
  have mah : (C H)=(C G)+(C Q)+(C S)-((C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ah
  have me1 : (C A)*(C u)+(C B)*(C v)+(C C0)*(C w)+(C D)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e1
  have me2 : (C E)*((C u)*(C v))+(C F)*((C u)*(C w))+(C G)*((C v)*(C w))+(C P)*(C u)+(C Q)*(C v)+(C S)*(C w)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e2
  have me3 : (C U)*((C u)*(C v)*(C w))+(C V)*((C u)*(C v))+(C W)*((C u)*(C w))+(C H)*((C v)*(C w))=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e3
  have mh : (C p)*(C u)=(C H) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) h
  have mI : (C q)*((C u)-(C v))=(C E)-(C A)-(C B) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) I
  have mJ : (C r)*((C u)-(C w))=(C F)-(C A)-(C C0) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) J
  have mL : -((C p)+(C q)+(C r))*((C u)-1)=(C P)-(C A)-(C D) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) L
  rw [hitSub,pairhit _ _ _ _ _ _ _ _ _ _ _ _ _ mh mI mJ mL,
    hits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ me1 me2 me3,
    (signed a b c (C A) (C B) (C C0) (C D) (C E) (C F) (C G) (C P) (C Q) (C S) (C U) (C V) (C W) (C H) mar mau mav maw mah).1,sub_self]

lemma row2 (x y z u v w A B C0 D E F G P Q S U V W H p q r : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (h : p*v=W)
    (I : q*(v-u)=E-A-B)
    (J : r*(v-w)=G-B-C0)
    (L : -(p+q+r)*(v-1)=Q-B-D) :
    skew (x-u) (y-v) (z-w) (alt2 (pair p q r y x z) - expr y (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z)) := by
  refine bridge (fun x y z => alt2 (pair p q r y x z) - expr y (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z))
    (fun x y z => alt2 (pair (C p) (C q) (C r) y x z) - expr y (diff1 (C A) (C B) (C C0)) (diff2 (C E) (C F) (C G) (C P) (C Q) (C S) (C u) (C v) y z) (diff3 (C U) (C V) (C W) (C H) (C u) (C v) y z)) u v w ?_ ?_ x y z
  · intro t X0 Y0 Z0
    simp only [ev,Prod.fst_sub,Prod.snd_sub,expr,lin,pair,alt2,alt3,diff1,diff2,diff3,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
  intro a b c
  have mar : (C E)+(C F)+(C G)+(C P)+(C Q)+(C S)=2*((C A)+(C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ar
  have mau : (C U)=(C E)+(C F)+(C G)-((C A)+(C B)+(C C0)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) au
  have mav : (C V)=(C E)+(C P)+(C Q)-((C A)+(C B)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) av
  have maw : (C W)=(C F)+(C P)+(C S)-((C A)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) aw
  have mah : (C H)=(C G)+(C Q)+(C S)-((C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ah
  have me1 : (C A)*(C u)+(C B)*(C v)+(C C0)*(C w)+(C D)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e1
  have me2 : (C E)*((C u)*(C v))+(C F)*((C u)*(C w))+(C G)*((C v)*(C w))+(C P)*(C u)+(C Q)*(C v)+(C S)*(C w)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e2
  have me3 : (C U)*((C u)*(C v)*(C w))+(C V)*((C u)*(C v))+(C W)*((C u)*(C w))+(C H)*((C v)*(C w))=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e3
  have mh : (C p)*(C v)=(C W) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) h
  have mI : (C q)*((C v)-(C u))=(C E)-(C A)-(C B) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) I
  have mJ : (C r)*((C v)-(C w))=(C G)-(C B)-(C C0) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) J
  have mL : -((C p)+(C q)+(C r))*((C v)-1)=(C Q)-(C B)-(C D) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) L
  rw [hitSub,alt2hit,pairhit _ _ _ _ _ _ _ _ _ _ _ _ _ mh mI mJ mL,
    hits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ me1 me2 me3,
    (signed a b c (C A) (C B) (C C0) (C D) (C E) (C F) (C G) (C P) (C Q) (C S) (C U) (C V) (C W) (C H) mar mau mav maw mah).2.1,sub_self]

lemma row3 (x y z u v w A B C0 D E F G P Q S U V W H p q r : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (h : p*w=V)
    (I : q*(w-u)=F-A-C0)
    (J : r*(w-v)=G-B-C0)
    (L : -(p+q+r)*(w-1)=S-C0-D) :
    skew (x-u) (y-v) (z-w) (alt3 (pair p q r z x y) - expr z (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z)) := by
  refine bridge (fun x y z => alt3 (pair p q r z x y) - expr z (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z))
    (fun x y z => alt3 (pair (C p) (C q) (C r) z x y) - expr z (diff1 (C A) (C B) (C C0)) (diff2 (C E) (C F) (C G) (C P) (C Q) (C S) (C u) (C v) y z) (diff3 (C U) (C V) (C W) (C H) (C u) (C v) y z)) u v w ?_ ?_ x y z
  · intro t X0 Y0 Z0
    simp only [ev,Prod.fst_sub,Prod.snd_sub,expr,lin,pair,alt2,alt3,diff1,diff2,diff3,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]; rfl
  intro a b c
  have mar : (C E)+(C F)+(C G)+(C P)+(C Q)+(C S)=2*((C A)+(C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ar
  have mau : (C U)=(C E)+(C F)+(C G)-((C A)+(C B)+(C C0)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) au
  have mav : (C V)=(C E)+(C P)+(C Q)-((C A)+(C B)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) av
  have maw : (C W)=(C F)+(C P)+(C S)-((C A)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) aw
  have mah : (C H)=(C G)+(C Q)+(C S)-((C B)+(C C0)+(C D)) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) ah
  have me1 : (C A)*(C u)+(C B)*(C v)+(C C0)*(C w)+(C D)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e1
  have me2 : (C E)*((C u)*(C v))+(C F)*((C u)*(C w))+(C G)*((C v)*(C w))+(C P)*(C u)+(C Q)*(C v)+(C S)*(C w)=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e2
  have me3 : (C U)*((C u)*(C v)*(C w))+(C V)*((C u)*(C v))+(C W)*((C u)*(C w))+(C H)*((C v)*(C w))=0 := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) e3
  have mh : (C p)*(C w)=(C V) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) h
  have mI : (C q)*((C w)-(C u))=(C F)-(C A)-(C C0) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) I
  have mJ : (C r)*((C w)-(C v))=(C G)-(C B)-(C C0) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) J
  have mL : -((C p)+(C q)+(C r))*((C w)-1)=(C S)-(C C0)-(C D) := by simpa only [map_neg,map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (C : R →+* R[X]) L
  rw [hitSub,alt3hit,pairhit _ _ _ _ _ _ _ _ _ _ _ _ _ mh mI mJ mL,
    hits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ me1 me2 me3,
    (signed a b c (C A) (C B) (C C0) (C D) (C E) (C F) (C G) (C P) (C Q) (C S) (C U) (C V) (C W) (C H) mar mau mav maw mah).2.2,sub_self]

def lap (x y z h i j : R) : Row R :=
  (-h+(y-1)*i+(z-1)*j,-(x-1)*i,-(x-1)*j)
def scale (a : R) (p : Row R) : Row R := (a*p.1,a*p.2.1,a*p.2.2)
lemma pscale (x y z h i j : R) :
    pair (h*x) (i*(x-y)) (j*(x-z)) x y z =
    scale (x*(x-y)*(x-z)) (lap x y z h i j) := by
  simp only [pair,lap,scale,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩
lemma volscale (p q r : Row R) (a b c : R) :
    vol (scale a p) (alt2 (scale b q)) (alt3 (scale c r)) =
      a*b*c * vol p (alt2 q) (alt3 r) := by
  simp only [vol,alt2,alt3,scale]; ring
lemma voleval (a b c : Row R) (x y z : R) :
    vol (expr x a b c) (expr y a b c) (expr z a b c) =
    -((x-y)*(x-z)*(y-z))*vol a b c := by
  have m := vol_lin a b c (x^2,-x,1) (y^2,-y,1) (z^2,-z,1)
  change vol (expr x a b c) (expr y a b c) (expr z a b c) = _ at m
  rw [m]
  congr 1
  simp only [vol]; ring

lemma grad (x y z u v w A B C0 D E F G P Q S U V W H h i j l m n : R)
    (ar : E+F+G+P+Q+S=2*(A+B+C0+D))
    (au : U=E+F+G-(A+B+C0))
    (av : V=E+P+Q-(A+B+D))
    (aw : W=F+P+S-(A+C0+D))
    (ah : H=G+Q+S-(B+C0+D))
    (e1 : A*u+B*v+C0*w+D=0)
    (e2 : E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0)
    (e3 : U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0)
    (d1 : A*x+B*y+C0*z+D=0)
    (d2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0)
    (d3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0)
    (mh : h*x*u=H) (mi : i*y*v=W) (mj : j*z*w=V)
    (ml : l*(x-y)*(u-v)=E-A-B) (mm : m*(x-z)*(u-w)=F-A-C0) (mn : n*(y-z)*(v-w)=G-B-C0)
    (hx : IsUnit ((x-y)*(x-z)*(y-z)))
    (hu : IsUnit (u*v*w*(u-v)*(u-w)*(v-w))) :
    x*y*z*(x-y)*(x-z)*(y-z) *
      vol (lap x y z h l m) (alt2 (lap y x z i l n)) (alt3 (lap z x y j m n)) =
      vol (diff1 A B C0) (diff2 E F G P Q S u v y z) (diff3 U V W H u v y z) := by
  have svw := isUnit_of_mul_isUnit_right hu
  have h1 := isUnit_of_mul_isUnit_left hu
  have suw := isUnit_of_mul_isUnit_right h1
  have h2 := isUnit_of_mul_isUnit_left h1
  have suv := isUnit_of_mul_isUnit_right h2
  have h3 := isUnit_of_mul_isUnit_left h2
  have sw := isUnit_of_mul_isUnit_right h3
  have h4 := isUnit_of_mul_isUnit_left h3
  have sv := isUnit_of_mul_isUnit_right h4
  have su := isUnit_of_mul_isUnit_left h4
  have ml' : l*(y-x)*(v-u)=E-A-B := by linear_combination ml
  have mm' : m*(z-x)*(w-u)=F-A-C0 := by linear_combination mm
  have mn' : n*(z-y)*(w-v)=G-B-C0 := by linear_combination mn
  have po := signed u v w A B C0 D E F G P Q S U V W H ar au av aw ah
  simp only [e1,e2,e3,mul_zero,sub_self,add_zero] at po
  have a1 := edge _ _ _ _ _ _ _ _ _ _ mh ml mm po.1 su suv suw
  have a2 := edge _ _ _ _ _ _ _ _ _ _ mi ml' mn po.2.1 sv
    (by simpa only [neg_sub] using suv.neg) svw
  have a3 := edge _ _ _ _ _ _ _ _ _ _ mj mm' mn' po.2.2 sw
    (by simpa only [neg_sub] using suw.neg) (by simpa only [neg_sub] using svw.neg)
  have b1 := row1 x y z u v w A B C0 D E F G P Q S U V W H _ _ _ ar au av aw ah e1 e2 e3 mh ml mm a1
  have b2 := row2 x y z u v w A B C0 D E F G P Q S U V W H _ _ _ ar au av aw ah e1 e2 e3 mi ml' mn a2
  have b3 := row3 x y z u v w A B C0 D E F G P Q S U V W H _ _ _ ar au av aw ah e1 e2 e3 mj mm' mn' a3
  have b := hits x y z u v w A B C0 D E F G P Q S U V W H e1 e2 e3
  simp only [d1,d2,d3,mul_zero,sub_self,add_zero] at b
  have k := compare _ _ _ _ _ _ _ _ _ b1 b2 b3 (b x) (b y) (b z)
  rw [pscale,pscale,pscale,volscale,voleval] at k
  apply hx.mul_right_inj.mp
  linear_combination -k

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



end LatticeSix
open LatticeSix
theorem Conway.Proofs.sixPointGradientBezout : Conway.Targets.sixPointGradientBezout := by
  unfold Conway.Targets.sixPointGradientBezout
  intro R _ x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k ar au av aw ah e1 e2 e3 d1 d2 d3 unit uj hx hu
    hp hq hr hs hd ht0 ha hb' hc' he hk h i j l m n mh mi mj ml mm mn
  have ht : A*B*U*F*t=B*G*U*A+B*U*(C0*E-B*F-A*G) := by linear_combination B*U*ht0
  have hbg := isUnit_of_mul_isUnit_left unit
  have hb := isUnit_of_mul_isUnit_left hbg
  have hg := isUnit_of_mul_isUnit_right hbg
  have hc := isUnit_of_mul_isUnit_right unit
  have hf := isUnit_of_mul_isUnit_right uj
  have hu' := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left uj)
  have ha' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left uj))
  obtain ⟨_,ef,eg⟩ := (eqns u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k
    ha' hf hu' hc hb hg hp hq hr hs hd ht ha hb' hc' he hk).2.2.mp ⟨e1,e2,e3⟩
  have hm := grad x y z u v w A B C0 D E F G P Q S U V W H h i j l m n
    ar au av aw ah e1 e2 e3 d1 d2 d3 mh mi mj ml mm mn hx hu
  have he' := elim x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k
    e1 e2 e3 ef eg hp hq hr hs hd ht ha hb' hc' he hk d1 d2 d3 unit
  rw [← hm] at he'
  exact he'
