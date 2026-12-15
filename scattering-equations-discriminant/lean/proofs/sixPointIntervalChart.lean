import ConwayLane.DoubleCopy.Lemmas

namespace OrbitSix
open Finset
noncomputable section

abbrev A := Fin 10
abbrev I := Fin 4
abbrev Chart (R : Type) := A → I → R
def S : A → Finset I :=
  ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
def l : I → A := ![0,1,2,3]
def B (a b c : A) : Prop := Disjoint (S a) (S b) ∧ S c = S a ∪ S b
instance (a b c : A) : Decidable (B a b c) := by unfold B; infer_instance
variable {R : Type} [CommRing R]
def s : A → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
def N (C : Chart R) :=
    (∀ a : A, (∀ i : I, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
    (∀ a b c : A, B a b c →
       C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
def Nest (C : Chart R) :=
    (∀ a : A, (∀ i : I, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
    (∀ a b : A, S b ⊆ S a → ∃ z : R, ∀ i ∈ S b, C a i = z * C b i)
def θ (C : Chart R) (i : I) := ∑ a : A, (s a : R) * C a i
def U (t x y : R) := IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧
    IsUnit (y-1) ∧ IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y
def w (t x y : R) (a : A) : I → R :=
    if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
def D (t x y : R) (a : A) := ∑ j ∈ S a, w t x y a j
def G (C : Chart R) (t x y : R) :=
  ∀ (a : A) (i : I), D t x y a * C a i = if i ∈ S a then w t x y a i else 0
def J (C : Chart R) (t x y : R) :=
    C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
def f1 (t x y : R) := (x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1))
def f2 (t x y : R) := (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1))
def f4 (t x y : R) := 4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)
def Z (t x y : R) := f1 t x y=0 ∧ f2 t x y=0 ∧ f4 t x y=0 ∧
    IsUnit (x-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-y)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
theorem ls : ∀ i : I, S (l i) = {i} := by decide
theorem inter : ∀ a b : A, (S a ∩ S b).Nonempty → ∃ c : A, S c = S a ∪ S b := by
  simp only [Finset.Nonempty]
  decide
theorem nemp : ∀ a : A, (S a).Nonempty := by
  simp only [Finset.Nonempty]
  decide
theorem decS : ∀ c : A, (∃ i : I, c = l i) ∨ ∃ a b : A, B a b c := by decide
theorem subS : ∀ a b : A, S b ⊂ S a → ∃ x y : A, B x y a ∧ S b ⊆ S x ∧ S x ⊂ S a := by decide
theorem nest_iff (pivot : Conway.Targets.intervalPivotAtlas) (C : Chart R) :
    Nest C ↔ N C := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    exact iff_of_true ⟨fun a => ⟨fun i _ => Subsingleton.elim _ _,Subsingleton.elim _ _⟩,
      fun a b _ => ⟨0,fun i _ => Subsingleton.elim _ _⟩⟩
      ⟨fun a => ⟨fun i _ => Subsingleton.elim _ _,Subsingleton.elim _ _⟩,
        fun _ _ _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    have inj : ∀ a b : A, S a = S b → a = b := by decide
    exact (pivot R I A S (fun i => ⟨l i,ls i⟩) inter).1 (fun {_ _} => inj _ _) subS C

theorem single {C : Chart R} (hn : Nest C) (i : I) :
    C (l i) = Pi.basisFun R I i := by
  have e := (hn.1 (l i)).2
  rw [ls,sum_singleton] at e
  ext j
  by_cases h : j = i
  · simp [h,e,Pi.basisFun_apply]
  rw [(hn.1 (l i)).1 j (by simp [ls,h])]
  simp [Pi.basisFun_apply,h]

def tot (C : Chart R) (a : A) := ∑ i ∈ S a, C 9 i
theorem root {C : Chart R} (hn : Nest C) (a : A) (i : I) (hi : i ∈ S a) :
    C 9 i = tot C a * C a i := by
  obtain ⟨z,hz⟩ := hn.2 9 a (subset_univ _)
  have e : tot C a = z := by
    unfold tot
    rw [sum_congr rfl hz,← mul_sum,(hn.1 a).2,mul_one]
  rw [e,hz i hi]

theorem sup_dvd {C : Chart R} (hn : Nest C) (s : A → R) (hc : (fun i => ∑ a, s a * C a i) = 0)
    (a : A) (hs : ∀ b : A, S a ⊂ S b → IsUnit (tot C b)) :
    tot C a ∣ ∑ b : A, if S b ⊆ S a then (s b : R) else 0 := by
  have hg : (∑ b : A, (s b : R) * ∑ i ∈ S a, C b i) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => congrFun hc i
  have eq (z : R) : z - (∑ b : A, (s b : R) * ∑ i ∈ S a, C b i) = z := by rw [hg,sub_zero]
  rw [← eq (∑ b : A, if S b ⊆ S a then s b else 0), ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro b _
  by_cases h : S b ⊆ S a
  · rw [ite_eq_left h,← sum_subset h (fun i _ hi => (hn.1 b).1 i hi),(hn.1 b).2,mul_one, sub_self]
    exact dvd_zero _
  rw [ite_eq_right h,zero_sub]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro i hi
  by_cases m : i ∈ S b
  · obtain ⟨c,r⟩ := inter a b ⟨i,mem_inter.mpr ⟨hi,m⟩⟩
    have hac : S a ⊆ S c := by rw [r]; exact subset_union_left
    have hbc : S b ⊆ S c := by rw [r]; exact subset_union_right
    have hu := hs c ⟨hac,fun g => h (hbc.trans g)⟩
    have extra : tot C a ∣ tot C c - tot C b := by
      unfold tot
      rw [← sum_sdiff_eq_sub hbc]
      apply Finset.dvd_sum
      intro j hj
      have k := mem_sdiff.mp hj
      have g : j ∈ S a := (mem_union.mp (r ▸ k.1 : j ∈ S a ∪ S b)).resolve_right k.2
      rw [root hn a j g]
      exact dvd_mul_right _ _
    apply hu.dvd_mul_left.mp
    rw [show tot C c * C b i = (tot C c - tot C b) * C b i + tot C b * C b i by ring,
      ← root hn b i m,root hn a i hi]
    exact dvd_add (dvd_mul_of_dvd_left extra _) (dvd_mul_right _ _)
  rw [(hn.1 b).1 _ m]
  exact dvd_zero _

variable {C : Chart R} {t x y : R}
theorem Drows (t x y : R) : D t x y =
    ![1,x-1,1-t*x,y-1,x,1-t,y-t*x,1,y-t,y] := by
  funext a
  have z : ∀ b : A, S b ⊆ S 4 ↔ b = 0 ∨ b = 1 ∨ b = 4 := by decide
  simp only [D,w,z]
  fin_cases a <;> norm_num [S,Fin.sum_univ_four] <;> ring

theorem Du (hu : U t x y) (a : A) : IsUnit (D t x y a) := by
  rw [Drows]
  rcases hu with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  fin_cases a <;> first | exact isUnit_one | assumption

theorem inner (hn : Nest C) (hj : J C t x y) :
    ∀ i ∈ S 4, x * C 4 i = (![1,x-1,0,0] : I → R) i := by
  have h := (hn.1 4).2
  have e := hj.1
  norm_num [S] at h ⊢
  constructor
  · linear_combination e
  · linear_combination x*h - e

theorem outer (hn : Nest C) (hj : J C t x y) :
    ∀ i : I, y * C 9 i = (![t,t*(x-1),1-t*x,y-1] : I → R) i := by
  obtain ⟨hx,hy,ht⟩ := hj
  have p := root hn 4 0 (by decide)
  norm_num [tot,S] at p
  have q : C 9 0*x = C 9 0 + C 9 1 := by
    linear_combination x*p + (C 9 0 + C 9 1)*hx
  have z := (hn.1 9).2
  change ∑ i : I, C 9 i = 1 at z
  rw [Fin.sum_univ_four] at z
  intro i
  fin_cases i
  · exact ht.symm
  · change y * C 9 1 = t * (x-1)
    linear_combination -y*q - (x-1)*ht
  · change y * C 9 2 = 1-t*x
    linear_combination x*ht + y*q + hy
  · change y * C 9 3 = y-1
    linear_combination y*z - hy

theorem raw (hn : Nest C) (hj : J C t x y) (a : A) :
    ∃ z : R, ∀ i ∈ S a, w t x y a i = z * C a i := by
  by_cases h : S a ⊆ S 4
  · obtain ⟨r,hr⟩ := hn.2 4 a h
    refine ⟨x*r,fun i hi => ?_⟩
    rw [w,ite_eq_left h,← inner hn hj i (h hi),hr i hi,mul_assoc]
  · obtain ⟨r,hr⟩ := hn.2 9 a (subset_univ _)
    refine ⟨y*r,fun i hi => ?_⟩
    rw [w,ite_eq_right h,← outer hn hj i,hr i hi,mul_assoc]

theorem JG (hn : Nest C) (hj : J C t x y) : G C t x y := by
  intro a i
  obtain ⟨z,hz⟩ := raw hn hj a
  have e : D t x y a = z := by
    unfold D
    rw [sum_congr rfl hz,← mul_sum,(hn.1 a).2,mul_one]
  split
  · next m => rw [e,hz i m]
  · next m => rw [(hn.1 a).1 i m,mul_zero]

theorem GN (hu : U t x y) (hg : G C t x y) : Nest C := by
  constructor
  · intro a
    constructor
    · intro i hi
      apply (Du hu a).mul_right_inj.mp
      rw [hg,ite_eq_right hi,mul_zero]
    apply (Du hu a).mul_right_inj.mp
    rw [mul_sum,mul_one]
    exact sum_congr rfl fun i hi => by rw [hg,ite_eq_left hi]
  intro a b sub
  have hw : ∃ k : R, ∀ i ∈ S b, w t x y a i = k * w t x y b i := by
    by_cases h : S b ⊆ S 4
    · by_cases m : S a ⊆ S 4
      · exact ⟨1,fun i _ => by simp [w,h,m]⟩
      refine ⟨t,fun i hi => ?_⟩
      have hh := h hi
      rw [w,ite_eq_right m,w,ite_eq_left h]
      have : i = 0 ∨ i = 1 := by simpa [S] using hh
      rcases this with rfl|rfl <;> simp
    have m : ¬ S a ⊆ S 4 := fun g => h (sub.trans g)
    exact ⟨1,fun i _ => by simp [w,h,m]⟩
  obtain ⟨k,hk⟩ := hw
  refine ⟨Ring.inverse (D t x y a) * (k * D t x y b),fun i hi => ?_⟩
  apply (Du hu a).mul_right_inj.mp
  rw [hg,ite_eq_left (sub hi),← mul_assoc,← mul_assoc,
    Ring.mul_inverse_cancel _ (Du hu a),one_mul,mul_assoc,hg,ite_eq_left hi,hk i hi]

theorem GJ (hg : G C t x y) : J C t x y := by
  have a := hg 4 0
  have b := hg 9 0
  have c := hg 9 1
  have d := hg 9 2
  rw [Drows] at a b c d
  change x*C 4 0 = 1 at a
  change y*C 9 0 = t at b
  change y*C 9 1 = t*(x-1) at c
  change y*C 9 2 = 1-t*x at d
  exact ⟨by rw [mul_comm];exact a,by linear_combination b+c+d,b.symm⟩

theorem existsG (hu : U t x y) : ∃! C : Chart R, G C t x y := by
  let F := fun (a : A) (i : I) => if i ∈ S a then w t x y a i else 0
  let C := fun (a : A) (i : I) => Ring.inverse (D t x y a) * F a i
  have h : G C t x y := by
    intro a i
    unfold C
    rw [← mul_assoc,Ring.mul_inverse_cancel _ (Du hu a),one_mul]
  refine ⟨C,h,?_⟩
  intro Y hy
  funext a i
  exact (Du hu a).mul_right_inj.mp ((hy a i).trans (h a i).symm)

theorem face (hu : U t x y) (hg : G C t x y) :
    (∀ a : A, ¬ S a ⊆ S 4 → ∀ i ∈ S 4, t ∣ C a i) ∧ C 9 0 ∣ t := by
  refine ⟨?_,⟨y,by rw [(GJ hg).2.2, mul_comm]⟩⟩
  intro a ha i hi
  apply (Du hu a).dvd_mul_left.mp
  rw [hg]
  split
  · rw [w,ite_eq_right ha]
    have : i = 0 ∨ i = 1 := by simpa [S] using hi
    rcases this with rfl|rfl
    · exact dvd_refl t
    · exact dvd_mul_right _ _
  · exact dvd_zero _
theorem cross (hu : U t x y) (hg : G C t x y) (a : A) (i j : I)
    (m : i ∈ S a) (n : j ∈ S a) :
    w t x y a j * C a i = w t x y a i * C a j := by
  apply (Du hu a).mul_right_inj.mp
  rw [mul_left_comm, hg,ite_eq_left m,mul_left_comm (D t x y a),hg,ite_eq_left n,mul_comm]

theorem thetas (hn : Nest C) :
    θ C 0 = -1+2*C 4 0+32*C 7 0-63*C 9 0 ∧
    θ C 1 = -1+2*C 4 1-36*C 5 1+32*C 7 1+70*C 8 1-63*C 9 1 ∧
    θ C 2 = 8-36*C 5 2-15*C 6 2+32*C 7 2+70*C 8 2-63*C 9 2 ∧
    θ C 3 = 4-15*C 6 3+70*C 8 3-63*C 9 3 := by
  have z (a : A) (i : I) (h : i ∉ S a) := (hn.1 a).1 i h
  have b0 : C 0 = Pi.basisFun R I 0 := single hn 0
  have b1 : C 1 = Pi.basisFun R I 1 := single hn 1
  have b2 : C 2 = Pi.basisFun R I 2 := single hn 2
  have b3 : C 3 = Pi.basisFun R I 3 := single hn 3
  simp [θ,s,Fin.sum_univ_succ,b0,b1,b2,b3,Pi.basisFun_apply,
    z 4 2 (by decide),z 4 3 (by decide),z 5 0 (by decide),z 5 3 (by decide),
    z 6 0 (by decide),z 6 1 (by decide),z 7 3 (by decide),z 8 0 (by decide)]
  constructor <;> first | ring1 | (constructor <;> first | ring1 | (constructor <;> ring1))

theorem rows (hu : U t x y) (hg : G C t x y) :
    f1 t x y = -(t-1)*(t-y)*((x-1)*θ C 0-θ C 1) ∧
    f2 t x y = -x*(t*x-y)*((1-t*x)*θ C 1-t*(x-1)*θ C 2) ∧
    f4 t x y = y*(y-t)*(y-t*x)*θ C 3 := by
  obtain ⟨h0,h1,h2,h3⟩ := thetas (GN hu hg)
  have sc (a : A) (i : I) (h : i ∈ S a) : D t x y a * C a i = w t x y a i :=
    (hg a i).trans (ite_eq_left h)
  rw [Drows] at sc
  have b4 : x*C 4 1=x-1 := sc 4 1 (by decide)
  have b5 : (1-t)*C 5 1=t*(x-1) := sc 5 1 (by decide)
  have c6 : (y-t*x)*C 6 2=1-t*x := sc 6 2 (by decide)
  have d6 : (y-t*x)*C 6 3=y-1 := sc 6 3 (by decide)
  have b8 : (y-t)*C 8 1=t*(x-1) := sc 8 1 (by decide)
  have d8 : (y-t)*C 8 3=y-1 := sc 8 3 (by decide)
  have d9 : y*C 9 3=y-1 := sc 9 3 (by decide)
  have k4 : (x-1)*C 4 0=1*C 4 1 := cross hu hg 4 0 1 (by decide) (by decide)
  have i7 : (x-1)*C 7 0=C 7 1 := by
    have r : 1*C 7 0=t := sc 7 0 (by decide)
    have z : 1*C 7 1=t*(x-1) := sc 7 1 (by decide)
    linear_combination (x-1)*r - z
  have i9 : (x-1)*C 9 0=C 9 1 := by
    apply hu.2.2.2.2.2.2.2.mul_right_inj.mp
    have r : y*C 9 0=t := sc 9 0 (by decide)
    have z : y*C 9 1=t*(x-1) := sc 9 1 (by decide)
    linear_combination (x-1)*r - z
  have k5 : (1-t*x)*C 5 1=t*(x-1)*C 5 2 := cross hu hg 5 1 2 (by decide) (by decide)
  have q7 : (1-t*x)*C 7 1=t*(x-1)*C 7 2 := cross hu hg 7 1 2 (by decide) (by decide)
  have q8 : (1-t*x)*C 8 1=t*(x-1)*C 8 2 := cross hu hg 8 1 2 (by decide) (by decide)
  have q9 : (1-t*x)*C 9 1=t*(x-1)*C 9 2 := cross hu hg 9 1 2 (by decide) (by decide)
  rw [h0,h1,h2,h3]
  refine ⟨?_,?_,?_⟩
  · unfold f1
    linear_combination (t-1)*(t-y)*(2*k4+32*i7-63*i9) - 36*(t-y)*b5 + 70*(t-1)*b8
  · unfold f2
    linear_combination (t*x-y)*(2*(1-t*x)*b4+x*(-36*k5+32*q7+70*q8-63*q9)) - 15*x*t*(x-1)*c6
  · unfold f4
    linear_combination 15*y*(y-t)*d6 - 70*y*(y-t*x)*d8 + 63*(y-t)*(y-t*x)*d9

theorem vanish (hu : U t x y) (hg : G C t x y) : θ C = 0 ↔ Z t x y := by
  have sumθ : θ C 0 + θ C 1 + θ C 2 + θ C 3 = 0 := by
    have hn := GN hu hg
    rw [← Fin.sum_univ_four]
    unfold θ
    rw [sum_comm]
    have ez (a : A) : ∑ i : I, C a i = 1 := by
      rw [← sum_subset (subset_univ (S a)) (fun i _ h => (hn.1 a).1 i h)]
      exact (hn.1 a).2
    simp_rw [← mul_sum,ez,mul_one]
    norm_num [s,Fin.sum_univ_succ]
  obtain ⟨h1,h2,h4⟩ := rows hu hg
  obtain ⟨ux,ux1,_,_,ut,utx,uyt,uy⟩ := hu
  unfold Z
  rw [h1,h2,h4]
  constructor
  · intro h
    rw [h]
    refine ⟨?_,?_,?_,ux1,IsUnit.sub_iff.mp uyt,IsUnit.sub_iff.mp utx⟩ <;> simp
  rintro ⟨ha,hb,hc,_⟩
  have e1 := (((IsUnit.sub_iff.mp ut).neg.mul (IsUnit.sub_iff.mp uyt)).mul_right_inj).mp
    (ha.trans (mul_zero _).symm)
  have e2 := ((ux.neg.mul (IsUnit.sub_iff.mp utx)).mul_right_inj).mp
    (hb.trans (mul_zero _).symm)
  have e3 := (((uy.mul uyt).mul utx).mul_right_inj).mp (hc.trans (mul_zero _).symm)
  have d : θ C 1 = 0 := by
    linear_combination e2 - t*e1 + t*(x-1)*sumθ - t*(x-1)*e3
  have a : θ C 0 = 0 := by
    apply ux1.mul_right_inj.mp
    rw [mul_zero]
    linear_combination e1 + d
  have b : θ C 2 = 0 := by linear_combination sumθ - d - a - e3
  funext i
  fin_cases i
  · exact a
  · exact d
  · exact b
  · exact e3

variable [Algebra ℚ R] {C : Chart R} {t x y : R}

theorem unitcast (n : ℤ) (h : n ≠ 0) : IsUnit (n:R) := by
  have hu : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast h)
  simpa using hu.map (algebraMap ℚ R)

omit [Algebra ℚ R] in
theorem smap (b : A) : (s b : R) = ((s b : ℤ) : R) := by
  fin_cases b <;> norm_num [s]

theorem upper (hn : Nest C) (hc : θ C = 0) (a : A) (ha : ¬ S a ⊆ S 4) :
    IsUnit (tot C a) := by
  have bad : ∀ b : A, ¬ S b ⊆ S 4 → b ≠ 9 →
      (∑ c : A, if S c ⊆ S b then (s c : ℤ) else 0) ≠ 0 := by decide
  induction d : 5 - (S a).card using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases top : a = 9
    · subst a
      unfold tot
      rw [(hn.1 9).2]
      exact isUnit_one
    have dg := sup_dvd hn s hc a (fun b hb => ih (5 - (S b).card)
      (by have h1 := card_lt_card hb
          have h2 : (S b).card ≤ 4 := card_le_univ _
          omega) b (fun u => ha (hb.1.trans u)) rfl)
    apply isUnit_of_dvd_unit dg
    have g := unitcast (R:=R) _ (bad a ha top)
    push_cast at g
    simp_rw [smap (R:=R)]
    exact g

theorem low (hn : Nest C) (hc : θ C = 0) (i : I) (hi : i ∈ S 4) :
    IsUnit (C 4 i) := by
  have u : (s (l i) : ℤ) ≠ 0 := by fin_cases i <;> decide
  have hu : IsUnit (s (l i) : R) := by rw [smap];exact unitcast _ u
  apply isUnit_of_dvd_unit _ hu
  have eq : (s (l i) : R) = (s (l i) : R) - ∑ a : A, s a * C a i := by
    have g : (∑ a : A, s a * C a i) = 0 := congrFun hc i
    rw [g,sub_zero]
  have e : s (l i) - ∑ a : A, s a * C a i =
      ∑ a : A, ((if l i = a then (s (l i) : R) else 0) - s a * C a i) := by
    rw [sum_sub_distrib]; simp
  rw [eq,e]
  apply Finset.dvd_sum
  intro a _
  by_cases q : l i = a
  · subst a
    simp [single hn,Pi.basisFun_apply]
  rw [ite_eq_right q,zero_sub]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  by_cases m : i ∈ S a
  · by_cases ha : S a ⊆ S 4
    · have sieve : ∀ (j : I) (b : A), j ∈ S b → S b ⊆ S 4 → l j = b ∨ b = 4 := by decide
      rw [(sieve i a m ha).resolve_left q]
    apply (upper hn hc a ha).dvd_mul_left.mp
    rw [← root hn a i m,root hn 4 i hi]
    exact dvd_mul_left _ _
  rw [(hn.1 a).1 i m]
  exact dvd_zero _

theorem fromZ (hz : Z t x y) : U t x y := by
  rcases hz with ⟨h1,h2,h4,ux,uy,uv⟩
  unfold f1 at h1
  unfold f2 at h2
  unfold f4 at h4
  have a : IsUnit (2:R) := by simpa using unitcast (R:=R) 2 (by decide)
  have b : IsUnit (4:R) := by simpa using unitcast (R:=R) 4 (by decide)
  have c : IsUnit (8:R) := by simpa using unitcast (R:=R) 8 (by decide)
  have d : IsUnit (36:R) := by simpa using unitcast (R:=R) 36 (by decide)
  have e : IsUnit (63:R) := by simpa using unitcast (R:=R) 63 (by decide)
  have uy' := IsUnit.sub_iff.mp uy
  have uv' := IsUnit.sub_iff.mp uv
  refine ⟨?_,ux,?_,?_,?_,uv',uy',?_⟩
  · apply isUnit_of_dvd_unit _ (a.mul uv)
    refine ⟨-((t*x-1-2*t)*(t*x-y)+t*(x-1)*(8*(t*x-y)-15*(t*x-1))),?_⟩
    linear_combination h2
  · apply IsUnit.sub_iff.mpr
    apply isUnit_of_dvd_unit _ ((c.mul ux).mul uv)
    refine ⟨-((x-2)*(t*x-y)+(x-1)*8*(t*x-y)-15*t*x*(x-1)),?_⟩
    linear_combination h2
  · apply isUnit_of_dvd_unit _ ((b.mul uy').mul uv')
    refine ⟨-(4*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)+70*y*(y-t*x)-15*y*(y-t)),?_⟩
    linear_combination h4
  · apply IsUnit.sub_iff.mpr
    apply isUnit_of_dvd_unit _ ((d.mul ux).mul uy)
    refine ⟨-((x-2)*(t-y)+36*(x-1)*(t-y)+70*t*(1-x)),?_⟩
    linear_combination h1
  · apply isUnit_of_dvd_unit _ ((e.mul uy').mul uv')
    refine ⟨-((4-63)*(y-t)*(y-t*x)+70*(y-t*x)*(y-1)-15*(y-t)*(y-1)),?_⟩
    linear_combination h4


theorem cover (hn : Nest C) (hc : θ C = 0) : ∃ t x y : R, J C t x y ∧ U t x y := by
  have h0 := low hn hc 0 (by decide)
  have h1 := low hn hc 1 (by decide)
  have z7 := upper hn hc 7 (by decide)
  have ha : tot C 7 = C 9 0 + C 9 1 + C 9 2 := by
    norm_num [tot,S]; ring
  rw [ha] at z7
  let x := Ring.inverse (C 4 0)
  let y := Ring.inverse (C 9 0+C 9 1+C 9 2)
  let t := y*C 9 0
  have hj : J C t x y := ⟨Ring.mul_inverse_cancel _ h0,Ring.mul_inverse_cancel _ z7,rfl⟩
  have ux : IsUnit x := (IsUnit.mul_iff.mp (show IsUnit (C 4 0 * x) by rw [hj.1]; exact isUnit_one)).2
  have uy : IsUnit y := (IsUnit.mul_iff.mp (show IsUnit ((C 9 0+C 9 1+C 9 2) * y) by
    rw [hj.2.1]; exact isUnit_one)).2
  have hz (a : A) (h : ¬ S a ⊆ S 4) : IsUnit (D t x y a) := by
    have q : D t x y a = y * tot C a := by
      unfold D tot
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [w,ite_eq_right h,outer hn hj]
    rw [q]
    exact uy.mul (upper hn hc a h)
  rw [Drows] at hz
  refine ⟨t,x,y,hj,ux,?_,hz 2 (by decide),hz 3 (by decide),hz 5 (by decide),
    hz 6 (by decide),hz 8 (by decide),uy⟩
  have e : x * C 4 1 = x-1 := inner hn hj 1 (by decide)
  rw [← e];exact ux.mul h1

end
end OrbitSix


namespace OrbitSix
open Finset
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 5000
abbrev V := Fin 5
abbrev Perm := Equiv.Perm V
def E : V → V → A :=
  ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
def L : A → V := ![0,1,2,3,0,1,2,0,1,0]
def H : A → V := ![1,2,3,4,2,3,4,3,4,4]
def inside (a : A) (i : V) : Prop := L a ≤ i ∧ i ≤ H a
instance (a : A) (i : V) : Decidable (inside a i) := by unfold inside;infer_instance
def Exceptional (σ : Perm) (a : A) : Prop :=
  (a = 4 ∨ a = 5 ∨ a = 6) ∧ ∀ i : V, inside a i ↔ (σ i).val < 3
def wt (i j : V) : ℤ := s (E i j)
def wz (σ : Perm) (a : A) : ℤ := wt (σ (L a)) (σ (H a))
def M (σ : Perm) (a : A) := ∑ b : A, if S b ⊆ S a then wz σ b else 0
theorem pair : ∀ i j : V, i ≠ j → wt i j ≠ 0 := by decide
theorem triple : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
    wt i j + wt j k + wt i k = 0 → ∀ p : V, (p=i ∨ p=j ∨ p=k) ↔ p.val < 3 := by decide
theorem quadruple : ∀ i j k m : V, i ≠ j → i ≠ k → i ≠ m → j ≠ k → j ≠ m → k ≠ m →
    wt i j + wt j k + wt k m + wt i k + wt j m + wt i m ≠ 0 := by decide

theorem criterion (σ : Perm) (a : A) (ha : a ≠ 9) (h : M σ a = 0) :
    Exceptional σ a := by
  have distinct (i j : V) (e : i ≠ j) : σ i ≠ σ j := σ.injective.ne e
  fin_cases a
  · have g : wt (σ 0) (σ 1) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 0) = {0} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 0), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (pair _ _ (distinct 0 1 (by decide)) g).elim
  · have g : wt (σ 1) (σ 2) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 1) = {1} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 1), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (pair _ _ (distinct 1 2 (by decide)) g).elim
  · have g : wt (σ 2) (σ 3) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 2) = {2} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 2), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (pair _ _ (distinct 2 3 (by decide)) g).elim
  · have g : wt (σ 3) (σ 4) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 3) = {3} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 3), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (pair _ _ (distinct 3 4 (by decide)) g).elim
  · have g : wt (σ 0) (σ 1) + wt (σ 1) (σ 2) + wt (σ 0) (σ 2) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 4) = {0,1,4} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 4), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    have q := triple _ _ _ (distinct 0 1 (by decide)) (distinct 0 2 (by decide)) (distinct 1 2 (by decide)) g
    refine ⟨by decide,fun p => ?_⟩
    have r : ∀ x : V, inside 4 x ↔ x=0 ∨ x=1 ∨ x=2 := by decide
    rw [← q (σ p),σ.injective.eq_iff,σ.injective.eq_iff,σ.injective.eq_iff]
    exact r p
  · have g : wt (σ 1) (σ 2) + wt (σ 2) (σ 3) + wt (σ 1) (σ 3) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 5) = {1,2,5} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 5), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    have q := triple _ _ _ (distinct 1 2 (by decide)) (distinct 1 3 (by decide)) (distinct 2 3 (by decide)) g
    refine ⟨by decide,fun p => ?_⟩
    have r : ∀ x : V, inside 5 x ↔ x=1 ∨ x=2 ∨ x=3 := by decide
    rw [← q (σ p),σ.injective.eq_iff,σ.injective.eq_iff,σ.injective.eq_iff]
    exact r p
  · have g : wt (σ 2) (σ 3) + wt (σ 3) (σ 4) + wt (σ 2) (σ 4) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 6) = {2,3,6} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 6), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    have q := triple _ _ _ (distinct 2 3 (by decide)) (distinct 2 4 (by decide)) (distinct 3 4 (by decide)) g
    refine ⟨by decide,fun p => ?_⟩
    have r : ∀ x : V, inside 6 x ↔ x=2 ∨ x=3 ∨ x=4 := by decide
    rw [← q (σ p),σ.injective.eq_iff,σ.injective.eq_iff,σ.injective.eq_iff]
    exact r p
  · have g : wt (σ 0) (σ 1) + wt (σ 1) (σ 2) + wt (σ 2) (σ 3) + wt (σ 0) (σ 2) + wt (σ 1) (σ 3) + wt (σ 0) (σ 3) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 7) = {0,1,2,4,5,7} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 7), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (quadruple _ _ _ _ (distinct 0 1 (by decide)) (distinct 0 2 (by decide))
      (distinct 0 3 (by decide)) (distinct 1 2 (by decide)) (distinct 1 3 (by decide))
      (distinct 2 3 (by decide)) g).elim
  · have g : wt (σ 1) (σ 2) + wt (σ 2) (σ 3) + wt (σ 3) (σ 4) + wt (σ 1) (σ 3) + wt (σ 2) (σ 4) + wt (σ 1) (σ 4) = 0 := by
      unfold M at h
      have z : (univ.filter fun b : A => S b ⊆ S 8) = {1,2,3,5,6,8} := by decide
      rw [← sum_filter] at h
      change ∑ b ∈ univ.filter (fun b : A => S b ⊆ S 8), wz σ b = 0 at h
      rw [z] at h
      simpa [wz,L,H,add_assoc] using h
    exact (quadruple _ _ _ _ (distinct 1 2 (by decide)) (distinct 1 3 (by decide))
      (distinct 1 4 (by decide)) (distinct 2 3 (by decide)) (distinct 2 4 (by decide))
      (distinct 3 4 (by decide)) g).elim
  · exact (ha rfl).elim

theorem uniqueExc {σ : Perm} {a b : A} (h : Exceptional σ a) (k : Exceptional σ b) : a=b := by
  have e : ∀ i j : A, (∀ p : V, inside i p ↔ inside j p) → i=j := by decide
  exact e a b fun p => (h.2 p).trans (k.2 p).symm

variable {R : Type} [CommRing R] {C : Chart R} {t x y : R}
def order (σ : Perm) (i : I) := E (σ i.castSucc) (σ i.succ)
def F (C : Chart R) (a : A) (p : V) : I → R :=
    fun i => if i.val < p.val then C a i else 0

theorem delta (hn : Nest C) (a : A) (p q : V) (hp : inside a p) (hq : inside a q) (lt : p<q)
    (Y : Submodule R (I → R)) (h : C (E p q) ∈ Y) :
    F C a q - F C a p ∈ Y := by
  have inc : ∀ (b : A) (u v : V), inside b u → inside b v → u<v → S (E u v) ⊆ S b := by decide
  have mem : ∀ (u v : V) (i : I), u<v → (i ∈ S (E u v) ↔ u.val ≤ i.val ∧ i.val < v.val) := by decide
  obtain ⟨z,hz⟩ := hn.2 _ _ (inc a p q hp hq lt)
  have g : F C a q - F C a p = z • C (E p q) := by
    funext i
    simp only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i ∈ S (E p q)
    · have k := (mem p q i lt).mp hi
      rw [ite_eq_left k.2,ite_eq_right (not_lt.mpr k.1),sub_zero,hz i hi]
    rw [(hn.1 _).1 _ hi,mul_zero]
    have k := mt (mem p q i lt).mpr hi
    have g : i.val < q.val ↔ i.val < p.val := by
      have lt' : p.val < q.val := lt
      omega
    simp only [g,sub_self]
  rw [g]
  exact Y.smul_mem z h

theorem delta' (hn : Nest C) (a : A) (p q : V) (hp : inside a p) (hq : inside a q)
    (Y : Submodule R (I → R)) (h : C (E p q) ∈ Y) :
    F C a q - F C a p ∈ Y := by
  rcases lt_trichotomy p q with x|x|x
  · exact delta hn a p q hp hq x Y h
  · rw [x,sub_self]; exact Y.zero_mem
  have sym : ∀ u v : V, E u v = E v u := by decide
  rw [sym] at h
  rw [← neg_sub]
  exact Y.neg_mem (delta hn a q p hq hp x Y h)

theorem gen (hn : Nest C) (σ : Perm) (a : A) (ha : a = 9 ∨ Exceptional σ a)
    (Y : Submodule R (I → R)) (hY : ∀ i, C (order σ.symm i) ∈ Y)
    (i : I) (hi : i ∈ S a) (hu : IsUnit (C a i)) : Pi.basisFun R I i ∈ Y := by
  have ins (j : V) : inside a (σ.symm j) ↔ (a = 9 ∨ j.val < 3) := by
    rcases ha with h|h
    · rw [h]; simp [show ∀ p : V, inside 9 p by decide]
    have hn9 : a ≠ 9 := by rcases h.1 with rfl|rfl|rfl <;> decide
    rw [h.2,σ.apply_symm_apply,or_iff_right hn9]
  let f := fun j : V => F C a (σ.symm j)
  have step (j : I) (hj : a=9 ∨ j.val < 2) : f j.succ - f j.castSucc ∈ Y :=
    delta' hn _ _ _ ((ins _).mpr (hj.imp_right (fun h => by change j.val < 3; omega)))
      ((ins _).mpr (hj.imp_right (fun h => by change j.val + 1 < 3; omega))) Y (hY j)
  have path (p : V) (hp : inside a p) : F C a p - f 0 ∈ Y := by
    have g : a = 9 ∨ (σ p).val < 3 := (ins (σ p)).mp (by rwa [σ.symm_apply_apply])
    have e (i j : V) (u : f i - f j ∈ Y) (v : f j - f 0 ∈ Y) : f i - f 0 ∈ Y := by
      have k := Y.add_mem u v
      rwa [sub_add_sub_cancel] at k
    have h1 : f 1 - f 0 ∈ Y := step 0 (Or.inr (by decide))
    have h2 : f 2 - f 0 ∈ Y := e 2 1 (step 1 (Or.inr (by decide))) h1
    have h3 (u : a=9) : f 3 - f 0 ∈ Y := e 3 2 (step 2 (.inl u)) h2
    have h4 (u : a=9) : f 4 - f 0 ∈ Y := e 4 3 (step 3 (.inl u)) (h3 u)
    rw [show F C a p = f (σ p) by simp [f]]
    generalize σ p = j at *
    fin_cases j
    · change f 0 - f 0 ∈ Y
      rw [sub_self]; exact Y.zero_mem
    · exact h1
    · exact h2
    · exact h3 (g.resolve_right (by decide))
    · exact h4 (g.resolve_right (by decide))
  have ends : ∀ (b : A) (j : I), j ∈ S b → inside b j.castSucc ∧ inside b j.succ := by decide
  have d := (ends a i hi)
  have eq : F C a i.succ - F C a i.castSucc = (C a i) • Pi.basisFun R I i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [F,Pi.basisFun_apply]
    have hh : j.val ≠ i.val := fun u => h (Fin.ext u)
    simp [F,Pi.basisFun_apply,le_iff_lt_or_eq,h,hh]
  have k := Y.sub_mem (path _ d.2) (path _ d.1)
  rw [sub_sub_sub_cancel_right,eq] at k
  have w := Y.smul_mem (Ring.inverse (C a i)) k
  rwa [smul_smul,Ring.inverse_mul_cancel _ hu,one_smul] at w

def W (σ : Perm) (a : A) : R := s (E (σ (L a)) (σ (H a)))
variable [Algebra ℚ R] {σ : Perm}

theorem high (hn : Nest C) (hc : ∀ i : I, (∑ a : A, W σ a * C a i) = 0)
    (a : A) (ha : ∀ b : A, Exceptional σ b → ¬ S a ⊆ S b) : IsUnit (tot C a) := by
  induction d : 5 - (S a).card using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases top : a = 9
    · subst a
      unfold tot
      rw [(hn.1 9).2]
      exact isUnit_one
    have dg := sup_dvd hn (W σ) (funext hc) a (fun b hb => ih (5 - (S b).card)
      (by have h1 := card_lt_card hb
          have h2 : (S b).card ≤ 4 := card_le_univ _
          omega) b (fun c g u => ha c g (hb.1.trans u)) rfl)
    apply isUnit_of_dvd_unit dg
    have g := unitcast (R:=R) (M σ a) (fun z => ha a (criterion σ a top z) (Subset.refl _))
    unfold M wz wt at g
    push_cast at g
    unfold W
    simp_rw [smap (R:=R)]
    exact g

theorem lowExc (hn : Nest C) (hc : ∀ i : I, (∑ a : A, W σ a * C a i) = 0)
    (a : A) (ha : Exceptional σ a) (i : I) (hi : i ∈ S a) : IsUnit (C a i) := by
  have ne : ∀ j : I, L (l j) ≠ H (l j) := by decide
  have hu : IsUnit (W σ (l i) : R) := by
    unfold W
    rw [smap]
    exact unitcast _ (pair _ _ (σ.injective.ne (ne i)))
  apply isUnit_of_dvd_unit _ hu
  have eq : (W σ (l i) : R) = (W σ (l i) : R) - ∑ b : A, W σ b * C b i := by rw [hc,sub_zero]
  have e : W σ (l i) - ∑ b : A, W σ b * C b i =
      ∑ b : A, ((if l i = b then (W σ (l i) : R) else 0) - W σ b * C b i) := by
    rw [sum_sub_distrib]; simp
  rw [eq,e]
  apply Finset.dvd_sum
  intro b _
  by_cases q : l i = b
  · subst b
    simp [single hn,Pi.basisFun_apply]
  rw [ite_eq_right q,zero_sub]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  by_cases m : i ∈ S b
  · by_cases hb : S b ⊆ S a
    · have sieve : ∀ (c : A), (c=4 ∨ c=5 ∨ c=6) → ∀ (j : I) (u : A),
          j ∈ S u → S u ⊆ S c → l j = u ∨ u = c := by decide
      rw [(sieve a ha.1 i b m hb).resolve_left q]
    have hz : ∀ c : A, Exceptional σ c → ¬ S b ⊆ S c := fun c h => (uniqueExc ha h) ▸ hb
    apply (high hn hc b hz).dvd_mul_left.mp
    rw [← root hn b i m,root hn a i hi]
    exact dvd_mul_left _ _
  rw [(hn.1 b).1 i m]
  exact dvd_zero _

theorem coverage (hn : Nest C) (hc : ∀ i : I, (∑ a : A, W σ a * C a i) = 0) :
    IsUnit (Matrix.of (fun i : I => C (order σ.symm i))).det := by
  let f : I → I → R := fun i => C (order σ.symm i)
  let Y := LinearMap.range (Fintype.linearCombination R f)
  have hY (i : I) : C (order σ.symm i) ∈ Y := by
    refine ⟨Pi.basisFun R I i,?_⟩
    rw [Fintype.linearCombination_apply]
    simp [Pi.basisFun_apply,Pi.single_apply,f]
  have hb (i : I) : Pi.basisFun R I i ∈ Y := by
    by_cases h : ∃ b : A, Exceptional σ b ∧ i ∈ S b
    · obtain ⟨b,u,v⟩ := h
      exact gen hn σ b (.inr u) Y hY i v (lowExc hn hc b u i v)
    have g := high hn hc (l i) (fun b hp ht => h ⟨b,hp,ht (by rw [ls];simp)⟩)
    rw [tot,ls,sum_singleton] at g
    exact gen hn σ 9 (.inl rfl) Y hY i (mem_univ _) g
  choose d hd using (show ∀ i : I, ∃ v : I → R,
    Fintype.linearCombination R f v = Pi.basisFun R I i from hb)
  have inv : Matrix.of d * Matrix.of f = 1 := by
    ext i j
    have k := congrFun (hd i) j
    rw [Fintype.linearCombination_apply,Finset.sum_apply] at k
    simpa [Pi.basisFun_apply,Pi.single_apply,Matrix.mul_apply,Matrix.one_apply,eq_comm] using k
  apply isUnit_of_dvd_one
  refine ⟨(Matrix.of d).det,?_⟩
  change 1 = (Matrix.of f).det * _
  rw [mul_comm,← Matrix.det_mul,inv,Matrix.det_one]
omit [Algebra ℚ R] in
theorem words (hu : U t x y) (hg : G C t x y) :
    (∀ r : I → A, (∀ i j : I, S (r i) ⊆ S 4 → S (r j) ⊆ S 4 → i = j) →
      t ∣ (Matrix.of (fun i : I => C (r i))).det) ∧
    (Matrix.of (fun i : I => C ((![9,1,2,3] : I → A) i))).det = C 9 0 := by
  constructor
  · intro r hr
    rw [Matrix.det_apply']
    apply Finset.dvd_sum
    intro π _
    apply dvd_mul_of_dvd_right
    have one (j : I) (m : j ∈ S 4) (k : ¬ S (r (π j)) ⊆ S 4) :
        t ∣ ∏ i : I, C (r (π i)) i := by
      exact dvd_trans ((face hu hg).1 _ k _ m)
        (Finset.dvd_prod_of_mem (fun i => C (r (π i)) i) (mem_univ j))
    by_cases h : S (r (π 0)) ⊆ S 4
    · exact one 1 (by decide) fun z => (by decide : (0 : I) ≠ 1) (π.injective (hr _ _ h z))
    exact one 0 (by decide) h
  let r : I → A := ![9,1,2,3]
  let T := Matrix.of (fun i : I => C (r i))
  have m : ∀ i : I, i ≠ 0 → r i = l i := by decide
  have nz (i j : I) (hi : i ≠ 0) : T i j = if j=i then 1 else 0 := by
    change C (r i) j = _
    rw [m i hi,single (GN hu hg)]
    simp [Pi.basisFun_apply,Pi.single_apply]
  have tri : T.IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [nz i j (by intro u; subst i; exact (not_lt_of_ge (Fin.zero_le j)) h),ite_eq_right (ne_of_lt h)]
  change T.det = C 9 0
  rw [Matrix.det_of_isUpperTriangular tri,Fin.prod_univ_four,nz 1 1 (by decide),
    nz 2 2 (by decide),nz 3 3 (by decide)]
  simp [T,r]

end
end OrbitSix

namespace OrbitSix
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
variable {R : Type} [CommRing R] {C : Chart R} {t x y : R}

def bound (a : A) : ℕ := if S a ⊆ S 4 then 0 else 1
def num (r : I → A) := ∑ i : I, bound (r i)
def dir (σ : Perm) (i : I) : R := if σ i.castSucc < σ i.succ then 1 else -1
def entry (a : A) (i : I) : R := if i ∈ S a then 1 else 0
def numEntry (t x y : R) (a : A) (i : I) := if i ∈ S a then w t x y a i else 0

theorem minNum (σ : Perm) : 2 ≤ num (order σ) := by
  let hit := fun (u v : V) (j : I) => if j.castSucc = u ∨ j.castSucc = v ∨ j.succ = u ∨ j.succ = v then 1 else (0 : ℕ)
  have h : ∀ u v : V, u ≠ v → 2 ≤ ∑ j : I, hit u v j := by decide
  have ok : ∀ p q : V, p ≠ q → S (E p q) ⊆ S 4 → p.val < 3 ∧ q.val < 3 := by decide
  refine (h (σ.symm 3) (σ.symm 4) (σ.symm.injective.ne (by decide))).trans (Finset.sum_le_sum ?_)
  intro j _
  unfold bound hit order
  split
  · next e =>
    have g : ¬ S (E (σ j.castSucc) (σ j.succ)) ⊆ S 4 := by
      intro hh
      have hj : ∀ k : I, k.castSucc ≠ k.succ := by decide
      have k := ok _ _ (σ.injective.ne (hj j)) hh
      rcases e with e|e|e|e <;> rw [e, σ.apply_symm_apply] at k
      · exact (by decide : ¬ (3:V).val < 3) k.1
      · exact (by decide : ¬ (4:V).val < 3) k.1
      · exact (by decide : ¬ (3:V).val < 3) k.2
      · exact (by decide : ¬ (4:V).val < 3) k.2
    rw [ite_eq_right g]
  · exact Nat.zero_le _

theorem four (r : I → A) (t x y : R) (π : Equiv.Perm I) :
    (∏ j : I, numEntry t x y (r (π j)) j) =
      (t^(num r - 2)*(x-1)*(1-t*x)*(y-1)) * ∏ j : I, (entry (r (π j)) j : R) := by
  have deg : num r = bound (r (π 0)) + bound (r (π 1)) + bound (r (π 2)) + bound (r (π 3)) := by
    unfold num
    rw [← Equiv.sum_comp π (fun i => bound (r i)), Fin.sum_univ_four]
  rw [Fin.prod_univ_four,Fin.prod_univ_four,deg]
  generalize r (π 0) = a
  generalize r (π 1) = b
  generalize r (π 2) = c
  generalize r (π 3) = d
  have e0 : numEntry t x y a 0 = t^bound a * entry a 0 := by
    by_cases h : S a ⊆ S 4 <;> by_cases m : (0:I) ∈ S a <;> simp [numEntry,w,bound,entry,h,m]
  have e1 : numEntry t x y b 1 = t^bound b * (x-1) * entry b 1 := by
    by_cases h : S b ⊆ S 4 <;> by_cases m : (1:I) ∈ S b <;> simp [numEntry,w,bound,entry,h,m]
  by_cases hc : (2:I) ∈ S c
  · by_cases hd : (3:I) ∈ S d
    · have u : ¬ S c ⊆ S 4 := fun s => (by decide : (2:I) ∉ S 4) (s hc)
      have v : ¬ S d ⊆ S 4 := fun s => (by decide : (3:I) ∉ S 4) (s hd)
      rw [e0,e1,show bound c=1 by simp [bound,u],show bound d=1 by simp [bound,v],
        show bound a+bound b+1+1-2 = bound a+bound b by omega,pow_add]
      simp [numEntry,w,hc,hd,u,v,entry]
      ring
    simp [numEntry,entry,hd]
  simp [numEntry,entry,hc]

def steps : Matrix V V R :=
    Matrix.of (fun i j => if j ≤ i then 1 else 0)
def diff : Matrix V V R :=
    Matrix.of (fun i j => (if i=j then 1 else 0) - (if i.val=j.val+1 then 1 else 0))

theorem different (σ : Perm) (i : I) (j : V) :
    (diff * (steps.submatrix σ id) : Matrix V V R) i.succ j =
      (if j ≤ σ i.succ then 1 else 0) - (if j ≤ σ i.castSucc then 1 else 0) := by
  rw [Matrix.mul_apply]
  have e (k : V) : i.succ.val = k.val+1 ↔ i.castSucc=k := by
    change i.val + 1 = k.val+1 ↔ i.castSucc=k
    rw [Nat.add_right_cancel_iff,Fin.ext_iff]
    rfl
  simp only [diff, Matrix.of_apply, e, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem directed (σ : Perm) :
    (Matrix.of (fun i j : I => (dir σ i : R)*entry (order σ i) j)).det =
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) := by
  let A : Matrix V V R := diff * (steps.submatrix σ id)
  have d1 : (steps : Matrix V V R).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [steps,not_le.mpr h]
  have d2 : (diff : Matrix V V R).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have ne : i.val ≠ j.val + 1 := by have e : i.val < j.val := h; omega
    simp [diff,ne_of_lt h,ne]
  have d : A.det = (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) := by
    unfold A
    rw [Matrix.det_mul, Matrix.det_permute,
      Matrix.det_of_isLowerTriangular _ d1,Matrix.det_of_isLowerTriangular _ d2]
    simp [steps,diff]
  have a00 : A 0 0 = 1 := by
    simp [A,diff,steps,Matrix.mul_apply,show ∀ k : V, 0 ≤ k from fun _ => Fin.zero_le _]
  have a0 (i : I) : A i.succ 0 = 0 := by
    unfold A
    rw [different]
    simp
  have sub : A.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : I => (dir σ i : R)*entry (order σ i) j) := by
    ext i j
    change A i.succ j.succ = _
    unfold A
    rw [different]
    have g : ∀ (p q : V) (k : I), p ≠ q →
        (k ∈ S (E p q) ↔ (p < k.succ ∧ k.succ ≤ q) ∨ (q < k.succ ∧ k.succ ≤ p)) := by decide
    have v : ∀ i : I, i.castSucc ≠ i.succ := by decide
    have n := σ.injective.ne (v i)
    simp only [Matrix.of_apply,dir,entry,order,g _ _ _ n]
    rcases lt_or_gt_of_ne n with h|h
    · rcases le_or_gt j.succ (σ i.castSucc) with u|u
      · simp [h,u,u.trans h.le,not_lt_of_ge u,not_lt_of_ge (u.trans h.le)]
      rcases le_or_gt j.succ (σ i.succ) with w|w
      · simp [h,u,w,not_lt_of_ge w,not_le_of_gt u]
      simp [h,w,not_le_of_gt w,not_le_of_gt u]
    · rcases le_or_gt j.succ (σ i.succ) with u|u
      · simp [not_lt_of_ge h.le,u,u.trans h.le,not_lt_of_ge u,not_lt_of_ge (u.trans h.le)]
      rcases le_or_gt j.succ (σ i.castSucc) with w|w
      · simp [not_lt_of_ge h.le,u,w,not_lt_of_ge w,not_le_of_gt u]
      simp [not_lt_of_ge h.le,w,not_le_of_gt w,not_le_of_gt u]
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ] at d
  simpa [a00,a0,Fin.succAbove_zero,sub] using d

theorem scaled (r : I → A) (hg : G C t x y) :
    (∏ i : I, D t x y (r i)) * (Matrix.of (fun i : I => C (r i))).det =
      (t^(num r - 2)*(x-1)*(1-t*x)*(y-1)) *
      (Matrix.of (fun i j : I => (entry (r i) j : R))).det := by
  rw [← Matrix.det_mul_column,Matrix.det_apply',Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Matrix.of_apply]
  have hh (j : I) : D t x y (r (π j)) * C (r (π j)) j = numEntry t x y (r (π j)) j := hg _ _
  simp_rw [hh]
  rw [four,mul_left_comm]

theorem pathSign (σ : Perm) (hu : U t x y) (hg : G C t x y) :
    let r := order σ
    let f := fun j : I => (dir σ j : R) * D t x y (r j)
    2 ≤ num r ∧ IsUnit (∏ j : I, f j) ∧
    (∏ j : I, f j) * (Matrix.of (fun i : I => C (r i))).det =
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * (t^(num r - 2)*(x-1)*(1-t*x)*(y-1)) := by
  intro r f
  refine ⟨minNum σ,?_,?_⟩
  · simp only [f,Finset.prod_mul_distrib]
    have u (j : I) : IsUnit (dir σ j : R) := by unfold dir;split <;> simp
    have pr (v : I → R) (h : ∀ i, IsUnit (v i)) : IsUnit (∏ i : I, v i) := by
      rw [Fin.prod_univ_four];exact (((h 0).mul (h 1)).mul (h 2)).mul (h 3)
    exact (pr _ u).mul (pr _ fun j => Du hu (r j))
  have det := directed (R:=R) σ
  have eq : (∏ i : I, (dir σ i : R)) *
      (Matrix.of (fun i j : I => (entry (r i) j : R))).det =
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) := by
    rw [← Matrix.det_mul_column]
    exact det
  unfold f
  rw [prod_mul_distrib,mul_assoc,scaled r hg,← eq]
  ring

end
end OrbitSix

open OrbitSix

set_option maxHeartbeats 2000000 in
theorem Conway.Proofs.sixPointIntervalChart :
    Conway.Targets.logarithmicPathChart → Conway.Targets.intervalPivotAtlas →
    Conway.Targets.sixPointIntervalChart := by
  intro path pivot R _ _ S₀ l₀ s₀ B₀ N₀ θ₀ U₀ G₀ J₀ f₁ f₂ f₄ Z₀ e p E₀ L₀ H₀ W₀ word u₀ v₀ k₀ h₀
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · norm_num [k₀,Fin.sum_univ_succ]
    · norm_num [k₀,u₀,Fin.sum_univ_succ]
    · norm_num [k₀,v₀,Fin.sum_univ_succ]
    · norm_num [k₀,u₀,v₀,Fin.sum_univ_succ]
    intro a
    refine ⟨smap a,?_⟩
    fin_cases a <;> norm_num [h₀,u₀,v₀,H₀,L₀,k₀]
  · intro σ C hn hc
    exact coverage (σ:=σ) ((nest_iff pivot C).mpr hn) hc
  · intro C t x y hu hg
    have z := words (C:=C) (t:=t) (x:=x) (y:=y) hu hg
    refine ⟨z.1,z.2,?_⟩
    intro σ
    have hh := pathSign (C:=C) (t:=t) (x:=x) (y:=y) σ hu hg
    simp only [Drows] at hh
    exact hh
  · intro C
    let P := (Pi.basisFun R I).det.compLinearMap (Fintype.linearCombination R C)
    have eP (v : I → A → R) : P v = (Matrix.of (fun i => ∑ a : A, v i a • C a)).det := by
      rw [← Pi.basisFun_det_apply]
      simp only [P,AlternatingMap.compLinearMap_apply,Fintype.linearCombination_apply]
    refine ⟨P,eP,?_⟩
    intro Q h
    ext v
    exact (h v).trans (eP v).symm
  · intro b P C
    have he := path R I A OrbitSix.S l b P C ls nemp decS
    refine he.trans ?_
    have hf : (∑ a : A, b a • C a) = 0 ↔ ∀ i : I, (∑ a : A, b a * C a i) = 0 := by
      simp [funext_iff,Finset.sum_apply]
    exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,hf.mp h.2.2.2.1,h.2.2.2.2⟩,fun h =>
      ⟨single ((nest_iff pivot C).mpr h.1),h.1.1,h.1.2,hf.mpr h.2.1,h.2.2⟩⟩
  · intro C hn hc
    have n := (nest_iff pivot C).mpr hn
    obtain ⟨t,x,y,hj,hu⟩ := cover n hc
    have g := JG n hj
    refine ⟨t,x,y,hj,hu,g,(vanish hu g).mp hc,?_⟩
    intro t' x' y' k
    have ex := (IsUnit.of_mul_eq_one x hj.1).mul_right_inj.mp (k.1.trans hj.1.symm)
    have ey := (IsUnit.of_mul_eq_one y hj.2.1).mul_right_inj.mp (k.2.1.trans hj.2.1.symm)
    exact ⟨by rw [k.2.2,ey,hj.2.2],ex,ey⟩
  · intro t x y
    refine ⟨?_,?_⟩
    swap
    · rintro ⟨hu,C,⟨hn,hc,hj⟩,_⟩
      exact (vanish hu (JG ((nest_iff pivot C).mpr hn) hj)).mp hc
    intro hz
    have hu := fromZ hz
    obtain ⟨C,g,k⟩ := existsG hu
    exact ⟨hu,C,⟨(nest_iff pivot C).mp (GN hu g),(vanish hu g).mpr hz,GJ g⟩,
      fun D h => k D (JG ((nest_iff pivot D).mpr h.1) h.2.2)⟩
  intro C t x y hu
  refine ⟨⟨fun g => ⟨(nest_iff pivot C).mp (GN hu g),GJ g⟩,fun h =>
    JG ((nest_iff pivot C).mpr h.1) h.2⟩,?_⟩
  intro g
  obtain ⟨e1,e2,e4⟩ := rows hu g
  exact ⟨vanish hu g,e1,e2,e4,face hu g⟩

