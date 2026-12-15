import ConwayLane.DoubleCopy.Lemmas

namespace AxJets50

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

private def G (z u v : ι → F) (w : ι → ι → F) (i : ι) : F :=
  u i / z i + v i / (z i - 1) + ∑ j ∈ Finset.univ.erase i, w i j / (z i - z j)

private def H (z u v : ι → F) (w : ι → ι → F) (i j : ι) : F :=
  if i = j then -(u i / (z i)^2 + v i / (z i - 1)^2) -
    ∑ k ∈ Finset.univ.erase i, w i k / (z i - z k)^2
  else w i j / (z i - z j)^2

private theorem at_pin (x u v p q : F) (h : x ≠ 0) (h' : x ≠ 1) :
    (u / x + v / (x-1) = p ∧ -(u / x^2 + v / (x-1)^2) = q) ↔
    (u = x^2*(p+(x-1)*q) ∧ v = -(x-1)^2*(p+x*q)) := by
  have h1 := sub_ne_zero.mpr h'
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> ring

private theorem one_mark (x : ι → F) (hx : Function.Injective x ∧ ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (g : ι → F) (h : ι → ι → F) (hh : ∀ i j, h i j = h j i) :
    ∃! p : (ι → F) × (ι → F) × (ι → ι → F),
      (∀ i, p.2.2 i i = 0) ∧ (∀ i j, p.2.2 i j = p.2.2 j i) ∧
      G x p.1 p.2.1 p.2.2 = g ∧ H x p.1 p.2.1 p.2.2 = h := by
  let w : ι → ι → F := fun i j => h i j * (x i - x j)^2
  let p : ι → F := fun i => g i - ∑ j ∈ Finset.univ.erase i, w i j / (x i - x j)
  let q : ι → F := fun i => h i i + ∑ j ∈ Finset.univ.erase i, w i j / (x i - x j)^2
  let u : ι → F := fun i => (x i)^2*(p i + (x i - 1)*q i)
  let v : ι → F := fun i => -(x i - 1)^2*(p i + x i*q i)
  have he (i : ι) := (at_pin (x i) (u i) (v i) (p i) (q i)
    (hx.2 i).1 (hx.2 i).2).mpr ⟨rfl,rfl⟩
  have sep (i j : ι) (ne : i ≠ j) : (x i - x j)^2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (hx.1.ne ne))
  refine ⟨(u,v,w),?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      simp [w]
    · intro i j
      change w i j = w j i
      dsimp only [w]
      rw [hh i j]
      ring
    · funext i
      change G x u v w i = g i
      unfold G
      rw [(he i).1]
      exact sub_add_cancel _ _
    · funext i j
      change H x u v w i j = h i j
      by_cases hne : i = j
      · subst j
        rw [H, ite_eq_left rfl, (he i).2]
        exact add_sub_cancel_right _ _
      · rw [H, ite_eq_right hne]
        exact mul_div_cancel_right₀ _ (sep i j hne)
  · rintro ⟨a,b,c⟩ ⟨hc,_,ga,hb⟩
    change G x a b c = g at ga
    change H x a b c = h at hb
    have CW : c = w := by
      funext i j
      by_cases hne : i = j
      · subst j
        rw [show c i i = 0 from hc i]
        simp [w]
      · have t := congrFun (congrFun hb i) j
        rw [H, ite_eq_right hne] at t
        exact (div_eq_iff (sep i j hne)).mp t
    subst c
    have D (i : ι) : a i = u i ∧ b i = v i := by
      apply (at_pin (x i) (a i) (b i) (p i) (q i) (hx.2 i).1 (hx.2 i).2).mp
      constructor
      · exact eq_sub_of_add_eq (congrFun ga i)
      · have h2 := congrFun (congrFun hb i) i
        rw [H, ite_eq_left rfl] at h2
        exact eq_add_of_sub_eq h2
    rw [show a = u from funext (fun i => (D i).1), show b = v from funext (fun i => (D i).2)]

private theorem separate (x y a b : F) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y)
    (h : a/x + b/y = 0) (k : a+b = 0) : a = 0 ∧ b = 0 := by
  have t : b = -a := by linear_combination k
  rw [t] at h
  field_simp at h
  have ha : a * (y-x) = 0 := by linear_combination h
  have z := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hne.symm)
  exact ⟨z, by rw [t,z,neg_zero]⟩

private theorem two_marks (x : ι → F) (hx : Function.Injective x ∧ ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (y : ι → F) (hy : Function.Injective y ∧ ∀ i, y i ≠ 0 ∧ y i ≠ 1)
    (xy : x ≠ y) (a b : ι → F)
    (r : ∀ (u v : ι → F) (w : ι → ι → F), (∀ i, w i i = 0) →
      (∀ i j, w i j = w j i) →
      (∑ i, (a i * G x u v w i + b i * G y u v w i)) = 0) :
    a = 0 ∧ b = 0 := by
  have first (i : ι) : a i / x i + b i / y i = 0 := by
    have e := r (fun t => if i=t then 1 else 0) 0 0 (fun _ => rfl) (fun _ _ => rfl)
    simp [G, Finset.sum_add_distrib, mul_ite, div_eq_mul_inv] at e
    simpa [div_eq_mul_inv] using e
  have second (i : ι) : a i / (x i-1) + b i / (y i-1) = 0 := by
    have e := r 0 (fun t => if i=t then 1 else 0) 0 (fun _ => rfl) (fun _ _ => rfl)
    simp [G, Finset.sum_add_distrib, mul_ite, div_eq_mul_inv] at e
    simpa [div_eq_mul_inv] using e
  have distinct (i : ι) (h : x i ≠ y i) : a i = 0 ∧ b i = 0 := by
    have t := first i
    have s := second i
    have x0 := (hx.2 i).1
    have y0 := (hy.2 i).1
    have x1 := sub_ne_zero.mpr (hx.2 i).2
    have y1 := sub_ne_zero.mpr (hy.2 i).2
    field_simp at t s
    exact separate _ _ _ _ x0 y0 h (first i) (by linear_combination t - s)
  obtain ⟨k,hk⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp xy
  have ak := (distinct k hk).1
  have bk := (distinct k hk).2
  have all (i : ι) : a i = 0 ∧ b i = 0 := by
    by_cases hi : x i = y i
    · have ik : i ≠ k := by rintro rfl; exact hk hi
      let w : ι → ι → F := fun j l =>
        if (i=j ∧ k=l) ∨ (i=l ∧ k=j) then 1 else 0
      have hw : ∀ j, w j j = 0 := by
        intro j
        dsimp [w]
        split
        · rename_i hp
          exfalso
          exact ik (hp.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))
        · rfl
      have sw : ∀ j l, w j l = w l j := by
        intro j l
        dsimp only [w]
        simp only [or_comm]
      have e := r 0 0 w hw sw
      rw [Finset.sum_eq_single i] at e
      · have ce (z : ι → F) : G z 0 0 w i = 1 / (z i - z k) := by
          simp [G,w,ik,ik.symm,ite_div,Finset.mem_erase]
        rw [ce,ce, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one] at e
        have s := first i
        rw [← hi, ← add_div] at s
        have plus := (div_eq_zero_iff.mp s).resolve_right (hx.2 i).1
        exact separate _ _ _ _ (sub_ne_zero.mpr (hx.1.ne ik))
          (sub_ne_zero.mpr (hy.1.ne ik)) (by rw [hi]; exact sub_right_injective.ne hk) e plus
      · intro j _ ji
        by_cases jk : j=k
        · simp [jk,ak,bk]
        · simp [G,w,ji.symm,Ne.symm jk]
      · simp
    · exact distinct i hi
  exact ⟨funext (fun i => (all i).1), funext (fun i => (all i).2)⟩
end AxJets50

theorem Conway.Proofs.scatteringInteriorJets : Conway.Targets.scatteringInteriorJets := by
  intro F ι _ _ _
  dsimp only
  intro x hx
  exact ⟨AxJets50.one_mark x hx, AxJets50.two_marks x hx⟩
