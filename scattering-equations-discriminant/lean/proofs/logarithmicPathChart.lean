import ConwayLane.DoubleCopy.Lemmas

namespace OrbitPath
open Function
variable {R ι κ M : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M]

private theorem expand (x : ι → R) :
    ∑ j : ι, x j • Pi.basisFun R ι j = x := by
  ext i
  simp [Pi.basisFun_apply, Pi.single_apply]

private theorem eval_basis (E : ι → M) (i : ι) :
    ∑ j : ι, Pi.basisFun R ι i j • E j = E i := by
  simp [Pi.basisFun_apply, Pi.single_apply]

variable (P : M [⋀^ι]→ₗ[R] R) (p : ι → M)

private theorem expansion_det (φ : M → ι → R) (hp : P p = 1)
    (h : ∀ x i v, P (update x i v) = ∑ j, φ v j * P (update x i (p j)))
    (x : ι → M) : P x = (Matrix.of (fun i => φ (x i))).det := by
  let L : (ι → R) →ₗ[R] M := {
    toFun := fun t => ∑ j : ι, t j • p j
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hL (t : ι → R) : L t = ∑ j : ι, t j • p j := rfl
  have he (y : ι → M) (i : ι) :
      P y = P (update y i (L (φ (y i)))) := by
    rw [hL, P.map_update_sum]
    simpa only [P.map_update_smul, smul_eq_mul, update_eq_self] using h y i (y i)
  have hf (S : Finset ι) :
      P x = P (fun i : ι => if i ∈ S then L (φ (x i)) else x i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let y := fun a : ι => if a ∈ S then L (φ (x a)) else x a
      rw [ih, he y i]
      congr 1
      ext a
      by_cases ha : a = i
      · subst a; simp [y,hi]
      · simp [ha,y]
  have hp' : P.compLinearMap L (Pi.basisFun R ι) = 1 := by
    rw [AlternatingMap.compLinearMap_apply]
    convert hp using 2
    ext i
    exact eval_basis p i
  have hdet : P.compLinearMap L = (Pi.basisFun R ι).det := by
    rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun R ι) (P.compLinearMap L), hp', one_smul]
  rw [← Pi.basisFun_det_apply, ← hdet, AlternatingMap.compLinearMap_apply]
  simpa using hf Finset.univ

private theorem repl (h : ∀ x i v,
    P (update x i v) = ∑ j, P (update p j v) * P (update x i (p j)))
    (v w : M) (i j : ι) (hne : i ≠ j) :
    P (update (update p i v) j w) =
    P (update p i v) * P (update p j w) - P (update p j v) * P (update p i w) := by
  have hs : P (update (update p i v) j (p i)) = -P (update p j v) := by
    rw [← P.map_swap (update p j v) hne]
    congr 1
    rw [Equiv.comp_swap_eq_update]
    ext k
    by_cases hk : k = j
    · subst k; simp [hne,hne.symm]
    by_cases hki : k = i
    · subst k; simp [hne]
    simp [hk,hki]
  rw [h]
  let Q := fun k => P (update p k w) * P (update (update p i v) j (p k))
  have he : ∑ k, Q k = ∑ k ∈ ({i,j} : Finset ι), Q k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have hz := P.map_update_self (update p i v) (Ne.symm hk.2)
    rw [update_of_ne hk.1] at hz
    simp [Q,hz]
  change ∑ k, Q k = _
  rw [he,Finset.sum_pair hne]
  have hj : P (update (update p i v) j (p j)) = P (update p i v) := by
    simpa only [update_of_ne hne.symm] using congrArg P (update_eq_self j (update p i v))
  dsimp [Q]
  rw [hs,hj]
  ring

variable (S : κ → Finset ι) (l : ι → κ) (C : κ → ι → R)

private def split (a b c : κ) := Disjoint (S a) (S b) ∧ S c = S a ∪ S b

private def prob (a : κ) := (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1

omit [Fintype ι] in
private theorem glue (a b c : κ) (h : split S a b c) (ha : prob S C a) (hb : prob S C b)
    (hm : ∀ i j : ι, (C a i - C c i)*(C b j - C c j) - (C a j - C c j)*(C b i - C c i) = 0) :
    C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b := by
  have hz : ∑ i ∈ S a, C b i = 0 := by
    exact Finset.sum_eq_zero fun i hi => hb.1 i (Finset.disjoint_left.mp h.1 hi)
  funext i
  have hi := Finset.sum_eq_zero (s := S a) (f := fun j => (C a i - C c i)*(C b j - C c j) -
      (C a j - C c j)*(C b i - C c i)) (fun j _ => hm i j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ha.2,hz] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hi

omit [Fintype ι] in
private theorem distribution (a b c : κ) (h : split S a b c) (ha : prob S C a)
    (hb : prob S C b) (t : R) (hc : C c = t • C a + (1-t) • C b) : prob S C c := by
  constructor
  · intro i hi
    rw [h.2,Finset.mem_union,not_or] at hi
    simp [hc,ha.1 i hi.1,hb.1 i hi.2]
  · have h1 : ∑ i ∈ S a, C b i = 0 :=
      Finset.sum_eq_zero fun i hi => hb.1 i (Finset.disjoint_left.mp h.1 hi)
    have h2 : ∑ i ∈ S b, C a i = 0 :=
      Finset.sum_eq_zero fun i hi => ha.1 i (Finset.disjoint_left.mp h.1.symm hi)
    rw [h.2,Finset.sum_union h.1,hc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.2,hb.2,h1,h2]
    ring

private theorem normalize (hl : ∀ i : ι, S (l i) = {i}) (hne : ∀ a : κ, (S a).Nonempty)
    (hdec : ∀ c : κ, (∃ i : ι, c = l i) ∨ ∃ a b : κ, split S a b c)
    (hbase : ∀ i, C (l i) = Pi.basisFun R ι i)
    (hm : ∀ a b c, split S a b c → ∀ i j : ι, (C a i - C c i)*(C b j - C c j) -
       (C a j - C c j)*(C b i - C c i) = 0) :
    ∀ a, prob S C a := by
  intro c
  induction hn : (S c).card using Nat.strong_induction_on generalizing c with
  | h n ih =>
    rcases hdec c with ⟨i,rfl⟩|⟨a,b,hs⟩
    · unfold prob
      simp [hl,hbase,Pi.basisFun_apply,Pi.single_apply]
      exact fun _ h h' => (h h').elim
    rw [hs.2, Finset.card_union_of_disjoint hs.1] at hn
    have pa := Finset.card_pos.mpr (hne a)
    have pb := Finset.card_pos.mpr (hne b)
    have ha := ih (S a).card (by omega) a rfl
    have hb := ih (S b).card (by omega) b rfl
    exact distribution S C a b c hs ha hb _ (glue S C a b c hs ha hb (hm _ _ _ hs))

private theorem exchange (T : (ι → R) [⋀^ι]→ₗ[R] R) (y : ι → ι → R) (i : ι) (v : ι → R) :
    T (update y i v) = ∑ j : ι, v j * T (update y i (Pi.basisFun R ι j)) := by
  conv_lhs => rw [← expand v]
  rw [T.map_update_sum]
  simp only [T.map_update_smul, smul_eq_mul]

end OrbitPath

open Function OrbitPath

theorem Conway.Proofs.logarithmicPathChart : Conway.Targets.logarithmicPathChart := by
  intro R ι κ _ _ _ _ _ S l s P C B e p f hl hne hdec
  have he (a : κ) : f (e a) = C a := eval_basis C a
  constructor
  · rintro ⟨hp,hc,hpku,htri,hbcj⟩
    have hbase (i : ι) : C (l i) = Pi.basisFun R ι i := by
      ext j
      rw [hc]
      change P (update p j (p i)) = _
      by_cases hij : j = i
      · subst j
        simp [hp,Pi.basisFun_apply]
      rw [P.map_update_self p hij]
      simp [Pi.basisFun_apply,hij]
    have hm (a b c : κ) (h : OrbitPath.split S a b c) (i j : ι) :
        (C a i - C c i)*(C b j - C c j) - (C a j - C c j)*(C b i - C c i) = 0 := by
      by_cases hij : i = j
      · subst j
        ring
      have z := htri a b c h p i j hij
      rw [repl P p hpku _ _ _ _ hij] at z
      simpa only [P.map_update_sub,← hc] using z
    have hb := OrbitPath.normalize S l C hl hne hdec hbase hm
    have hcoord (v : κ → R) (i : ι) : P (update p i v) = f v i := by
      conv_lhs => rw [← expand v]
      rw [P.map_update_sum]
      simp only [f, P.map_update_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc,e]
    refine ⟨hbase,hb,fun a b c h => glue S C a b c h (hb a) (hb b) (hm _ _ _ h),?_,?_⟩
    · ext i
      rw [← hcoord, hbcj]
      rfl
    · refine expansion_det P p f hp ?_
      intro x i v
      simp only [hpku x i v, hcoord v]
  · rintro ⟨hbase,_,hglue,hcrit,hdet⟩
    let T := (Pi.basisFun R ι).det
    let b : ι → ι → R := Pi.basisFun R ι
    have hdet' (x : ι → κ → R) : P x = T (f ∘ x) := by
      rw [hdet]
      exact (Pi.basisFun_det_apply _).symm
    have hp (i : ι) : f (p i) = b i := (he _).trans (hbase i)
    have ht : T b = 1 := (Pi.basisFun R ι).det_self
    have hframe (i : ι) (v : κ → R) : P (update p i v) = f v i := by
      rw [hdet',comp_update, show f ∘ p = b from funext hp]
      rw [exchange T]
      rw [Finset.sum_eq_single i]
      · change f v i * T (update b i (b i)) = f v i
        rw [update_eq_self,ht,mul_one]
      · intro j _ hji
        rw [show T (update b i (Pi.basisFun R ι j)) = 0 from T.map_update_self b (Ne.symm hji),mul_zero]
      · simp
    refine ⟨(hdet' p).trans ((congrArg T (show f ∘ p = b from funext hp)).trans ht),?_,?_,?_,?_⟩
    · intro a i
      rw [hframe, he]
    · intro x i v
      rw [hdet',comp_update,exchange T]
      simp only [hframe, hdet', comp_update, hp, b]
    · intro a d c h x i j hij
      let t := ∑ k ∈ S a, C c k
      let w := C a - C d
      have hsub (y z : κ → R) : f (y-z) = f y - f z := by
        simp [f,sub_smul,Finset.sum_sub_distrib]
      have h1 : f (e a - e c) = (1-t) • w := by
        rw [hsub,he,he,hglue a d c h]
        ext k
        simp only [t,w,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      have h2 : f (e d - e c) = (-t) • w := by
        rw [hsub,he,he,hglue a d c h]
        ext k
        simp only [t,w,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [hdet',comp_update,comp_update,h1,h2,T.map_update_smul,update_comm hij,T.map_update_smul,
        T.map_update_update _ hij.symm]
      simp
    · intro x i
      rw [hdet',comp_update,hcrit,T.map_update_zero]
