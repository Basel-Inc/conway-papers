import ConwayLane.DoubleCopy.Lemmas

namespace OrbitTree

open Finset

variable {R ι κ : Type} [CommRing R] [DecidableEq ι] (S : κ → Finset ι)

private def Nested (C : κ → ι → R) :=
    (∀ a : κ, (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
    (∀ a b : κ, S b ⊆ S a → ∃ z : R, ∀ i ∈ S b, C a i = z * C b i)

private def Tree (T : ι → κ) (p : κ → ι) :=
    (∀ i : ι, p (T i) = i) ∧
    (∀ a : κ, p a ∈ S a ∧ S a ⊆ S (T (p a))) ∧
    (∀ i j : ι, j ∈ S (T i) → S (T j) ⊆ S (T i)) ∧
    (∀ i j : ι, j ∈ S (T i) → i ∈ S (T j) → i = j) ∧
    (∀ i j k : ι, k ∈ S (T i) → k ∈ S (T j) → j ∈ S (T i) ∨ i ∈ S (T j))

private theorem pivot [IsLocalRing R] (f : ι → R) (B : Finset ι) (h : ∑ i ∈ B, f i = 1) :
    ∃ i ∈ B, IsUnit (f i) := by
  by_contra! neg
  have aux (b : Finset ι) (hb : b ⊆ B) : ∑ i ∈ b, f i ∈ nonunits R := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih =>
      rw [sum_insert hi]
      exact IsLocalRing.nonunits_add (neg i (hb (mem_insert_self i b)))
        (ih ((subset_insert _ _).trans hb))
  exact aux B (Subset.refl _) (h.symm ▸ isUnit_one)

variable [Fintype κ]
private theorem priority [IsLocalRing R]
    (hl : ∀ i : ι, ∃ a : κ, S a = {i})
    (hj : ∀ a b : κ, (S a ∩ S b).Nonempty → ∃ c : κ, S c = S a ∪ S b)
    (C : κ → ι → R) (hn : Nested S C) (D : Finset ι) :
    ∃ r : ι → ℕ, ∀ a : κ, S a ⊆ D → ∃ i ∈ S a, IsUnit (C a i) ∧
      ∀ j ∈ S a, j ≠ i → r i < r j := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D.Nonempty
    · obtain ⟨k,hk⟩ := he
      obtain ⟨b,hb⟩ := hl k
      let M := univ.filter fun a => S a ⊆ D
      have hb' : b ∈ M := by simp [M,hb,hk]
      obtain ⟨a,ha,hm⟩ := M.exists_max_image (fun v => (S v).card) ⟨b,hb'⟩
      have hd := (mem_filter.mp ha).2
      obtain ⟨i,hi,hu⟩ := pivot _ _ (hn.1 a).2
      obtain ⟨r,hr⟩ := ih (D.erase i) (erase_ssubset (hd hi))
      refine ⟨fun j => if j = i then 0 else r j + 1, ?_⟩
      intro x hx
      by_cases he : i ∈ S x
      · obtain ⟨c,hc⟩ := hj a x ⟨i,mem_inter.mpr ⟨hi,he⟩⟩
        have hmc : c ∈ M := mem_filter.mpr ⟨mem_univ _, hc.symm ▸ union_subset hd hx⟩
        have e : S a = S c := eq_of_subset_of_card_le (by rw [hc]; exact subset_union_left) (hm _ hmc)
        have sub : S x ⊆ S a := by rw [e,hc]; exact subset_union_right
        obtain ⟨z,hz⟩ := hn.2 a x sub
        rw [hz i he] at hu
        refine ⟨i,he,(IsUnit.mul_iff.mp hu).2,?_⟩
        intro j _ hji
        simp [hji]
      · have sub : S x ⊆ D.erase i := by
          intro j h
          exact mem_erase.mpr ⟨by rintro rfl; contradiction, hx h⟩
        obtain ⟨j,hj',hu',hm'⟩ := hr x sub
        refine ⟨j,hj',hu',?_⟩
        intro l hl' ne
        simpa [(mem_erase.mp (sub hj')).1,(mem_erase.mp (sub hl')).1] using hm' l hl' ne
    · refine ⟨fun _ => 0, ?_⟩
      intro a ha
      obtain ⟨i,hi,_⟩ := pivot _ _ (hn.1 a).2
      exact (he ⟨i,ha hi⟩).elim

variable [Fintype ι]
private theorem cover [IsLocalRing R]
    (hl : ∀ i : ι, ∃ a : κ, S a = {i})
    (hj : ∀ a b : κ, (S a ∩ S b).Nonempty → ∃ c : κ, S c = S a ∪ S b)
    (C : κ → ι → R) (hn : Nested S C) :
    ∃ (T : ι → κ) (p : κ → ι), Tree S T p ∧ ∀ i : ι, IsUnit (C (T i) i) := by
  classical
  obtain ⟨r,hr⟩ := priority S hl hj C hn univ
  choose p hp using fun a => hr a (subset_univ _)
  have mx (i : ι) : ∃ v : κ, p v = i ∧ ∀ b : κ, p b = i → S b ⊆ S v := by
    obtain ⟨a,ha⟩ := hl i
    have pa : p a = i := mem_singleton.mp (ha ▸ (hp a).1)
    let M := univ.filter fun v => p v = i
    obtain ⟨v,hv,hm⟩ := M.exists_max_image (fun x => (S x).card)
      ⟨a,mem_filter.mpr ⟨mem_univ _, pa⟩⟩
    have pv := (mem_filter.mp hv).2
    have iv : i ∈ S v := pv ▸ (hp v).1
    refine ⟨v,pv,?_⟩
    intro b pb
    have ib : i ∈ S b := pb ▸ (hp b).1
    obtain ⟨c,hc⟩ := hj v b ⟨i,mem_inter.mpr ⟨iv,ib⟩⟩
    have pc : p c = i := by
      by_contra ne
      have lt := (hp c).2.2 i (by rw [hc]; exact mem_union_left _ iv) (Ne.symm ne)
      have hc' := (hp c).1
      rw [hc,mem_union] at hc'
      rcases hc' with h|h
      · exact (not_lt_of_ge (le_of_lt lt)) (by simpa [pv] using (hp v).2.2 (p c) h (by rw [pv]; exact ne))
      · exact (not_lt_of_ge (le_of_lt lt)) (by simpa [pb] using (hp b).2.2 (p c) h (by rw [pb]; exact ne))
    have e : S v = S c := eq_of_subset_of_card_le (by rw [hc]; exact subset_union_left)
      (hm _ (mem_filter.mpr ⟨mem_univ _,pc⟩))
    rw [e,hc]; exact subset_union_right
  choose T hT using mx
  have self (i : ι) : i ∈ S (T i) := by simpa only [(hT i).1] using (hp (T i)).1
  have low (i j : ι) (h : j ∈ S (T i)) (ne : i ≠ j) : r i < r j := by
    simpa [(hT i).1] using (hp (T i)).2.2 j h (by rw [(hT i).1]; exact (Ne.symm ne))
  have nest (i j k : ι) (hi : k ∈ S (T i)) (hj' : k ∈ S (T j)) :
      S (T i) ⊆ S (T j) ∨ S (T j) ⊆ S (T i) := by
    obtain ⟨c,hc⟩ := hj (T i) (T j) ⟨k,mem_inter.mpr ⟨hi,hj'⟩⟩
    have h := (hp c).1
    rw [hc, mem_union] at h
    rcases h with h|h
    · have pc : p c = i := by
        by_contra ne
        exact (low i _ h (Ne.symm ne)).not_gt ((hp c).2.2 i (by rw [hc];exact mem_union_left _ (self i)) (Ne.symm ne))
      exact .inr (Subset.trans (by rw [hc];exact subset_union_right) ((hT i).2 c pc))
    · have pc : p c = j := by
        by_contra ne
        exact (low j _ h (Ne.symm ne)).not_gt ((hp c).2.2 j (by rw [hc];exact mem_union_right _ (self j)) (Ne.symm ne))
      exact .inl (Subset.trans (by rw [hc];exact subset_union_left) ((hT j).2 c pc))
  have anti (i j : ι) (h : j ∈ S (T i)) (g : i ∈ S (T j)) : i = j := by
    by_contra ne
    exact (low i j h ne).not_gt (low j i g (Ne.symm ne))
  refine ⟨T,p,⟨fun i => (hT i).1,fun a => ⟨(hp a).1,(hT _).2 a rfl⟩,?_,anti,?_⟩,?_⟩
  · intro i j h
    rcases nest i j j h (self j) with sub|sub
    · rw [anti i j h (sub (self i))]
    · exact sub
  · intro i j k a b
    exact (nest i j k a b).elim (fun g => .inr (g (self i))) (fun g => .inl (g (self j)))
  · intro i
    simpa only [(hT i).1] using (hp (T i)).2.1


omit [Fintype κ]
variable {S : κ → Finset ι} {T : ι → κ} {p : κ → ι}

private def anc (S : κ → Finset ι) (T : ι → κ) (i : ι) : Finset ι :=
    univ.filter fun j : ι => i ∈ S (T j)
private def wt (S : κ → Finset ι) (T : ι → κ) (t : ι → R) (u i : ι) :=
    ∏ j ∈ anc S T i \ anc S T u, t j
private def Adj (S : κ → Finset ι) (T : ι → κ) (i k : ι) :=
    i ∉ anc S T k ∧ anc S T i = insert i (anc S T k)

private theorem memA {i j : ι} : i ∈ anc S T j ↔ j ∈ S (T i) := by
  simp [anc]

variable (h : Tree S T p)
include h
omit [DecidableEq ι] [Fintype ι] in
private theorem selfmem (i : ι) : i ∈ S (T i) := by simpa only [h.1 i] using (h.2.1 (T i)).1
private theorem asub {i j : ι} (hij : j ∈ S (T i)) : anc S T i ⊆ anc S T j :=
  fun k hk => memA.mpr (h.2.2.1 k i (memA.mp hk) hij)
private theorem aself (i : ι) : i ∈ anc S T i := memA.mpr (selfmem h i)
private theorem aeq {i j : ι} (e : anc S T i = anc S T j) : i = j :=
  h.2.2.2.1 i j (memA.mp (e ▸ aself h i)) (memA.mp (e.symm ▸ aself h j))

private theorem parent (i : ι) : anc S T i = {i} ∨ ∃ k : ι, Adj S T i k := by
  by_cases he : ((anc S T i).erase i).Nonempty
  · right
    obtain ⟨k,hk,hm⟩ := exists_max_image _ (fun j => (anc S T j).card) he
    obtain ⟨ne,hk'⟩ := mem_erase.mp hk
    have hi := memA.mp hk'
    refine ⟨k,fun a => ne (h.2.2.2.1 k i hi (memA.mp a)),Subset.antisymm ?_
      (insert_subset (aself h i) (asub h hi))⟩
    intro j hj
    by_cases ji : j = i
    · exact mem_insert.mpr (.inl ji)
    refine mem_insert.mpr (.inr ?_)
    rcases h.2.2.2.2 k j i hi (memA.mp hj) with a|a
    · have e := Finset.eq_of_subset_of_card_le (asub h a) (hm j (mem_erase.mpr ⟨ji,hj⟩))
      rw [e]; exact aself h _
    · exact memA.mpr a
  · left
    have e := insert_erase (aself h i)
    rw [not_nonempty_iff_eq_empty.mp he] at e
    exact e.symm

omit h in
private theorem adj_sub {i k : ι} (e : Adj S T i k) : anc S T k ⊂ anc S T i := by
  rw [e.2]
  exact ssubset_insert e.1

private theorem adj_unique {i k j : ι} (a : Adj S T i k) (b : Adj S T i j) : k = j := by
  apply aeq h
  have e := congrArg (fun B : Finset ι => B.erase i) (a.2.symm.trans b.2)
  simpa [a.1,b.1] using e

omit h in
private theorem wself (t : ι → R) (i : ι) : wt S T t i i = 1 := by simp [wt]

private theorem wmul (t : ι → R) {i j k : ι} (a : j ∈ S (T i)) (b : k ∈ S (T j)) :
    wt S T t i j * wt S T t j k = wt S T t i k := by
  have h1 := asub h a
  have h2 := asub h b
  have eq : (anc S T j \ anc S T i) ∪ (anc S T k \ anc S T j) = (anc S T k \ anc S T i) := by
    ext x
    have g : x ∈ anc S T i → x ∈ anc S T j := @h1 x
    have f : x ∈ anc S T j → x ∈ anc S T k := @h2 x
    simp only [mem_union,mem_sdiff]
    tauto
  have dis : Disjoint (anc S T j \ anc S T i) (anc S T k \ anc S T j) :=
    disjoint_left.mpr (fun _ hj hk => (mem_sdiff.mp hk).2 (mem_sdiff.mp hj).1)
  unfold wt
  rw [← Finset.prod_union dis,eq]

omit h in
private theorem wadj (t : ι → R) {i k : ι} (a : Adj S T i k) : wt S T t k i = t i := by
  have e : anc S T i \ anc S T k = {i} := by
    rw [a.2]
    ext j
    by_cases ji : j = i
    · subst j; simp [a.1]
    · simp [ji]
  simp [wt,e]

variable {C : κ → ι → R}
private theorem edgeChoice (hu : ∀ i : ι, IsUnit (C (T i) i)) :
    ∃ t : ι → R, (∀ i : ι, anc S T i = {i} → t i = 1) ∧
      (∀ i k : ι, Adj S T i k → C (T k) i = C (T k) k * t i) := by
  classical
  have aux (i : ι) : ∃ x : R, (anc S T i = {i} → x = 1) ∧
      (∀ k : ι, Adj S T i k → C (T k) i = C (T k) k * x) := by
    by_cases ha : ∃ k : ι, Adj S T i k
    · obtain ⟨k,hk⟩ := ha
      refine ⟨↑(hu k).unit⁻¹ * C (T k) i, ?_, ?_⟩
      · intro e
        have g : k ∈ anc S T i := (adj_sub hk).1 (aself h k)
        have eq := mem_singleton.mp (e ▸ g)
        exact (hk.1 (eq ▸ aself h k)).elim
      · intro j hj
        rw [adj_unique h hj hk,← mul_assoc,(hu k).mul_val_inv,one_mul]
    · exact ⟨1,fun _ => rfl, fun k hk => (ha ⟨k,hk⟩).elim⟩
  choose t ht using aux
  exact ⟨t,fun i => (ht i).1,fun i => (ht i).2⟩


private theorem stepAdj {i k : ι} (a : Adj S T i k) : i ∈ S (T k) :=
  memA.mp ((adj_sub a).1 (aself h k))

private theorem action (t : ι → R) (hn : Nested S C)
    (hu : ∀ i : ι, IsUnit (C (T i) i))
    (he : ∀ i k : ι, Adj S T i k → C (T k) i = C (T k) k * t i)
    (a : κ) (i : ι) (hi : i ∈ S a) : C a i = C a (p a) * wt S T t (p a) i := by
  have aux (j v : ι) (hj : j ∈ S (T v)) :
      C (T v) j = C (T v) v * wt S T t v j := by
    induction hn' : (anc S T j).card using Nat.strong_induction_on generalizing j with
    | h n ih =>
      by_cases hjv : j = v
      · subst j; rw [wself,mul_one]
      have hv := memA.mpr hj
      rcases parent h j with e|⟨k,hk⟩
      · exact (hjv (mem_singleton.mp (e ▸ hv)).symm).elim
      have hkv : k ∈ S (T v) := by
        rw [hk.2,mem_insert] at hv
        exact memA.mp (hv.resolve_left (Ne.symm hjv))
      obtain ⟨z,hz⟩ := hn.2 (T v) (T k) (h.2.2.1 v k hkv)
      have sj := stepAdj h hk
      rw [← wmul h t hkv sj,wadj t hk,← mul_assoc,
          ← ih _ (hn' ▸ Finset.card_lt_card (adj_sub hk)) k hkv rfl,
          hz _ (selfmem h k), hz j sj, he j k hk, mul_assoc]
  obtain ⟨z,hz⟩ := hn.2 (T (p a)) a (h.2.1 a).2
  have g := aux i (p a) ((h.2.1 a).2 hi)
  rw [hz _ hi, hz _ (h.2.1 a).1,mul_assoc] at g
  have k := hu (p a)
  rw [hz _ (h.2.1 a).1] at k
  exact (IsUnit.mul_iff.mp k).1.mul_right_inj.mp g

private def den (S : κ → Finset ι) (T : ι → κ) (p : κ → ι) (t : ι → R) (a : κ) :=
  ∑ i ∈ S a, wt S T t (p a) i
private def fits (S : κ → Finset ι) (T : ι → κ) (p : κ → ι) (t : ι → R) (C : κ → ι → R) :=
  ∀ (a : κ) (i : ι), den S T p t a * C a i =
    if i ∈ S a then wt S T t (p a) i else 0
private def domain (S : κ → Finset ι) (T : ι → κ) (p : κ → ι) (t : ι → R) :=
  (∀ i : ι, anc S T i = {i} → t i = 1) ∧ (∀ a : κ, IsUnit (den S T p t a))

variable {t : ι → R}

private theorem pin (f : fits S T p t C) (a : κ) :
    den S T p t a * C a (p a) = 1 := by
  rw [f, ite_eq_left (h.2.1 a).1,wself]

private theorem forward (hn : Nested S C) (hu : ∀ i : ι, IsUnit (C (T i) i)) :
    ∃! t : ι → R, domain S T p t ∧ fits S T p t C := by
  obtain ⟨t,ht,he⟩ := edgeChoice h hu
  have act := action h t hn hu he
  have d (a : κ) : den S T p t a * C a (p a) = 1 := by
    unfold den
    rw [mul_comm, Finset.mul_sum,← (hn.1 a).2]
    exact Finset.sum_congr rfl (fun i hi => (act a i hi).symm)
  refine ⟨t,⟨⟨ht,fun a => IsUnit.of_mul_eq_one _ (d a)⟩,?_⟩,?_⟩
  · intro a i
    split
    next m => rw [act a i m,← mul_assoc,d,one_mul]
    next m => rw [(hn.1 a).1 i m,mul_zero]
  · rintro s ⟨hs,f⟩
    ext i
    rcases parent h i with e|⟨k,e⟩
    · rw [ht _ e,hs.1 _ e]
    have g := f (T k) i
    rw [he i k e, ← mul_assoc] at g
    have pk := pin h f (T k)
    rw [h.1] at pk
    rw [pk,one_mul, ite_eq_left (stepAdj h e),h.1,wadj s e] at g
    exact g.symm

private theorem reverse (hd : domain S T p t) (hf : fits S T p t C) :
    Nested S C ∧ (∀ i : ι, IsUnit (C (T i) i)) := by
  have d := hd.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a
    constructor
    · intro i hi
      apply (d a).mul_right_inj.mp
      rw [hf,ite_eq_right hi,mul_zero]
    · apply (d a).mul_right_inj.mp
      rw [Finset.mul_sum,mul_one]
      exact Finset.sum_congr rfl fun i hi => (hf a i).trans (ite_eq_left hi)
  · intro a b hab
    refine ⟨C a (p b) * den S T p t b,?_⟩
    intro i hi
    apply (d a).mul_right_inj.mp
    rw [mul_assoc (C a _), hf, ite_eq_left (hab hi), hf, ite_eq_left hi, ← mul_assoc, hf,
        ite_eq_left (hab (h.2.1 b).1)]
    exact (wmul h t ((h.2.1 a).2 (hab (h.2.1 b).1)) ((h.2.1 b).2 hi)).symm
  · intro i
    have e := pin h hf (T i)
    rw [h.1] at e
    exact IsUnit.of_mul_eq_one_right _ e

private theorem backward (hd : domain S T p t) :
    ∃! C : κ → ι → R, Nested S C ∧ (∀ i : ι, IsUnit (C (T i) i)) ∧ fits S T p t C := by
  let X := fun (a : κ) (i : ι) =>
      (↑(hd.2 a).unit⁻¹ : R) * (if i ∈ S a then wt S T t (p a) i else 0)
  have f : fits S T p t X := by
    intro a i
    dsimp only [X]
    rw [← mul_assoc,(hd.2 a).mul_val_inv,one_mul]
  have g := reverse h hd f
  refine ⟨X,⟨g.1,g.2,f⟩,?_⟩
  rintro Y ⟨_,_,fy⟩
  ext a i
  exact (hd.2 a).mul_right_inj.mp ((fy a i).trans (f a i).symm)


private theorem face [Nontrivial R] (hd : domain S T p t) (hf : fits S T p t C) (a : κ) :
    (∀ b : κ, ¬ S b ⊆ S a → ∀ i ∈ S a, C b i = 0) ↔
    (S a = S (T (p a)) ∧ (anc S T (p a) = {p a} ∨ t (p a) = 0)) := by
  have hu := (reverse h hd hf).2
  constructor
  · intro hz
    have eq : S a = S (T (p a)) := by
      apply Subset.antisymm (h.2.1 a).2
      by_contra neg
      exact (hu (p a)).ne_zero (hz _ neg _ (h.2.1 a).1)
    refine ⟨eq,?_⟩
    rcases parent h (p a) with e|⟨k,e⟩
    · exact .inl e
    right
    have neg : ¬ S (T k) ⊆ S a := by
      intro n
      rw [eq] at n
      exact e.1 (memA.mpr (n (selfmem h k)))
    have g := hf (T k) (p a)
    rw [hz _ neg _ (h.2.1 a).1,mul_zero,ite_eq_left (stepAdj h e),h.1,wadj _ e] at g
    exact g.symm
  · rintro ⟨eq,e⟩ b hb i hi
    have neg : p b ∉ S (T (p a)) := by
      intro m
      apply hb
      rw [eq]
      exact (h.2.1 b).2.trans (h.2.2.1 _ _ m)
    apply (hd.2 b).mul_right_inj.mp
    rw [hf,mul_zero]
    split
    next ib =>
      have m : p a ∈ anc S T i \ anc S T (p b) :=
        mem_sdiff.mpr ⟨memA.mpr (eq ▸ hi),fun g => neg (memA.mp g)⟩
      rcases e with e|e
      · have sub := (h.2.1 b).2 ib
        have r := (h.2.2.2.2 _ _ _ (memA.mp (mem_sdiff.mp m).1) sub).resolve_left neg
        have ab := mem_singleton.mp (e ▸ memA.mpr r)
        exact (neg (by rw [ab];exact selfmem h _)).elim
      · exact Finset.prod_eq_zero m e
    next => rfl

private theorem desc (hd : domain S T p t) (hf : fits S T p t C) (u : ι) (a : κ) :
    ∑ i ∈ S (T u), C a i =
    (if p a ∈ S (T u) then 1 else 0) + C a (p a) *
      ∑ i ∈ S a, if u ∈ anc S T i \ anc S T (p a) then wt S T t (p a) i else 0 := by
  have hb := (reverse h hd hf).1.1 a
  have e : ∑ i ∈ S (T u), C a i = ∑ i ∈ S a, if i ∈ S (T u) then C a i else 0 := by
    rw [← sum_filter]
    symm
    apply Finset.sum_subset
    · exact fun i hi => (mem_filter.mp hi).2
    · intro i hi hn
      exact hb.1 i (fun m => hn (mem_filter.mpr ⟨m,hi⟩))
  rw [e]
  by_cases hu : p a ∈ S (T u)
  · have e0 := memA.mpr hu
    simp only [mem_sdiff,e0,not_true_eq_false,and_false,ite_false,sum_const_zero,mul_zero,
      add_zero,ite_eq_left hu]
    refine Eq.trans ?_ hb.2
    exact sum_congr rfl (fun i hi => ite_eq_left (h.2.2.1 _ _ hu ((h.2.1 a).2 hi)))
  · rw [ite_eq_right hu,zero_add,mul_sum]
    have nu : u ∉ anc S T (p a) := fun g => hu (memA.mp g)
    apply sum_congr rfl
    intro i hi
    by_cases m : i ∈ S (T u)
    · rw [ite_eq_left m,ite_eq_left (mem_sdiff.mpr ⟨memA.mpr m,nu⟩)]
      apply (hd.2 a).mul_right_inj.mp
      rw [hf, ite_eq_left hi,← mul_assoc,pin h hf,one_mul]
    · rw [ite_eq_right m,ite_eq_right (fun g => m (memA.mp (mem_sdiff.mp g).1)),mul_zero]

omit [DecidableEq ι] [Fintype ι] in
private theorem zeta (x : ι → R) :
    (∀ u : ι, ∑ i ∈ S (T u), x i = 0) ↔ (∀ i : ι, x i = 0) := by
  constructor
  · intro g i
    induction e : (S (T i)).card using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have f := g i
      rw [sum_eq_single_of_mem i (selfmem h i)] at f
      · exact f
      intro j hj ne
      have lt : S (T j) ⊂ S (T i) := ⟨h.2.2.1 _ _ hj,
        fun sub => ne (h.2.2.2.1 j i (sub (selfmem h i)) hj)⟩
      exact ih _ (e ▸ card_lt_card lt) _ rfl
  · intro g u
    exact sum_eq_zero fun i _ => g i



omit h [Fintype ι] [DecidableEq ι] in
private theorem massprop (hn : Nested S C) (a b : κ) (hab : S b ⊆ S a) :
    ∀ i ∈ S b, C a i = (∑ j ∈ S b, C a j) * C b i := by
  obtain ⟨z,hz⟩ := hn.2 a b hab
  have e : ∑ j ∈ S b, C a j = z := by
    rw [sum_congr rfl hz,← mul_sum,(hn.1 b).2,mul_one]
  rw [e]
  exact hz

omit h [Fintype ι] in
private theorem splitlaw
    (inj : Function.Injective S)
    (hdec : ∀ a b : κ, S b ⊂ S a → ∃ x y : κ,
      (Disjoint (S x) (S y) ∧ S a = S x ∪ S y) ∧ S b ⊆ S x ∧ S x ⊂ S a)
    (C : κ → ι → R) : Nested S C ↔
    ((∀ a : κ, (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : κ, (Disjoint (S a) (S b) ∧ S c = S a ∪ S b) →
       C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)) := by
  constructor
  · intro hn
    refine ⟨hn.1,?_⟩
    rintro a b c ⟨dis,un⟩
    have e := (hn.1 c).2
    rw [un,sum_union dis] at e
    have e' : 1 - ∑ i ∈ S a, C c i = ∑ i ∈ S b, C c i := by
      linear_combination -e
    rw [e']
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases ha : i ∈ S a
    · rw [(hn.1 b).1 _ (disjoint_left.mp dis ha),mul_zero,add_zero]
      exact massprop hn c a (by rw [un];exact subset_union_left) i ha
    rw [(hn.1 a).1 i ha,mul_zero,zero_add]
    by_cases hb : i ∈ S b
    · exact massprop hn c b (by rw [un];exact subset_union_right) i hb
    rw [(hn.1 c).1 i (by simp [un,ha,hb]),(hn.1 b).1 i hb,mul_zero]
  · rintro ⟨norm,glue⟩
    refine ⟨norm,?_⟩
    intro a b hab
    induction m : (S a).card using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases sub : S a ⊆ S b
      · have e := inj (Subset.antisymm sub hab)
        exact ⟨1,fun i _ => by rw [e,one_mul]⟩
      obtain ⟨x,y,hxy,hbx,hxa⟩ := hdec a b ⟨hab,sub⟩
      obtain ⟨z,hz⟩ := ih _ (m ▸ card_lt_card hxa) x hbx rfl
      refine ⟨(∑ i ∈ S x,C a i)*z,?_⟩
      intro i hi
      have e := congrFun (glue x y a hxy) i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        (norm y).1 i (disjoint_left.mp hxy.1 (hbx hi)),mul_zero,add_zero] at e
      rw [e,hz i hi,mul_assoc]

variable [Fintype κ]
private theorem channel (hd : domain S T p t) (hf : fits S T p t C)
    (s : κ → R) (hs : ∀ i : ι, ∑ a : κ, s a * C a i = 0) (u : ι) :
    t u ∣ ∑ a : κ, if S a ⊆ S (T u) then s a else 0 := by
  have hg : (∑ a : κ, s a * ∑ i ∈ S (T u), C a i) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => hs i
  have eq (z : R) : z - (∑ a : κ, s a * ∑ i ∈ S (T u), C a i) = z := by rw [hg,sub_zero]
  rw [← eq (∑ a : κ, if S a ⊆ S (T u) then s a else 0), ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro a _
  have e : (if S a ⊆ S (T u) then s a else 0) = s a * (if p a ∈ S (T u) then 1 else 0) := by
    have r : S a ⊆ S (T u) ↔ p a ∈ S (T u) :=
      ⟨fun g => g (h.2.1 a).1,fun g => (h.2.1 a).2.trans (h.2.2.1 _ _ g)⟩
    simp [r, mul_ite]
  rw [e,desc h hd hf,mul_add,sub_add_cancel_left]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro i _
  split
  next m => exact Finset.dvd_prod_of_mem t m
  next => exact dvd_zero _

omit h [Fintype κ] in
private theorem interior (hf : fits S T p t C)
    (hu : ∀ i : ι, IsUnit (t i)) (a : κ) (i : ι) (hi : i ∈ S a) : IsUnit (C a i) := by
  have g : IsUnit (den S T p t a * C a i) := by
    rw [hf, ite_eq_left hi]
    unfold wt
    simp [hu]
  exact (IsUnit.mul_iff.mp g).2



end OrbitTree

open OrbitTree

theorem Conway.Proofs.intervalPivotAtlas : Conway.Targets.intervalPivotAtlas := by
  intro R ι κ _ _ _ _ _ S N H U hl hj B
  refine ⟨fun inj dec C => splitlaw inj dec C,?_,?_⟩
  · intro inst C hn
    exact cover S hl hj C hn
  intro T p h A W D V F
  change Tree S T p at h
  refine ⟨fun C hn hu => forward h hn hu,fun t hd => backward h hd,?_⟩
  intro t C hd hf
  refine ⟨face h hd hf,?_,?_⟩
  · intro s
    rw [← zeta h (fun i => ∑ a : κ, s a * C a i)]
    apply forall_congr'
    intro u
    rw [Finset.sum_comm]
    exact Iff.of_eq (congrArg (fun z : R => z = 0)
      (Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum,desc h hd hf];rfl)))
  · intro s hs M
    have dg := channel h hd hf s hs
    refine ⟨dg,?_⟩
    intro hm
    have hu (i : ι) : IsUnit (t i) := by
      by_cases m : A i = {i}
      · rw [hd.1 i m]
        exact isUnit_one
      obtain ⟨w,hw⟩ := dg i
      have g := hm i m
      change IsUnit (∑ a : κ, if S a ⊆ S (T i) then s a else 0) at g
      rw [hw] at g
      exact (IsUnit.mul_iff.mp g).1
    have g := interior hf hu
    refine ⟨hu,g,?_⟩
    intro f hfull a
    have e := massprop (reverse h hd hf).1 f a (by rw [hfull];exact Finset.subset_univ _)
    refine ⟨?_,e⟩
    have u := g f (p a) (by rw [hfull];exact Finset.mem_univ _)
    rw [e _ (h.2.1 a).1] at u
    exact (IsUnit.mul_iff.mp u).1

