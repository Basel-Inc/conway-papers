import Mathlib
import ConwayLane.DoubleCopy.Lemmas

namespace Conway.Proofs

private def splitWeight {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι) : ℕ :=
  if x ∈ J then 1 else 0

private theorem card_inter_insert {ι : Type*} [DecidableEq ι]
    {x : ι} {Q J : Finset ι} (hx : x ∉ Q) :
    ((insert x Q) ∩ J).card = (Q ∩ J).card + splitWeight J x := by
  by_cases h : x ∈ J
  · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem]
    · simp [splitWeight, h]
    · simp [hx]
  · rw [Finset.insert_inter_of_notMem h]
    simp [splitWeight, h]

private theorem split_balanced_sum {ι : Type*} [DecidableEq ι] {I J : Finset ι}
    (h : ∀ Q : Finset ι, Q.card = 4 → (Q ∩ I).card = 2 → (Q ∩ J).card = 2)
    {a b c d : ι} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∉ I) (hd : d ∉ I) (hab : a ≠ b) (hcd : c ≠ d) :
    splitWeight J a + splitWeight J b + splitWeight J c + splitWeight J d = 2 := by
  have hac : a ≠ c := by rintro rfl; exact hc ha
  have had : a ≠ d := by rintro rfl; exact hd ha
  have hbc : b ≠ c := by rintro rfl; exact hc hb
  have hbd : b ≠ d := by rintro rfl; exact hd hb
  have h1 : a ∉ ({b,c,d} : Finset ι) := by simp [hab,hac,had]
  have h2 : b ∉ ({c,d} : Finset ι) := by simp [hbc,hbd]
  have h3 : c ∉ ({d} : Finset ι) := by simp [hcd]
  have h4 : d ∉ (∅ : Finset ι) := by simp
  have hq : ({a,b,c,d} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3]
    simp
  have hi : (({a,b,c,d} : Finset ι) ∩ I).card = 2 := by
    rw [card_inter_insert h1, card_inter_insert h2, card_inter_insert h3]
    simp [splitWeight, ha,hb,hc,hd]
  have hj := h {a,b,c,d} hq hi
  rw [card_inter_insert h1, card_inter_insert h2, card_inter_insert h3] at hj
  have hlast : (({d} : Finset ι) ∩ J).card = splitWeight J d := by
    simpa using (card_inter_insert (J := J) h4)
  rw [hlast] at hj
  omega

private theorem monochrome_of_balanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I J : Finset ι) (hI : 2 < I.card) (hIc : 1 < (Iᶜ : Finset ι).card)
    (h : ∀ Q : Finset ι, Q.card = 4 → (Q ∩ I).card = 2 → (Q ∩ J).card = 2) :
    J = I ∨ J = Iᶜ := by
  obtain ⟨a₀, ha₀, a₁, ha₁, a₂, ha₂, h01, h02, h12⟩ := Finset.two_lt_card.mp hI
  obtain ⟨c₀, hc₀, c₁, hc₁, hc01⟩ := Finset.one_lt_card.mp hIc
  have hconstant : ∀ a ∈ I, splitWeight J a = splitWeight J a₀ := by
    intro a ha
    by_cases heq : a = a₀
    · simp [heq]
    · have hp : ({a,a₀} : Finset ι).card = 2 := by simp [heq]
      obtain ⟨b,hb,hbnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : ({a,a₀} : Finset ι).card < I.card)
      have hab : a ≠ b := by rintro rfl; exact hbnot (by simp)
      have ha₀b : a₀ ≠ b := by rintro rfl; exact hbnot (by simp)
      have k₀ := split_balanced_sum h ha hb (Finset.mem_compl.mp hc₀)
        (Finset.mem_compl.mp hc₁) hab hc01
      have k₁ := split_balanced_sum h ha₀ hb (Finset.mem_compl.mp hc₀)
        (Finset.mem_compl.mp hc₁) ha₀b hc01
      omega
  have hcomplement : ∀ c ∉ I, splitWeight J c + 2 * splitWeight J a₀ ≤ 2 := by
    intro c hc
    have hp : ({c} : Finset ι).card < (Iᶜ : Finset ι).card := by
      simpa using hIc
    obtain ⟨d, hd, hdn⟩ := Finset.exists_mem_notMem_of_card_lt_card hp
    have hcd : c ≠ d := by rintro rfl; exact hdn (by simp)
    have k := split_balanced_sum h ha₀ ha₁ hc (Finset.mem_compl.mp hd) h01 hcd
    rw [hconstant a₁ ha₁] at k
    omega
  have hcomplement' : ∀ c ∉ I, splitWeight J c + 2 * splitWeight J a₀ ≥ 1 := by
    intro c hc
    have hp : ({c} : Finset ι).card < (Iᶜ : Finset ι).card := by
      simpa using hIc
    obtain ⟨d, hd, hdn⟩ := Finset.exists_mem_notMem_of_card_lt_card hp
    have hcd : c ≠ d := by rintro rfl; exact hdn (by simp)
    have k := split_balanced_sum h ha₀ ha₁ hc (Finset.mem_compl.mp hd) h01 hcd
    rw [hconstant a₁ ha₁] at k
    have hdBound : splitWeight J d ≤ 1 := by by_cases hj : d ∈ J <;> simp [splitWeight, hj]
    omega
  by_cases h0 : a₀ ∈ J
  · left
    ext c
    by_cases hc : c ∈ I
    · have hw := hconstant c hc
      simpa [splitWeight, h0, hc] using hw
    · have hw := hcomplement c hc
      have hn : c ∉ J := by
        intro hj
        simp [splitWeight, h0, hj] at hw
      simp [hc, hn]
  · right
    ext c
    by_cases hc : c ∈ I
    · have hw := hconstant c hc
      have hn : c ∉ J := by
        intro hj
        simp [splitWeight, h0, hj] at hw
      simp [hc, hn]
    · have hw := hcomplement' c hc
      have hm : c ∈ J := by
        by_contra hj
        simp [splitWeight, h0, hj] at hw
      simp [hc, hm]

theorem splitDetectorQuartet : Conway.Targets.splitDetectorQuartet := by
  unfold Conway.Targets.splitDetectorQuartet
  intro n I J hn hI hIc hJI hJIc
  by_contra! h
  have hIadd : I.card + (Iᶜ : Finset (Fin n)).card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hi := Finset.card_le_univ I
    rw [Fintype.card_fin] at hi
    omega
  by_cases hlarge : 2 < I.card
  · rcases monochrome_of_balanced I J hlarge (by omega) h with hsame | hopp
    · exact hJI hsame
    · exact hJIc hopp
  · have hlarge' : 2 < (Iᶜ : Finset (Fin n)).card := by omega
    have hc : ∀ Q : Finset (Fin n), Q.card = 4 →
        (Q ∩ Iᶜ).card = 2 → (Q ∩ J).card = 2 := by
      intro Q hQ hQI
      apply h Q hQ
      have hsplit : (Q ∩ Iᶜ).card + (Q ∩ I).card = Q.card := by
        rw [← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter]
      omega
    rcases monochrome_of_balanced Iᶜ J hlarge' (by simpa using (show 1 < I.card by omega))
      hc with hsame | hopp
    · exact hJIc hsame
    · exact hJI (by simpa using hopp)

end Conway.Proofs
