import ConwayLane.Nla.Lemmas

open scoped BigOperators
set_option maxHeartbeats 3000000

namespace LemmaAuxiliaryMatrix

lemma reduced (D : ℕ) (n : ℤ) (r : ℚ)
    (hD : 0 < D) (hr : r = (n : ℚ) / (D : ℚ)) :
    r.num.natAbs ≤ n.natAbs ∧ r.den ≤ D := by
  have hrepr : r = Rat.divInt n (D : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hr
  rcases Rat.num_den_mk (q := r) (n := n) (d := (D : ℤ))
      (by exact_mod_cast (ne_of_gt hD)) hrepr with ⟨c,hn,hcD⟩
  have hrd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hcprod : (0 : ℤ) < c * (r.den : ℤ) := by rw [← hcD]; exact_mod_cast hD
  have hc : 0 < c := (mul_pos_iff_of_pos_right hrd).mp hcprod
  have hc1 : (1 : ℤ) ≤ c := by omega
  constructor
  · rw [hn,Int.natAbs_mul]
    have hcabs : 1 ≤ c.natAbs := by omega
    calc
      _ = 1 * r.num.natAbs := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcabs
  · have hh : (r.den : ℤ) ≤ (D : ℤ) := by
      calc
        _ = 1 * (r.den : ℤ) := by ring
        _ ≤ c * (r.den : ℤ) := mul_le_mul_of_nonneg_right hc1 hrd.le
        _ = D := hcD.symm
    exact_mod_cast hh

def Height (H : ℕ) (r : ℚ) : Prop := r.num.natAbs ≤ 2^H ∧ r.den ≤ 2^H

lemma height_mono {A B : ℕ} {r : ℚ} (h : Height A r) (hab : A ≤ B) : Height B r :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by omega) hab),
   h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

lemma height_mul {A B : ℕ} {r s : ℚ} (hr : Height A r) (hs : Height B s) :
    Height (A+B) (r*s) := by
  have heq : r*s = ((r.num*s.num : ℤ) : ℚ) / ((r.den*s.den : ℕ) : ℚ) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  have h := reduced (r.den*s.den) (r.num*s.num) (r*s)
    (Nat.mul_pos r.den_pos s.den_pos) heq
  constructor
  · calc
      _ ≤ (r.num*s.num).natAbs := h.1
      _ = r.num.natAbs*s.num.natAbs := Int.natAbs_mul _ _
      _ ≤ 2^A*2^B := Nat.mul_le_mul hr.1 hs.1
      _ = _ := (pow_add _ _ _).symm
  · exact h.2.trans (by simpa only [pow_add] using Nat.mul_le_mul hr.2 hs.2)

lemma height_add {A B : ℕ} {r s : ℚ} (hr : Height A r) (hs : Height B s) :
    Height (A+B+1) (r+s) := by
  have heq : r+s = ((r.num*(s.den : ℤ)+s.num*(r.den : ℤ) : ℤ) : ℚ) /
      ((r.den*s.den : ℕ) : ℚ) := by
    calc
      r+s = (r.num : ℚ)/r.den + (s.num : ℚ)/s.den := by
        rw [Rat.num_div_den,Rat.num_div_den]
      _ = _ := by
        push_cast
        field_simp
  have h := reduced (r.den*s.den) (r.num*s.den+s.num*r.den) (r+s)
    (Nat.mul_pos r.den_pos s.den_pos) heq
  have hn : (r.num*(s.den : ℤ)+s.num*(r.den : ℤ)).natAbs ≤ 2^(A+B+1) := by
    calc
      _ ≤ (r.num*(s.den : ℤ)).natAbs+(s.num*(r.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = r.num.natAbs*s.den+s.num.natAbs*r.den := by simp only [Int.natAbs_mul,Int.natAbs_natCast]
      _ ≤ 2^A*2^B+2^B*2^A := Nat.add_le_add (Nat.mul_le_mul hr.1 hs.2) (Nat.mul_le_mul hs.1 hr.2)
      _ = _ := by rw [pow_add,pow_add]; ring
  exact ⟨h.1.trans hn,h.2.trans (by
    calc
      _ ≤ 2^A*2^B := Nat.mul_le_mul hr.2 hs.2
      _ ≤ 2^(A+B+1) := by rw [pow_add,pow_add]; omega)⟩

lemma height_sum (K : ℕ) (l : List ℚ) (h : ∀ r ∈ l, Height K r) :
    Height ((K+1)*l.length) l.sum := by
  induction l with
  | nil => simp [Height]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun r hr => h r (by simp [hr]))
    have hh := height_add ha hl
    simpa only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

lemma partial_dot_height (m H : ℕ) (u v : Fin m → ℚ)
    (hu : ∀ i, Height H (u i)) (hv : ∀ i, Height H (v i))
    (t : ℕ) (ht : t ≤ m) :
    Height ((2*H+2)*(m+1))
      ((((List.finRange m).map (fun i => u i*v i)).take t).sum) := by
  apply height_mono (height_sum (2*H) _ ?_) ?_
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
    simpa only [two_mul] using height_mul (hu i) (hv i)
  · have hlen : (((List.finRange m).map (fun i => u i*v i)).take t).length ≤ m := by
      simpa using List.length_take_le t ((List.finRange m).map (fun i => u i*v i))
    nlinarith

lemma matrix_codec (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (M H m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hM : 1 ≤ M) (hm : m ≤ M) (hmH : m ≤ H)
    (hA : ∀ i j, Height H (A i j)) :
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))).length ≤
      (3*M^2+3)*(4*H+10) := by
  apply analytic.2.1 (M^2) H
  · simp only [List.length_cons,List.length_nil]; nlinarith
  · simp
  · have hlen : ((List.finRange m).flatMap
        (fun i => (List.finRange m).map (A i))).length = m*m := by simp
    rw [hlen,pow_two]
    exact Nat.mul_le_mul hm hm
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    exact hmH.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := H)))
  · simp
  · intro r hr
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact hA i j

lemma small_matrix_codec (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (S m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hS : 2 ≤ S) (hm : m ≤ S+2)
    (hA : ∀ i j, Height (20*(S+1)^2) (A i j)) :
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))).length ≤
      10^6*(S+3)^4 := by
  have hbound := matrix_codec analytic (S+3) (20*(S+1)^2) m A (by omega) (by omega)
    (by nlinarith [sq_nonneg (S : ℤ)]) hA
  have hs : (S+1)^2 ≤ (S+3)^2 := Nat.pow_le_pow_left (by omega) 2
  have hx : 1 ≤ (S+3)^2 := by nlinarith
  apply hbound.trans
  calc
    _ ≤ (6*(S+3)^2)*(90*(S+3)^2) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = 540*(S+3)^4 := by ring
    _ ≤ _ := by omega

lemma gram_height (m t H : ℕ) (v : Fin m → Fin t → ℚ)
    (hv : ∀ i j, Height H (v i j)) (i j : Fin m) :
    Height ((2*H+1)*t) (∑ l, v i l*v j l) := by
  have hh := height_sum (2*H) ((List.finRange t).map (fun l => v i l*v j l)) (by
    intro r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    simpa only [two_mul] using height_mul (hv i l) (hv j l))
  simpa only [← List.ofFn_eq_map,List.sum_ofFn,List.length_ofFn] using hh

lemma generic_gram_codec (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (S m t H : ℕ) (v : Fin m → Fin t → ℚ)
    (hS : 2 ≤ S) (hm : m ≤ S+2) (ht : t ≤ S+1)
    (hv : ∀ i j, Height H (v i j)) :
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map
        (fun j => ∑ l, v i l*v j l)))).length ≤ 10^6*(S+3)^8*(H+1) := by
  have hh : ∀ i j, Height ((2*H+2)*(S+2)) (∑ l, v i l*v j l) := by
    intro i j
    apply height_mono (gram_height m t H v hv i j)
    nlinarith
  have hbound := matrix_codec analytic (S+3) ((2*H+2)*(S+2)) m
    (fun i j => ∑ l, v i l*v j l) (by omega) (by omega) (by nlinarith) hh
  have hx : 1 ≤ (S+3)^2 := by nlinarith
  have hp : (S+3)^3 ≤ (S+3)^8 := Nat.pow_le_pow_right (by omega) (by omega)
  apply hbound.trans
  calc
    _ ≤ (6*(S+3)^2)*(20*(H+1)*(S+3)) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    _ = 120*(S+3)^3*(H+1) := by ring
    _ ≤ _ := by gcongr; norm_num

lemma common_gram (S m t D : ℕ) (a : Fin m → Fin t → ℤ) (v : Fin m → Fin t → ℚ)
    (hS : 2 ≤ S) (ht : t ≤ S+1) (hD : 0 < D) (hDb : D ≤ 2^(6*S^2))
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(6*S^2))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(D : ℚ)) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 2^(12*S^2) ∧
      ∀ i j, ∃ b : ℤ, b.natAbs ≤ 2^(14*(S+1)^2) ∧
        (∑ k, v i k*v j k) = (b : ℚ)/(E : ℚ) := by
  refine ⟨D*D,Nat.mul_pos hD hD,?_,?_⟩
  · calc
      D*D ≤ 2^(6*S^2)*2^(6*S^2) := Nat.mul_le_mul hDb hDb
      _ = _ := by rw [← pow_add]; congr 1; ring
  · intro i j
    refine ⟨∑ k, a i k*a j k,?_,?_⟩
    · have hab : ∀ k, (a i k*a j k).natAbs ≤ 2^(12*S^2) := by
        intro k
        rw [Int.natAbs_mul]
        calc
          _ ≤ 2^(6*S^2)*2^(6*S^2) := Nat.mul_le_mul (ha i k) (ha j k)
          _ = _ := by rw [← pow_add]; congr 1; ring
      have hsum : (∑ k, a i k*a j k).natAbs ≤ t*2^(12*S^2) := by
        have hh : abs (∑ k, a i k*a j k) ≤ ((t*2^(12*S^2) : ℕ) : ℤ) := by
          calc
            _ ≤ ∑ k, abs (a i k*a j k) := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin t, ((2^(12*S^2) : ℕ) : ℤ) := by
              apply Finset.sum_le_sum
              intro k _
              simpa only [← Int.natCast_natAbs] using (show
                ((a i k*a j k).natAbs : ℤ) ≤ ((2^(12*S^2) : ℕ) : ℤ) from by exact_mod_cast hab k)
            _ = _ := by simp
        rw [← Int.natCast_natAbs] at hh
        exact_mod_cast hh
      calc
        _ ≤ t*2^(12*S^2) := hsum
        _ ≤ 2^(S+1)*2^(12*S^2) := Nat.mul_le_mul_right _
          (ht.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := S+1))))
        _ = 2^(S+1+12*S^2) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
    · simp_rw [hv]
      calc
        _ = ∑ k, ((a i k*a j k : ℤ) : ℚ)/((D*D : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro k _
          push_cast
          ring
        _ = _ := by rw [← Finset.sum_div]; push_cast; rfl

lemma original_gram_codec (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (S m t D : ℕ) (a : Fin m → Fin t → ℤ) (v : Fin m → Fin t → ℚ)
    (hS : 2 ≤ S) (hm : m ≤ S+2) (ht : t ≤ S+1) (hD : 0 < D)
    (hDb : D ≤ 2^(6*S^2)) (ha : ∀ i j, (a i j).natAbs ≤ 2^(6*S^2))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(D : ℚ)) :
    (∃ E : ℕ, 0 < E ∧ E ≤ 2^(12*S^2) ∧
      ∀ i j, ∃ b : ℤ, b.natAbs ≤ 2^(14*(S+1)^2) ∧
        (∑ k, v i k*v j k) = (b : ℚ)/(E : ℚ)) ∧
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map
        (fun j => ∑ k, v i k*v j k)))).length ≤ 10^6*(S+3)^4 := by
  have hg := common_gram S m t D a v hS ht hD hDb ha hv
  refine ⟨hg,small_matrix_codec analytic S m _ hS hm ?_⟩
  rcases hg with ⟨E,hE,hEb,hg⟩
  intro i j
  rcases hg i j with ⟨b,hb,hrepr⟩
  have hred := reduced E b (∑ k, v i k*v j k) hE hrepr
  exact ⟨hred.1.trans (hb.trans (Nat.pow_le_pow_right (by omega) (by omega))),
    hred.2.trans (hEb.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))⟩

theorem auxiliaryMatrixInputBounds
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding) :
    Conway.Targets.convexAuxiliaryMatrixInputBounds := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro S m t D a v hS hm ht hD hDb ha hv
    exact original_gram_codec analytic S m t D a v hS hm ht hD hDb ha hv
  · intro S m A hS hm hA
    exact small_matrix_codec analytic S m A hS hm hA
  · intro S m t H v hS hm ht hv
    exact generic_gram_codec analytic S m t H v hS hm ht hv
  · intro m H u v hu hv t ht
    exact partial_dot_height m H u v hu hv t ht

#print axioms auxiliaryMatrixInputBounds

end LemmaAuxiliaryMatrix

theorem Conway.Proofs.convexAuxiliaryMatrixInputBounds
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding) :
    Conway.Targets.convexAuxiliaryMatrixInputBounds :=
  LemmaAuxiliaryMatrix.auxiliaryMatrixInputBounds analytic

#print axioms Conway.Proofs.convexAuxiliaryMatrixInputBounds
