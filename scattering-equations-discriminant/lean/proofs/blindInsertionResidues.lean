import ConwayLane.DoubleCopy.Lemmas
import Mathlib
set_option maxHeartbeats 1000000
theorem Conway.Proofs.blindInsertionResidues : Conway.Targets.blindInsertionResidues := by
  intro R _ n I _ _ p q M N u b c D T U S K
  have edge (s : Equiv.Perm (Fin (n+1))) (i : Fin n) (f : Fin (n+1) → R) :
      ∑ j, D s i j * f j = f (s i.castSucc) - f (s i.succ) := by
    simp [D, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have DT (s : Equiv.Perm (Fin (n+1))) : D s * (T s).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, edge s i (fun k => (T s).transpose k j), Matrix.one_apply]
    simp only [T, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      Fin.val_castSucc, Fin.val_succ]
    by_cases hij : i = j
    · subst j
      simp
    · rw [ite_eq_right hij]
      have h : (i.val ≤ j.val) ↔ (i.val+1 ≤ j.val) := by omega
      simp only [h, sub_self]
  have TD (s : Equiv.Perm (Fin (n+1))) (k l : Fin (n+1)) :
      ((D s).transpose * T s) k l =
        (if k = l then (1:R) else 0) - (if s (Fin.last n) = k then (1:R) else 0) := by
    let a := s.symm k
    let d := s.symm l
    let F := fun j : Fin (n+1) => if s j = k then (if d.val ≤ j.val then (1:R) else 0) else 0
    let G := fun j : Fin (n+1) => if s j = k then (if d.val < j.val then (1:R) else 0) else 0
    have HF : ∑ i : Fin n, F i.castSucc =
        (if d.val ≤ a.val then (1:R) else 0) - (if s (Fin.last n) = k then (1:R) else 0) := by
      have h : ∑ j, F j = if d.val ≤ a.val then (1:R) else 0 := by
        simp [F, ← Equiv.eq_symm_apply, a]
      rw [Fin.sum_univ_castSucc] at h
      have hlast : F (Fin.last n) = if s (Fin.last n) = k then (1:R) else 0 := by
        simp only [F, ite_eq_left (show d.val ≤ (Fin.last n).val from Nat.le_of_lt_succ d.isLt)]
      rw [hlast] at h
      exact eq_sub_of_add_eq h
    have HG : ∑ i : Fin n, G i.succ = if d.val < a.val then (1:R) else 0 := by
      have h : ∑ j, G j = if d.val < a.val then (1:R) else 0 := by
        simp [G, ← Equiv.eq_symm_apply, a]
      rw [Fin.sum_univ_succ, show G 0 = 0 by simp [G], zero_add] at h
      exact h
    have h : ((D s).transpose * T s) k l =
        (∑ i : Fin n, F i.castSucc) - (∑ i : Fin n, G i.succ) := by
      rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [T, D, F, G, d, Matrix.of_apply, Matrix.transpose_apply, sub_mul,
        ite_mul, one_mul, zero_mul, Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
    rw [h, HF, HG]
    by_cases hkl : k = l
    · subst l
      simp [a, d]
    · rw [ite_eq_right hkl]
      have hne : d ≠ a := fun h => hkl (s.symm.injective h.symm)
      simp only [show d.val ≤ a.val ↔ d.val < a.val by omega]
      abel
  have recov (s : Equiv.Perm (Fin (n+1))) (v : Fin (n+1) → R) (hv : (∑ i, v i) = 0) :
      (D s).transpose.mulVec ((T s).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec]
    funext i
    change ∑ k, ((D s).transpose * T s) i k * v k = v i
    simp only [TD, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hv, mul_zero, sub_zero]
    simp [ite_mul]
  refine ⟨fun s => ⟨DT s, recov s⟩, ?_⟩
  intro hMN hbu hc
  have col (j : Fin (n+1)) : ∑ i, U i j = 0 := by
    simp only [U, Matrix.of_apply, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hc]
    simp
  have proj (s : Equiv.Perm (Fin (n+1))) : (D s).transpose * T s * U = U := by
    ext i j
    have h := recov s (fun k => U k j) (col j)
    rw [Matrix.mulVec_mulVec] at h
    exact congrFun h i
  have cancel (s : Equiv.Perm (Fin (n+1))) : D s * Matrix.diagonal b * U = D s := by
    rw [Matrix.mul_assoc]
    ext i j
    have h (k : Fin (n+1)) :
        (Matrix.diagonal b * U) k j = (if k=j then (1:R) else 0) - c*u j := by
      rw [Matrix.diagonal_mul]
      simp only [U, Matrix.of_apply, mul_sub, mul_ite, hbu, mul_zero]
      rw [← mul_assoc, mul_left_comm (b k) c, hbu, mul_one]
    rw [Matrix.mul_apply, edge s i (fun k => (Matrix.diagonal b * U) k j), h, h]
    simp [D]
  have block (s t w : Equiv.Perm (Fin (n+1))) :
      D s * Matrix.diagonal b * (D t).transpose * (T t * U * (T w).transpose) =
      D s * (T w).transpose := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D t).transpose, ← Matrix.mul_assoc (D t).transpose,
      proj, ← Matrix.mul_assoc, cancel]
  have hSK : S * K = 1 := by
    ext ⟨i,a⟩ ⟨j,d⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ k, M i k * N k j * (D (p i) * (T (p j)).transpose) a d := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← block (p i) (q k) (p j), Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        simp only [S, K, Matrix.of_apply]
        ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Matrix.mul_apply, hMN, Matrix.one_apply]
        by_cases h : i = j
        · subst j
          simp [DT, Matrix.one_apply]
        · simp [Matrix.one_apply,h]
  exact ⟨hSK, mul_eq_one_comm.mp hSK⟩