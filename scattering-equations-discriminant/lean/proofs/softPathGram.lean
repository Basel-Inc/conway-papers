import ConwayLane.DoubleCopy.Lemmas

namespace AxSoft49
open Matrix
variable {n : ℕ} {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

private def edge (R : Type) [Ring R] (p : Equiv.Perm (Fin (n+1))) (j : Fin n) (i : Fin (n+1)) : R :=
  (if p j.succ = i then 1 else 0) - (if p j.castSucc = i then 1 else 0)

private def red (R : Type) [Ring R] (p : Equiv.Perm (Fin (n+1))) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j i => edge R p j i.succ

private theorem red_int (p : Equiv.Perm (Fin (n+1))) : IsUnit (red ℤ p).det := by
  let f : Fin (n+1) → Fin n → ℤ := fun i j =>
    (if j.val < (p.symm i).val then 1 else 0) - (if j.val < (p.symm 0).val then 1 else 0)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => f i.succ j
  have h : red ℤ p * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Fin n, edge ℤ p i k.succ * f k.succ j) = _
    have zero : f 0 j = 0 := sub_self _
    have e : (∑ k : Fin (n+1), edge ℤ p i k * f k j) =
        ∑ k : Fin n, edge ℤ p i k.succ * f k.succ j := by
      rw [Fin.sum_univ_succ, zero, mul_zero, zero_add]
    rw [← e]
    simp only [edge, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Fintype.sum_ite_eq, f, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  exact IsUnit.of_mul_eq_one U.det (by rw [← Matrix.det_mul, h, Matrix.det_one])

private theorem red_sq (p : Equiv.Perm (Fin (n+1))) :
    (red F p).det * (red F p).det = 1 := by
  have e : (Int.castRingHom F).mapMatrix (red ℤ p) = red F p := by
    ext i j
    change (Int.castRingHom F) (edge ℤ p i j.succ) = edge F p i j.succ
    simp [edge]
  rw [← e, ← RingHom.map_det, ← map_mul]
  rcases Int.isUnit_iff.mp (red_int p) with h | h <;> simp [h]

private def star (x : Fin (n+1) → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun j k => (if j = k then (x j.succ)⁻¹ else 0) + (x 0)⁻¹

private theorem star_det (x : Fin (n+1) → F) (hx : ∀ i, x i ≠ 0) :
    (star x).det = (∑ i, x i) / ∏ i, x i := by
  have h : star x = diagonal (fun i : Fin n => (x i.succ)⁻¹) *
      (1 + replicateCol Unit (fun i : Fin n => x i.succ) *
      replicateRow Unit (fun _ : Fin n => (x 0)⁻¹)) := by
    ext i j
    rw [diagonal_mul]
    simp only [star, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, Fintype.sum_unique]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (hx i.succ), one_mul]
    split_ifs <;> simp
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Finset.prod_inv_distrib, dotProduct, ← Finset.mul_sum, Fin.sum_univ_succ x, Fin.prod_univ_succ x]
  have hz := hx 0
  have he (a b : F) : b * (1 + (x 0)⁻¹ * a) = (x 0 + a) * (b * (x 0)⁻¹) := by
    calc
      _ = b * (x 0 * (x 0)⁻¹ + (x 0)⁻¹ * a) := by rw [mul_inv_cancel₀ hz]
      _ = _ := by ring
  rw [div_eq_mul_inv, _root_.mul_inv_rev]
  exact he _ _

private theorem sum_red (p : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    (∑ k, red F p j k) = -edge F p j 0 := by
  have h : (∑ i, edge F p j i) = 0 := by simp [edge, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

private theorem prod_star (p q : Equiv.Perm (Fin (n+1))) (j l : Fin n)
    (x : Fin (n+1) → F) :
    (∑ k, (∑ u, red F p j u * star x u k) * red F q l k) =
    ∑ i, edge F p j i * edge F q l i / x i := by
  have h (k : Fin n) : (∑ u, red F p j u * star x u k) =
      red F p j k * (x k.succ)⁻¹ + (-edge F p j 0) * (x 0)⁻¹ := by
    simp only [star, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Fintype.sum_ite_eq', ← Finset.sum_mul, sum_red]
  simp_rw [h, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_red, Fin.sum_univ_succ, add_comm]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [red, of_apply]
    ring

private theorem gram (M : Matrix ι ι F) (x : Fin (n+1) → F) (hx : ∀ i, x i ≠ 0)
    (σ : ι → Equiv.Perm (Fin (n+1))) :
    (Matrix.of (fun p q : Fin n × ι =>
      M p.2 q.2 * ∑ i, edge F (σ p.2) p.1 i * edge F (σ q.2) q.1 i / x i)).det =
      ((∑ i, x i) / ∏ i, x i) ^ Fintype.card ι * M.det ^ n := by
  let P := Matrix.blockDiagonal (fun b => red F (σ b))
  let Q := Matrix.kroneckerMap (fun u v => u * v) (star x) M
  have hP : P.det * P.det = 1 := by
    dsimp only [P]
    rw [Matrix.det_blockDiagonal, ← Finset.prod_mul_distrib]
    simp [red_sq]
  have hQ : Q.det = ((∑ i, x i) / ∏ i, x i) ^ Fintype.card ι * M.det ^ n := by
    rw [show Q = _ from rfl, Matrix.det_kronecker, star_det x hx, Fintype.card_fin]
  have h1 (j k : Fin n) (b c : ι) : (P * Q) (j,b) (k,c) =
      M b c * ∑ u, red F (σ b) j u * star x u k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P, Q, blockDiagonal_apply, kroneckerMap_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
    ring
  have h2 : (Matrix.of (fun p q : Fin n × ι =>
      M p.2 q.2 * ∑ i, edge F (σ p.2) p.1 i * edge F (σ q.2) q.1 i / x i)) =
      P * Q * Pᵀ := by
    ext ⟨j,b⟩ ⟨l,c⟩
    simp only [of_apply]
    rw [← prod_star, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [h1, transpose_apply, show ∀ d, P (l,c) (i,d) =
      if c = d then red F (σ c) l i else 0 from fun _ => rfl, mul_ite,
      mul_zero, Fintype.sum_ite_eq, mul_assoc]
  rw [h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hP, one_mul, hQ]
end AxSoft49

theorem Conway.Proofs.softPathGram : Conway.Targets.softPathGram := by
  intro F hF ι hι di n M x hx σ
  exact AxSoft49.gram M x hx σ
