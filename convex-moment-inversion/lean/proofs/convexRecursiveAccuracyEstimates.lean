import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 2000000
open scoped BigOperators
namespace LemmaAccuracy

def Clause01 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d)),
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Set.range h)) →
    ∃ p : Fin N → ℝ,
      (∀ i : Fin N, 0 < p i) ∧
      Finset.sum Finset.univ p = 1 ∧
      Finset.sum Finset.univ (fun i : Fin N => p i • h i) = 0)

def Clause02 : Prop :=
(∀ (N d : ℕ) (h : Fin N → Fin d → ℝ),
    (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range h)) →
    ∀ ell : Fin N → ℝ,
      ∃! z : Fin d → ℝ, Conway.Shared.convexZeroMoment N d h ell z)

def Clause03 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (z₀ zstar : EuclideanSpace ℝ (Fin d))
      (nu : ℝ),
    0 < N → 0 ≤ nu →
    let score : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => ell i + inner ℝ (h i) z
    let Z : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => Finset.sum Finset.univ (fun i : Fin N => Real.exp (score z i))
    let p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => Real.exp (score z i) / Z z
    Finset.sum Finset.univ
      (fun i : Fin N => Real.exp (score zstar i) • h i) = 0 →
    Real.log (Z z₀) - Real.log (Z zstar) ≤ nu ^ 2 / 2 →
    Finset.sum Finset.univ (fun i : Fin N => abs (p z₀ i - p zstar i)) ≤ nu)

def Clause04 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (p q : Fin N → ℝ) (M nu : ℝ),
    0 ≤ M → 0 ≤ nu →
    (∀ i : Fin N, ‖h i‖ ≤ M) →
    Finset.sum Finset.univ (fun i : Fin N => q i • h i) = 0 →
    Finset.sum Finset.univ (fun i : Fin N => abs (p i - q i)) ≤ nu →
    ‖Finset.sum Finset.univ (fun i : Fin N => p i • h i)‖ ≤ M * nu)

def Clause05 : Prop :=
(∀ (N : ℕ) (p approximate : Fin N → ℝ) (tau : ℝ),
    0 < tau → 2 * (N : ℝ) * tau < 1 →
    (∀ i : Fin N, 0 ≤ p i) →
    Finset.sum Finset.univ p = 1 →
    (∀ i : Fin N, abs (approximate i - p i) ≤ tau / 2) →
    let H : Finset (Fin N) := Finset.univ.filter
      (fun i : Fin N => 3 * tau / 2 ≤ approximate i)
    H.Nonempty ∧
      (∀ i : Fin N, i ∈ H → tau ≤ p i) ∧
      Finset.sum Finset.univ (fun i : Fin N => if i ∈ H then 0 else p i) ≤
        2 * (N : ℝ) * tau)

def Clause06 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (p : Fin N → ℝ) (H : Finset (Fin N)) (D : ℝ),
    0 ≤ D →
    (∀ i : Fin N, 0 ≤ p i) →
    Finset.sum Finset.univ p = 1 →
    0 < Finset.sum H p →
    (∀ i j : Fin N, ‖h i - h j‖ ≤ D) →
    let mu : EuclideanSpace ℝ (Fin d) :=
      Finset.sum Finset.univ (fun i : Fin N => p i • h i)
    let omitted : ℝ := Finset.sum Finset.univ
      (fun i : Fin N => if i ∈ H then 0 else p i)
    ∃ y : EuclideanSpace ℝ (Fin d),
      y ∈ convexHull ℝ (h '' (H : Set (Fin N))) ∧
      ‖y‖ ≤ ‖mu‖ + omitted * D)

def Clause07 : Prop :=
(∀ (N d : ℕ) (h : Fin N → Fin d → ℝ)
      (p q : Fin N → ℝ) (v : Fin d → ℝ)
      (c tau nu : ℝ) (H : Finset (Fin N)),
    0 < tau → 0 ≤ nu → nu ≤ tau / 2 →
    (∀ i : Fin N, 0 < p i ∧ 0 < q i) →
    (∀ i : Fin N, abs (p i - q i) ≤ nu) →
    (∀ i : Fin N, i ∈ H → tau ≤ p i) →
    (∀ i : Fin N, Real.log (p i) - Real.log (q i) =
      c + Finset.sum Finset.univ (fun k : Fin d => h i k * v k)) →
    ∀ i j : Fin N, i ∈ H → j ∈ H →
      abs (Finset.sum Finset.univ
        (fun k : Fin d => (h i k - h j k) * v k)) ≤ 4 * nu / tau)

def Clause08 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (H : Finset (Fin N)) (i₀ : Fin N),
    i₀ ∈ H →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      affineSpan ℝ (h '' (H : Set (Fin N))) →
    Submodule.span ℝ (h '' (H : Set (Fin N))) =
      Submodule.span ℝ
        ((fun i : Fin N => h i - h i₀) '' (H : Set (Fin N))))

def Clause09 : Prop :=
(∀ (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
      (p q : Fin N → ℝ) (delta tangent : EuclideanSpace ℝ (Fin d))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (H : Finset (Fin N)) (i₀ : Fin N) (c tau nu R : ℝ),
    i₀ ∈ H → 0 < tau → 0 ≤ nu → nu ≤ tau / 2 → 0 ≤ R →
    (∀ i : Fin N, 0 < p i ∧ 0 < q i) →
    (∀ i : Fin N, abs (p i - q i) ≤ nu) →
    (∀ i : Fin N, i ∈ H → tau ≤ p i) →
    (∀ i : Fin N, Real.log (p i) - Real.log (q i) =
      c + inner ℝ (v i) delta) →
    tangent ∈ S →
    (∀ i : Fin N, i ∈ H →
      inner ℝ (v i - v i₀) tangent = inner ℝ (v i - v i₀) delta) →
    (∀ (y : EuclideanSpace ℝ (Fin d)) (epsilon : ℝ),
      y ∈ S → 0 ≤ epsilon →
      (∀ i : Fin N, i ∈ H → abs (inner ℝ (v i - v i₀) y) ≤ epsilon) →
      ‖y‖ ≤ R * epsilon) →
    ‖tangent‖ ≤ 4 * R * nu / tau)

def Clause10 : Prop :=
(∀ (N d : ℕ) (h : Fin N → Fin d → ℝ)
      (ell : Fin N → ℝ) (z : Fin d → ℝ) (I : Finset (Fin N)),
    (∀ i : Fin N, i ∉ I → h i = 0) →
    ((∀ k : Fin d, Finset.sum Finset.univ
      (fun i : Fin N => h i k * Real.exp (ell i +
        Finset.sum Finset.univ (fun l : Fin d => h i l * z l))) = 0) ↔
     (∀ k : Fin d, Finset.sum I
      (fun i : Fin N => h i k * Real.exp (ell i +
        Finset.sum Finset.univ (fun l : Fin d => h i l * z l))) = 0)))

def Clause11 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (p : Fin N → ℝ),
    0 < d →
    (∀ i : Fin N, 0 < p i) →
    Finset.sum Finset.univ p = 1 →
    Finset.sum Finset.univ (fun i : Fin N => p i • h i) = 0 →
    Submodule.span ℝ (Set.range h) = ⊤ →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (h '' {i : Fin N | h i ≠ 0})))

def Clause12 : Prop :=
(∀ (N d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (h : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N)),
    (∀ i : Fin N, i ∈ H → h i ∈ V) →
    (∃ i : Fin N, i ∈ H ∧ h i ≠ 0) →
    Module.finrank ℝ
      ↥(V ⊓ (Submodule.span ℝ (h '' (H : Set (Fin N)))).orthogonal) <
      Module.finrank ℝ V)

def Clause13 : Prop :=
(∀ (d : ℕ) (V T : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (x s : EuclideanSpace ℝ (Fin d)),
    x ∈ V.orthogonal →
    s ∈ T →
    x + s ∈ (V ⊓ T.orthogonal).orthogonal)

def Clause14 : Prop :=
(∀ (N d q : ℕ) (h : Fin N → Fin q → ℝ)
      (K : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (v : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (s₀ s₁ : EuclideanSpace ℝ (Fin d))
      (z₀ z₁ : Fin q → ℝ) (A B : ℝ),
    let R : (Fin N → ℝ) → (Fin q → ℝ) → Prop :=
      fun ell' z => ∀ k : Fin q, Finset.sum Finset.univ
        (fun i : Fin N => h i k * Real.exp (ell' i +
          Finset.sum Finset.univ (fun l : Fin q => h i l * z l))) = 0
    let M : (Fin (q + 1) → Fin N) →
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      fun ι i k => Fin.cases (1 : ℝ) (fun r : Fin q => h (ι i) r) k
    0 ≤ A → 0 ≤ B →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range h)) →
    (∃ ι : Fin (q + 1) → Fin N, (M ι).det ≠ 0) →
    (∀ ι : Fin (q + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (q + 1), Finset.sum Finset.univ
        (fun j : Fin (q + 1) => abs (((M ι)⁻¹) k j)) ≤ B) →
    (∀ i : Fin N, ‖v i‖ ≤ A) →
    R (fun i : Fin N => ell i + inner ℝ (v i) s₀) z₀ →
    R (fun i : Fin N => ell i + inner ℝ (v i) s₁) z₁ →
    ‖(s₀ + K z₀) - (s₁ + K z₁)‖ ≤
      (1 + ‖K‖ * B * A) * ‖s₀ - s₁‖)

def Clause15 : Prop :=
(∀ (d N : ℕ) (G e : ℝ),
    0 < d → 0 < N → 1 ≤ G → 0 ≤ e → e ≤ 1 →
    let tau : ℝ := 1 / (64 * (N : ℝ) * G ^ 2)
    let nu : ℝ := e * tau / (64 * (d : ℝ) * G ^ 2)
    0 < tau ∧ 2 * (N : ℝ) * tau < 1 ∧
      nu ≤ tau / 2 ∧
      G * nu + 2 * (N : ℝ) * tau * G < 1 / G ∧
      (1 + G) * 4 * G * nu / tau ≤ e / (8 * (d : ℝ)))

def Clause16 : Prop :=
(∀ (T d : ℕ) (e : ℝ)
      (u : Fin (T + 1) → EuclideanSpace ℝ (Fin d)),
    0 < d → T ≤ d → 0 ≤ e →
    (∀ i : Fin T,
      ‖u i.succ - u i.castSucc‖ ≤ e / (8 * (d : ℝ))) →
    ‖u (Fin.last T) - u 0‖ ≤ e / 8)

lemma momentFromDistribution : Clause04 := by
  intro N d h p q M nu hM hnu hh hq hpq
  have heq : (∑ i, p i • h i) = ∑ i, (p i - q i) • h i := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hq, sub_zero]
  rw [heq]
  calc
    ‖∑ i, (p i - q i) • h i‖ ≤ ∑ i, ‖(p i - q i) • h i‖ := norm_sum_le _ _
    _ = ∑ i, abs (p i - q i) * ‖h i‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, abs (p i - q i) * M := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _)
    _ = (∑ i, abs (p i - q i)) * M := (Finset.sum_mul ..).symm
    _ ≤ nu * M := mul_le_mul_of_nonneg_right hpq hM
    _ = M * nu := mul_comm _ _

lemma zeroColumnDeletion : Clause10 := by
  intro N d h ell z I hz
  have heq (k : Fin d) :
      (∑ i : Fin N, h i k * Real.exp (ell i + ∑ l : Fin d, h i l * z l)) =
        ∑ i ∈ I, h i k * Real.exp (ell i + ∑ l : Fin d, h i l * z l) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    simp [hz i hi]
  simp_rw [heq]

lemma orthogonalStateInvariant : Clause13 := by
  intro d V T x s hx hs
  apply (Submodule.mem_orthogonal' _ _).2
  intro y hy
  rw [inner_add_left]
  have hxy := (Submodule.mem_orthogonal' V x).1 hx y hy.1
  have hsy := Submodule.inner_right_of_mem_orthogonal hs hy.2
  rw [hxy, hsy, add_zero]

lemma heavyThreshold : Clause05 := by
  classical
  intro N p approximate tau ht hNt hp hsum ha
  dsimp only
  let H : Finset (Fin N) := Finset.univ.filter (fun i => 3 * tau / 2 ≤ approximate i)
  have hh (i : Fin N) : i ∈ H ↔ 3 * tau / 2 ≤ approximate i := by simp [H]
  have hret (i : Fin N) (hi : i ∈ H) : tau ≤ p i := by
    have hx := (abs_le.mp (ha i)).2
    have hi' := (hh i).1 hi
    linarith
  have hdrop (i : Fin N) (hi : i ∉ H) : p i ≤ 2 * tau := by
    have hx := (abs_le.mp (ha i)).1
    have hi' : approximate i < 3 * tau / 2 := lt_of_not_ge (fun h => hi ((hh i).2 h))
    linarith
  have hmass : (∑ i : Fin N, if i ∈ H then 0 else p i) ≤ 2 * (N : ℝ) * tau := by
    calc
      _ ≤ ∑ i : Fin N, 2 * tau := Finset.sum_le_sum fun i _ => by
        split_ifs with hi
        · positivity
        · exact hdrop i hi
      _ = 2 * (N : ℝ) * tau := by simp; ring
  refine ⟨?_, hret, hmass⟩
  by_contra h
  have hEmpty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have : (1 : ℝ) ≤ 2 * (N : ℝ) * tau := by simpa [hEmpty, hsum] using hmass
  linarith

#print axioms momentFromDistribution
#print axioms zeroColumnDeletion
#print axioms orthogonalStateInvariant
#print axioms heavyThreshold

lemma tangentNormalComparison
    (sensitivity : Conway.Targets.convexCoefficientSensitivity) : Clause14 := by
  intro N d q h K v ell s₀ s₁ z₀ z₁ A B
  dsimp only
  intro hA hB hinter hbase hbound hv hz₀ hz₁
  have hz := sensitivity N q h B hB hinter hbase hbound
    (fun i => ell i + inner ℝ (v i) s₀)
    (fun i => ell i + inner ℝ (v i) s₁) z₀ z₁ hz₀ hz₁
  have hell : ‖(fun i => ell i + inner ℝ (v i) s₁) -
      (fun i => ell i + inner ℝ (v i) s₀)‖ ≤ A * ‖s₁ - s₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA (norm_nonneg _))).2
    intro i
    change ‖(ell i + inner ℝ (v i) s₁) -
      (ell i + inner ℝ (v i) s₀)‖ ≤ A * ‖s₁ - s₀‖
    rw [add_sub_add_left_eq_sub, ← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _))
  have hzbound : ‖z₀ - z₁‖ ≤ B * (A * ‖s₀ - s₁‖) := by
    rw [norm_sub_rev z₀ z₁]
    rw [norm_sub_rev s₀ s₁]
    exact hz.trans (mul_le_mul_of_nonneg_left hell hB)
  have hid : (s₀ + K z₀) - (s₁ + K z₁) =
      (s₀ - s₁) + K (z₀ - z₁) :=
    (add_sub_add_comm s₀ (K z₀) s₁ (K z₁)).trans
      (congrArg (fun w => (s₀ - s₁) + w) (map_sub K z₀ z₁).symm)
  rw [hid]
  have hsum := norm_add_le (s₀ - s₁) (K (z₀ - z₁))
  have hop : ‖K (z₀ - z₁)‖ ≤ ‖K‖ * ‖z₀ - z₁‖ := K.le_opNorm (z₀ - z₁)
  have hmul : ‖K‖ * ‖z₀ - z₁‖ ≤ ‖K‖ * (B * (A * ‖s₀ - s₁‖)) :=
    mul_le_mul_of_nonneg_left hzbound (norm_nonneg K)
  have hfinal : ‖s₀ - s₁‖ + ‖K‖ * (B * (A * ‖s₀ - s₁‖)) =
      (1 + ‖K‖ * B * A) * ‖s₀ - s₁‖ := by ring
  exact hsum.trans ((add_le_add le_rfl hop).trans
    ((add_le_add le_rfl hmul).trans_eq hfinal))

lemma finiteChainBound (T d : ℕ) (u : Fin (T + 1) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (hc : 0 ≤ c)
    (hstep : ∀ i : Fin T, ‖u i.succ - u i.castSucc‖ ≤ c) :
    ‖u (Fin.last T) - u 0‖ ≤ (T : ℝ) * c := by
  have hb : ∀ (k : ℕ) (hk : k ≤ T),
      ‖u ⟨k, by omega⟩ - u 0‖ ≤ (k : ℝ) * c := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : k < T := by omega
      have hi := ih (by omega : k ≤ T)
      have hs := hstep ⟨k, hk'⟩
      calc
        ‖u ⟨k + 1, by omega⟩ - u 0‖ =
            ‖(u ⟨k + 1, by omega⟩ - u ⟨k, by omega⟩) +
              (u ⟨k, by omega⟩ - u 0)‖ := by congr 1; abel
        _ ≤
            ‖u ⟨k + 1, by omega⟩ - u ⟨k, by omega⟩‖ +
              ‖u ⟨k, by omega⟩ - u 0‖ := norm_add_le _ _
        _ ≤ c + (k : ℝ) * c := add_le_add hs hi
        _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring
  exact hb T le_rfl

lemma additiveErrorBudget : Clause16 := by
  intro T d e u hd hTd he hstep
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hb := finiteChainBound T d u (e / (8 * (d : ℝ)))
    (by positivity) hstep
  calc
    _ ≤ (T : ℝ) * (e / (8 * (d : ℝ))) := hb
    _ ≤ (d : ℝ) * (e / (8 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hTd) (by positivity)
    _ = e / 8 := by field_simp

#print axioms tangentNormalComparison
#print axioms additiveErrorBudget

lemma positiveLogUpper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  calc
    _ = Real.log (a / b) := (Real.log_div ha.ne' hb.ne').symm
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (a - b) / b := by field_simp

lemma heavyLogBound (a b tau nu : ℝ) (ht : 0 < tau) (hn : 0 ≤ nu)
    (ha : tau / 2 ≤ a) (hb : tau / 2 ≤ b) (hab : abs (a - b) ≤ nu) :
    abs (Real.log a - Real.log b) ≤ 2 * nu / tau := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have upper (a b : ℝ) (ha' : 0 < a) (hb' : 0 < b)
      (hb : tau / 2 ≤ b) (hab : a - b ≤ nu) :
      Real.log a - Real.log b ≤ 2 * nu / tau := by
    calc
      _ ≤ (a - b) / b := positiveLogUpper a b ha' hb'
      _ ≤ nu / b := div_le_div_of_nonneg_right hab hb'.le
      _ ≤ nu / (tau / 2) := div_le_div_of_nonneg_left hn (by positivity) hb
      _ = 2 * nu / tau := by field_simp
  refine abs_le.mpr ⟨?_, upper a b ha' hb' hb (abs_le.mp hab).2⟩
  have h := upper b a hb' ha' ha (by linarith [(abs_le.mp hab).1])
  linarith

lemma heavyLogRatio : Clause07 := by
  intro N d h p q v c tau nu H ht hn hnt hpos hdiff hheavy hrel i j hi hj
  have hlog (k : Fin N) (hk : k ∈ H) :
      abs (Real.log (p k) - Real.log (q k)) ≤ 2 * nu / tau := by
    apply heavyLogBound (p k) (q k) tau nu ht hn
    · linarith [hheavy k hk]
    · have hab := (abs_le.mp (hdiff k)).2
      linarith [hheavy k hk]
    · exact hdiff k
  have heq : (∑ k : Fin d, (h i k - h j k) * v k) =
      (Real.log (p i) - Real.log (q i)) -
        (Real.log (p j) - Real.log (q j)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hrel i, hrel j]
    ring
  rw [heq]
  calc
    _ ≤ abs (Real.log (p i) - Real.log (q i)) +
        abs (Real.log (p j) - Real.log (q j)) := abs_sub _ _
    _ ≤ 2 * nu / tau + 2 * nu / tau := add_le_add (hlog i hi) (hlog j hj)
    _ = 4 * nu / tau := by ring

lemma heavyComponent (logRatio : Clause07) : Clause09 := by
  intro N d v p q delta tangent S H i₀ c tau nu R hi ht hn hnt hR
    hpos hdiff hheavy hrel htan hmeasurement hrecover
  apply (hrecover tangent (4 * nu / tau) htan (by positivity) ?_).trans_eq
    (by ring)
  intro i hi'
  rw [hmeasurement i hi']
  have h := logRatio N d (fun i k => v i k) p q (fun k => delta k)
    c tau nu H ht hn hnt hpos hdiff hheavy
  have hl (i : Fin N) : Real.log (p i) - Real.log (q i) =
      c + ∑ k : Fin d, v i k * delta k := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hrel i
  have hm := h hl i i₀ hi' hi
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, mul_comm] using hm

#print axioms heavyLogRatio
#print axioms heavyComponent

lemma localPrecisionBudget : Clause15 := by
  intro d N G e hd hN hG he he1
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hG' : 0 < G := by linarith
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd'
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hG0 : G ≠ 0 := ne_of_gt hG'
  have hGG : 1 ≤ G ^ 2 := by nlinarith
  dsimp only
  set tau : ℝ := 1 / (64 * (N : ℝ) * G ^ 2)
  set nu : ℝ := e * tau / (64 * (d : ℝ) * G ^ 2)
  have ht : 0 < tau := by dsimp [tau]; positivity
  have hn : 0 ≤ nu := by dsimp [nu]; positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfactor : 2 * e ≤ 64 * (d : ℝ) * G ^ 2 := by
    nlinarith [mul_le_mul hd1 hGG (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (d : ℝ))]
  have hnt : nu ≤ tau / 2 := by
    dsimp [nu]
    apply (div_le_iff₀ (by positivity : 0 < 64 * (d : ℝ) * G ^ 2)).2
    nlinarith [mul_le_mul_of_nonneg_right hfactor ht.le]
  have hmass : 2 * (N : ℝ) * tau = 1 / (32 * G ^ 2) := by
    dsimp [tau]; field_simp <;> ring
  have hmassG : 2 * (N : ℝ) * tau * G = 1 / (32 * G) := by
    dsimp [tau]; field_simp <;> ring
  have htupper : tau ≤ 1 / (64 * G ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hN' (sq_nonneg G)]
  have hGt : G * tau ≤ 1 / (64 * G) := by
    calc
      _ ≤ G * (1 / (64 * G ^ 2)) := mul_le_mul_of_nonneg_left htupper hG'.le
      _ = 1 / (64 * G) := by field_simp <;> ring
  refine ⟨ht, ?_, hnt, ?_, ?_⟩
  · rw [hmass]
    apply (div_lt_iff₀ (by positivity : 0 < 32 * G ^ 2)).2
    nlinarith
  · rw [hmassG]
    have hGn : G * nu ≤ 1 / (64 * G) :=
      (mul_le_mul_of_nonneg_left (by linarith : nu ≤ tau) hG'.le).trans hGt
    have : 1 / (64 * G) + 1 / (32 * G) < 1 / G := by
      field_simp
      nlinarith
    linarith
  · have hid : (1 + G) * 4 * G * nu / tau =
        e * (1 + G) / (16 * (d : ℝ) * G) := by
      dsimp [nu]
      field_simp
      ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity : 0 < 16 * (d : ℝ) * G)
      (by positivity : 0 < 8 * (d : ℝ))).2
    nlinarith [mul_nonneg he (show 0 ≤ (d : ℝ) * (G - 1) by positivity)]

#print axioms localPrecisionBudget

lemma strictDimensionDrop : Clause12 := by
  intro N d V h H hmem hnonzero
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne inf_le_left
  intro heq
  rcases hnonzero with ⟨i, hi, hne⟩
  have hv : h i ∈ V ⊓ (Submodule.span ℝ (h '' (H : Set (Fin N)))).orthogonal := by
    rw [heq]
    exact hmem i hi
  have hs : h i ∈ Submodule.span ℝ (h '' (H : Set (Fin N))) :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hz := Submodule.inner_right_of_mem_orthogonal hs hv.2
  exact hne (inner_self_eq_zero.mp hz)

#print axioms strictDimensionDrop


lemma heavyAffineDirections : Clause08 := by
  classical
  intro N d h H i₀ hi₀ hzero
  let points : Set (EuclideanSpace ℝ (Fin d)) := h '' (H : Set (Fin N))
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun i : Fin N => h i - h i₀) '' (H : Set (Fin N)))
  have hp : h i₀ ∈ points := ⟨i₀, hi₀, rfl⟩
  have hdir : (affineSpan ℝ points).direction = T := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp]
    simp only [points, T, Set.image_image, Function.comp_def, vsub_eq_sub]
  have hbase : h i₀ ∈ T := by
    have hh := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ points hp) hzero
    rw [hdir] at hh
    simpa only [vsub_eq_sub, sub_zero] using hh
  change Submodule.span ℝ points = T
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨i, hi, rfl⟩
    change h i ∈ T
    have hh : h i - h i₀ ∈ T := Submodule.subset_span ⟨i, hi, rfl⟩
    have hsum := T.add_mem hh hbase
    rw [sub_add_cancel] at hsum
    exact hsum
  · apply Submodule.span_le.mpr
    rintro y ⟨i, hi, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      (Submodule.subset_span hp)

#print axioms heavyAffineDirections


lemma heavyConditionalMean : Clause06 := by
  classical
  intro N d h p H D hD hp htotal hmass hdiam
  dsimp only
  let mu := ∑ i : Fin N, p i • h i
  let y := H.centerMass p h
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun i => p i • (y - h i)
  have hy : y ∈ convexHull ℝ (h '' (H : Set (Fin N))) :=
    H.centerMass_mem_convexHull (fun i _ => hp i) hmass (fun i hi => ⟨i, hi, rfl⟩)
  have hdist (j : Fin N) : ‖y - h j‖ ≤ D := by
    have hc : convexHull ℝ (h '' (H : Set (Fin N))) ⊆ Metric.closedBall (h j) D := by
      apply convexHull_min _ (convex_closedBall (h j) D)
      rintro z ⟨i, hi, rfl⟩
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hdiam i j
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hc hy
  have hcenter : (∑ i ∈ H, p i) • y = ∑ i ∈ H, p i • h i := by
    dsimp [y, Finset.centerMass]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hmass), one_smul]
  have hHsum : ∑ i ∈ H, u i = 0 := by
    dsimp [u]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hcenter, sub_self]
  have hrestricted : (∑ i : Fin N, if i ∈ H then u i else 0) = 0 := by
    calc
      _ = ∑ i ∈ H, if i ∈ H then u i else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ H)
        intro i _ hi
        simp [hi]
      _ = ∑ i ∈ H, u i := Finset.sum_congr rfl (fun i hi => by simp [hi])
      _ = 0 := hHsum
  have hall : (∑ i : Fin N, u i) = y - mu := by
    dsimp [u, mu]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, htotal, one_smul]
  have hsplit : (∑ i : Fin N, u i) =
      (∑ i : Fin N, if i ∈ H then u i else 0) +
      (∑ i : Fin N, if i ∈ H then 0 else u i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ H <;> simp [hi]
  rw [hrestricted, zero_add] at hsplit
  have hout : (∑ i : Fin N, if i ∈ H then 0 else u i) = y - mu := hsplit.symm.trans hall
  have hnorm : ‖y - mu‖ ≤ (∑ i : Fin N, if i ∈ H then 0 else p i) * D := by
    rw [← hout]
    calc
      _ ≤ ∑ i : Fin N, ‖if i ∈ H then 0 else u i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, (if i ∈ H then 0 else p i) * D := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ H
        · simp [hi]
        · simp only [hi, if_false, u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i)]
          exact mul_le_mul_of_nonneg_left (hdist i) (hp i)
      _ = _ := (Finset.sum_mul ..).symm
  refine ⟨y, hy, ?_⟩
  calc
    ‖y‖ = ‖mu + (y - mu)‖ := by congr 1; abel
    _ ≤ ‖mu‖ + ‖y - mu‖ := norm_add_le _ _
    _ ≤ _ := by
      change ‖mu‖ + ‖y - mu‖ ≤ ‖mu‖ + (∑ i : Fin N, if i ∈ H then 0 else p i) * D
      linarith

#print axioms heavyConditionalMean


lemma positiveBalanceFromInterior : Clause01 := by
  classical
  intro N d h hinter
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hinter) with ⟨rho, hrho, hball⟩
  let v : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, h i
  let alpha : ℝ := rho / (2 * (‖v‖ + 1))
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have haeq : alpha * (‖v‖ + 1) = rho / 2 := by dsimp [alpha]; field_simp
  have hsmall : ‖(-alpha) • v‖ < rho := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos halpha]
    nlinarith [norm_nonneg v]
  have hx : (-alpha) • v ∈ convexHull ℝ (Set.range h) :=
    hball (by simpa only [Metric.mem_ball, dist_zero_right] using hsmall)
  rw [convexHull_range_eq_exists_affineCombination] at hx
  rcases hx with ⟨s, w, hw, hws, heq⟩
  let q : Fin N → ℝ := fun i => if i ∈ s then w i else 0
  have hq (i : Fin N) : 0 ≤ q i := by dsimp [q]; split_ifs with hi; exact hw i hi; rfl
  have sumRestricted {E : Type} [AddCommMonoid E] (f : Fin N → E) :
      (∑ i : Fin N, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
    calc
      _ = ∑ i ∈ s, if i ∈ s then f i else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i _ hi
        simp [hi]
      _ = _ := Finset.sum_congr rfl (fun i hi => by simp [hi])
  have hqsum : (∑ i : Fin N, q i) = 1 := by
    change (∑ i : Fin N, if i ∈ s then w i else 0) = 1
    rw [sumRestricted]
    exact hws
  have hqmoment : (∑ i : Fin N, q i • h i) = (-alpha) • v := by
    have heq' : (∑ i ∈ s, w i • h i) = (-alpha) • v := by
      rw [Finset.affineCombination_eq_linear_combination s h w hws] at heq
      exact heq
    change (∑ i : Fin N, (if i ∈ s then w i else 0) • h i) = _
    simp only [ite_smul, zero_smul]
    rw [sumRestricted]
    exact heq'
  let den : ℝ := 1 + (N : ℝ) * alpha
  have hden : 0 < den := by dsimp [den]; positivity
  refine ⟨fun i => (q i + alpha) / den, ?_, ?_, ?_⟩
  · intro i
    exact div_pos (by linarith [hq i]) hden
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hqsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self (ne_of_gt hden)
  · simp_rw [div_eq_mul_inv, mul_smul, add_smul]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ i : Fin N, q i • den⁻¹ • h i) =
        den⁻¹ • ∑ i : Fin N, q i • h i := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
    have hsecond : (∑ i : Fin N, alpha • den⁻¹ • h i) =
        den⁻¹ • alpha • v := by
      dsimp [v]
      rw [Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
    rw [hfirst, hsecond, hqmoment]
    simp only [neg_smul, smul_neg, neg_add_cancel]

#print axioms positiveBalanceFromInterior


lemma activeSupportInterior : Clause11 := by
  classical
  intro N d h p hd hp hpsum hbalance hspan
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (EuclideanSpace ℝ (Fin d)) := h '' {i : Fin N | h i ≠ 0}
  let C : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ S
  let H : Finset (Fin N) := Finset.univ.filter (fun i => h i ≠ 0)
  have hex : ∃ i : Fin N, h i ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hbot : Submodule.span ℝ (Set.range h) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      rintro z ⟨i, rfl⟩
      exact hn i
    let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hm : ones ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [← hbot, hspan]
      trivial
    have hz : ones = 0 := (Submodule.mem_bot ℝ).mp hm
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, hd⟩) hz
    norm_num [ones] at hc
  rcases hex with ⟨i₀, hi₀⟩
  have hmass : 0 < ∑ i ∈ H, p i := by
    apply Finset.sum_pos' (fun i _ => (hp i).le)
    exact ⟨i₀, by simp [H, hi₀], hp i₀⟩
  have hHsum : (∑ i ∈ H, p i • h i) = 0 := by
    calc
      _ = ∑ i : Fin N, p i • h i := by
        apply Finset.sum_subset (Finset.subset_univ H)
        intro i _ hi
        have hz : h i = 0 := by simpa [H] using hi
        simp [hz]
      _ = 0 := hbalance
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := by
    have hy : H.centerMass p h ∈ C :=
      H.centerMass_mem_convexHull (fun i _ => (hp i).le) hmass
        (fun i hi => ⟨i, by simpa [H] using hi, rfl⟩)
    simpa only [Finset.centerMass, hHsum, smul_zero] using hy
  have hzeroA : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ C :=
    subset_affineSpan ℝ C hzero
  have hdir : (affineSpan ℝ C).direction = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    by_cases hi : h i = 0
    · simp [hi]
    · have hm : h i ∈ affineSpan ℝ C :=
        subset_affineSpan ℝ C (subset_convexHull ℝ S ⟨i, hi, rfl⟩)
      change h i ∈ (affineSpan ℝ C).direction
      have hh := AffineSubspace.vsub_mem_direction hm hzeroA
      simpa only [vsub_eq_sub, sub_zero] using hh
  have hA : affineSpan ℝ C = ⊤ := by
    have hh := (AffineSubspace.direction_eq_self_iff_zero_mem
      (s := affineSpan ℝ C)).mpr hzeroA
    rw [hdir] at hh
    calc
      affineSpan ℝ C = ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) := hh.symm
      _ = ⊤ := by ext y; rfl
  have hconv : Convex ℝ C := convex_convexHull ℝ S
  have hint : (interior C).Nonempty := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr hA
  by_contra hbad
  obtain ⟨f, hf, hsupport⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hconv hbad hint
  have hfi (i : Fin N) : f (h i) ≤ 0 := by
    by_cases hi : h i = 0
    · simp [hi]
    · simpa only [map_zero] using hsupport (h i) (subset_convexHull ℝ S ⟨i, hi, rfl⟩)
  have hsumf : (∑ i : Fin N, p i * f (h i)) = 0 := by
    have hh := congrArg f hbalance
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hh
  have hterm : ∀ i : Fin N, p i * f (h i) = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
        mul_nonpos_of_nonneg_of_nonpos (hp i).le (hfi i))).mp hsumf
    exact fun i => hh i (Finset.mem_univ i)
  have hfzero (i : Fin N) : f (h i) = 0 :=
    (mul_eq_zero.mp (hterm i)).resolve_left (ne_of_gt (hp i))
  have hker : Submodule.span ℝ (Set.range h) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact hfzero i
  apply hf
  ext y
  have hy : y ∈ f.ker := hker (by rw [hspan]; trivial)
  exact hy

#print axioms activeSupportInterior


def FinitePinskerContract : Prop :=
  ∀ (N : ℕ) (p q : Fin N → ℝ),
    (∀ i : Fin N, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin N, p i) = 1 → (∑ i : Fin N, q i) = 1 →
    (∑ i : Fin N, abs (p i - q i)) ^ 2 ≤
      2 * ∑ i : Fin N, p i * Real.log (p i / q i)

lemma distributionFromPinsker (pinsker : FinitePinskerContract) : Clause03 := by
  classical
  intro N d h ell z₀ zstar nu hN hnu
  dsimp only
  let score : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun z i => ell i + inner ℝ (h i) z
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun z => ∑ i : Fin N, Real.exp (score z i)
  let p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun z i => Real.exp (score z i) / Z z
  intro hroot hgap
  have hZ (z : EuclideanSpace ℝ (Fin d)) : 0 < Z z := by
    apply Finset.sum_pos' (fun i _ => (Real.exp_pos (score z i)).le)
    exact ⟨⟨0, hN⟩, Finset.mem_univ _, Real.exp_pos _⟩
  have hp (z : EuclideanSpace ℝ (Fin d)) (i : Fin N) : 0 < p z i :=
    div_pos (Real.exp_pos _) (hZ z)
  have hsum (z : EuclideanSpace ℝ (Fin d)) : (∑ i : Fin N, p z i) = 1 := by
    dsimp [p]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hZ z))
  have hlogp (z : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
      Real.log (p z i) = score z i - Real.log (Z z) := by
    change Real.log (Real.exp (score z i) / Z z) = _
    rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (hZ z)), Real.log_exp]
  have hnormalized : (∑ i : Fin N, p zstar i • h i) = 0 := by
    calc
      _ = (Z zstar)⁻¹ • ∑ i : Fin N, Real.exp (score zstar i) • h i := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change (Real.exp (score zstar i) / Z zstar) • h i =
          (Z zstar)⁻¹ • (Real.exp (score zstar i) • h i)
        rw [smul_smul]
        congr 1
        simp only [div_eq_mul_inv, mul_comm]
      _ = 0 := by rw [hroot, smul_zero]
  have hmeasure : (∑ i : Fin N, p zstar i * inner ℝ (h i) (zstar - z₀)) = 0 := by
    have hh := congrArg (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ y (zstar - z₀)) hnormalized
    simpa only [sum_inner, inner_smul_left, conj_trivial, inner_zero_left] using hh
  have hlog (i : Fin N) : Real.log (p zstar i / p z₀ i) =
      inner ℝ (h i) (zstar - z₀) + (Real.log (Z z₀) - Real.log (Z zstar)) := by
    rw [Real.log_div (ne_of_gt (hp zstar i)) (ne_of_gt (hp z₀ i)), hlogp, hlogp]
    dsimp [score]
    rw [inner_sub_right]
    ring
  have hKL : (∑ i : Fin N, p zstar i * Real.log (p zstar i / p z₀ i)) =
      Real.log (Z z₀) - Real.log (Z zstar) := by
    simp_rw [hlog, mul_add]
    rw [Finset.sum_add_distrib, hmeasure, ← Finset.sum_mul, hsum, one_mul, zero_add]
  have hh := pinsker N (p zstar) (p z₀) (fun i => ⟨hp zstar i, hp z₀ i⟩) (hsum zstar) (hsum z₀)
  rw [hKL] at hh
  have hsquare : (∑ i : Fin N, abs (p z₀ i - p zstar i)) ^ 2 ≤ nu ^ 2 := by
    simp_rw [abs_sub_comm (p zstar _) (p z₀ _)] at hh
    exact hh.trans (by linarith)
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hnu).mp hsquare

#print axioms distributionFromPinsker

def FiniteAnalyticContracts : Prop :=
(∀ (N d : ℕ) (h : Fin N → Fin d → ℝ),
    (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range h)) →
    ∀ ell : Fin N → ℝ,
      ∃! z : Fin d → ℝ, Conway.Shared.convexZeroMoment N d h ell z) ∧

(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (z₀ zstar : EuclideanSpace ℝ (Fin d))
      (nu : ℝ),
    0 < N → 0 ≤ nu →
    let score : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => ell i + inner ℝ (h i) z
    let Z : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => Finset.sum Finset.univ (fun i : Fin N => Real.exp (score z i))
    let p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => Real.exp (score z i) / Z z
    Finset.sum Finset.univ
      (fun i : Fin N => Real.exp (score zstar i) • h i) = 0 →
    Real.log (Z z₀) - Real.log (Z zstar) ≤ nu ^ 2 / 2 →
    Finset.sum Finset.univ (fun i : Fin N => abs (p z₀ i - p zstar i)) ≤ nu)

lemma accuracyFromExplicitContracts
    (analytic : FiniteAnalyticContracts)
    (sensitivity : Conway.Targets.convexCoefficientSensitivity) :
    Conway.Targets.convexRecursiveAccuracyEstimates := by
  change Clause01 ∧ Clause02 ∧ Clause03 ∧ Clause04 ∧ Clause05 ∧
    Clause06 ∧ Clause07 ∧ Clause08 ∧ Clause09 ∧ Clause10 ∧ Clause11 ∧
    Clause12 ∧ Clause13 ∧ Clause14 ∧ Clause15 ∧ Clause16
  rcases analytic with ⟨a2, a3⟩
  exact ⟨positiveBalanceFromInterior, a2, a3, momentFromDistribution, heavyThreshold, heavyConditionalMean,
    heavyLogRatio, heavyAffineDirections, heavyComponent heavyLogRatio, zeroColumnDeletion,
    activeSupportInterior, strictDimensionDrop, orthogonalStateInvariant,
    tangentNormalComparison sensitivity, localPrecisionBudget, additiveErrorBudget⟩

#print axioms accuracyFromExplicitContracts

lemma accuracyFromBirchPinsker
    (birch : Clause02) (pinsker : FinitePinskerContract)
    (sensitivity : Conway.Targets.convexCoefficientSensitivity) :
    Conway.Targets.convexRecursiveAccuracyEstimates :=
  accuracyFromExplicitContracts ⟨birch, distributionFromPinsker pinsker⟩ sensitivity

#print axioms accuracyFromBirchPinsker

end LemmaAccuracy



set_option maxHeartbeats 1000000

namespace LemmaAccuracyPinsker

open scoped BigOperators

-- Helper for the already approved convexRecursiveAccuracyEstimates clause03.
-- This is not the finite Pinsker inequality or a completed target proof.
lemma finiteGibbs {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have hi (i : ι) : p i - q i ≤ p i * Real.log (p i / q i) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))] at hl
    have hm := mul_le_mul_of_nonneg_left hl (le_of_lt (hp i))
    have hc : p i * (q i / p i - 1) = q i - p i := by
      field_simp [ne_of_gt (hp i)]
      <;> ring
    rw [hc] at hm
    rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hi i)
  simpa only [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] using hs

lemma finiteLogSum {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * Real.log (a i / b i) := by
  let A : ℝ := ∑ i, a i
  let B : ℝ := ∑ i, b i
  have hA' : 0 < A := hA
  have hB' : 0 < B := hB
  have hsumA : (∑ i, a i / A) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hA')
  have hsumB : (∑ i, b i / B) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hB')
  have hlog (i : ι) : Real.log ((a i / A) / (b i / B)) =
      Real.log (a i / b i) - Real.log (A / B) := by
    rw [Real.log_div (ne_of_gt (div_pos (ha i) hA'))
      (ne_of_gt (div_pos (hb i) hB')),
      Real.log_div (ne_of_gt (ha i)) (ne_of_gt hA'),
      Real.log_div (ne_of_gt (hb i)) (ne_of_gt hB'),
      Real.log_div (ne_of_gt (ha i)) (ne_of_gt (hb i)),
      Real.log_div (ne_of_gt hA') (ne_of_gt hB')]
    ring
  have hg := finiteGibbs (fun i => a i / A) (fun i => b i / B)
    (fun i => div_pos (ha i) hA') (fun i => div_pos (hb i) hB') hsumA hsumB
  simp_rw [hlog] at hg
  have hh := mul_nonneg hA'.le hg
  have hc : A * (∑ i, (a i / A) *
      (Real.log (a i / b i) - Real.log (A / B))) =
      (∑ i, a i * Real.log (a i / b i)) - A * Real.log (A / B) := by
    calc
      _ = ∑ i, a i * (Real.log (a i / b i) - Real.log (A / B)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [ne_of_gt hA']
      _ = _ := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hc] at hh
  change A * Real.log (A / B) ≤ _
  linarith

#print axioms finiteGibbs
#print axioms finiteLogSum


lemma binaryPinsker (p q : ℝ) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) +
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let f : ℝ → ℝ := fun t => t * (Real.log t - Real.log q) +
    (1 - t) * (Real.log (1 - t) - Real.log (1 - q)) - 2 * (t - q) ^ 2
  let g : ℝ → ℝ := fun t => Real.log t - Real.log q - Real.log (1 - t) +
    Real.log (1 - q) - 4 * (t - q)
  let g' : ℝ → ℝ := fun t => 1 / t + 1 / (1 - t) - 4
  have hdf (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hi := hasDerivAt_id t
    have ho := (hasDerivAt_const t (1 : ℝ)).sub hi
    have hh := ((hi.mul ((hi.log ht0).sub_const (Real.log q))).add
      (ho.mul ((ho.log ht1).sub_const (Real.log (1 - q))))).sub
      (((hi.sub_const q).pow 2).const_mul 2)
    change HasDerivAt f _ t at hh
    convert hh using 1 <;> dsimp [g] <;> field_simp [ht0, ht1] <;> ring
  have hdg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hi := hasDerivAt_id t
    have ho := (hasDerivAt_const t (1 : ℝ)).sub hi
    have hh := ((((hi.log ht0).sub_const (Real.log q)).sub (ho.log ht1)).add_const
      (Real.log (1 - q))).sub ((hi.sub_const q).const_mul 4)
    change HasDerivAt g _ t at hh
    convert hh using 1 <;> dsimp [g'] <;> field_simp [ht0, ht1] <;> ring
  have hgpos (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ g' t := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hid : g' t * (t * (1 - t)) = (2 * t - 1) ^ 2 := by
      dsimp [g']
      field_simp [ht0, ht1]
      <;> ring
    exact nonneg_of_mul_nonneg_right
      (by rw [mul_comm, hid]; exact sq_nonneg _) (mul_pos ht.1 (sub_pos.mpr ht.2))
  have hconv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1)
      (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdf t (by simpa only [interior_Ioo] using ht)).hasDerivWithinAt)
      (fun t ht => (hdg t (by simpa only [interior_Ioo] using ht)).hasDerivWithinAt)
    intro t ht
    exact hgpos t (by simpa only [interior_Ioo] using ht)
  have hgq : g q = 0 := by dsimp [g]; ring
  have hfq : f q = 0 := by dsimp [f]; simp
  have hmin : f q ≤ f p := by
    rcases lt_trichotomy q p with hlt | heq | hlt
    · have hh := hconv.le_slope_of_hasDerivAt hq hp hlt (hdf q hq)
      rw [hgq, slope_def_field] at hh
      have hh' := (le_div_iff₀ (sub_pos.mpr hlt)).mp hh
      linarith
    · subst p
      exact le_rfl
    · have hh := hconv.slope_le_of_hasDerivAt hp hq hlt (hdf q hq)
      rw [hgq, slope_def_field] at hh
      have hh' := (div_le_iff₀ (sub_pos.mpr hlt)).mp hh
      linarith
  rw [hfq] at hmin
  rw [Real.log_div (ne_of_gt hp.1) (ne_of_gt hq.1),
    Real.log_div (ne_of_gt (sub_pos.mpr hp.2)) (ne_of_gt (sub_pos.mpr hq.2))]
  dsimp [f] at hmin
  linarith

#print axioms binaryPinsker



lemma finiteLogSumOn {N : ℕ} (s : Finset (Fin N)) (hs : s.Nonempty)
    (a b : Fin N → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  have hsa : 0 < ∑ i ∈ s, a i :=
    Finset.sum_pos' (fun i _ => (ha i).le) (by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, ha i⟩)
  have hsb : 0 < ∑ i ∈ s, b i :=
    Finset.sum_pos' (fun i _ => (hb i).le) (by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, hb i⟩)
  have hh := finiteLogSum (fun i : s => a i) (fun i : s => b i)
    (fun i => ha i) (fun i => hb i)
    (by simpa only [Finset.sum_coe_sort] using hsa)
    (by simpa only [Finset.sum_coe_sort] using hsb)
  calc
    _ ≤ ∑ i : s, a i * Real.log (a i / b i) := by
      simpa only [Finset.sum_coe_sort] using hh
    _ = _ := Finset.sum_coe_sort s (fun i : Fin N => a i * Real.log (a i / b i))

lemma finitePinsker (N : ℕ) (p q : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) :
    (∑ i, abs (p i - q i)) ^ 2 ≤ 2 * ∑ i, p i * Real.log (p i / q i) := by
  classical
  by_cases heq : p = q
  · subst q
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (finiteGibbs p p hp hp hpsum hpsum)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hlt : ∃ j, p j < q j := by
    by_contra hn
    push Not at hn
    have hstrict : q i < p i := by
      rcases lt_or_eq_of_le (hn i) with hh | hh
      · exact hh
      · exact (hi hh.symm).elim
    have hh := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hn j)
      ⟨i, Finset.mem_univ _, hstrict⟩
    linarith
  have hgt : ∃ j, q j < p j := by
    by_contra hn
    push Not at hn
    have hstrict : p i < q i := by
      rcases lt_or_eq_of_le (hn i) with hh | hh
      · exact hh
      · exact (hi hh).elim
    have hh := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hn j)
      ⟨i, Finset.mem_univ _, hstrict⟩
    linarith
  let H : Finset (Fin N) := Finset.univ.filter (fun j => q j ≤ p j)
  have hH : H.Nonempty := by
    obtain ⟨j, hj⟩ := hgt
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.le⟩⟩
  have hHc : Hᶜ.Nonempty := by
    obtain ⟨j, hj⟩ := hlt
    refine ⟨j, Finset.mem_compl.mpr ?_⟩
    intro hm
    have hh : q j ≤ p j := (Finset.mem_filter.mp hm).2
    linarith
  let A : ℝ := ∑ j ∈ H, p j
  let B : ℝ := ∑ j ∈ H, q j
  have positiveSum (s : Finset (Fin N)) (hs : s.Nonempty)
      (r : Fin N → ℝ) (hr : ∀ j, 0 < r j) : 0 < ∑ j ∈ s, r j :=
    Finset.sum_pos' (fun j _ => (hr j).le)
      (by obtain ⟨j, hj⟩ := hs; exact ⟨j, hj, hr j⟩)
  have hpParts : A + (∑ j ∈ Hᶜ, p j) = 1 := by
    simpa only [A] using (Finset.sum_add_sum_compl H p).trans hpsum
  have hqParts : B + (∑ j ∈ Hᶜ, q j) = 1 := by
    simpa only [B] using (Finset.sum_add_sum_compl H q).trans hqsum
  have hpc : (∑ j ∈ Hᶜ, p j) = 1 - A := by linarith
  have hqc : (∑ j ∈ Hᶜ, q j) = 1 - B := by linarith
  have hAp : 0 < A := positiveSum H hH p hp
  have hBp : 0 < B := positiveSum H hH q hq
  have hA1 : A < 1 := by linarith [positiveSum Hᶜ hHc p hp]
  have hB1 : B < 1 := by linarith [positiveSum Hᶜ hHc q hq]
  have hblock := add_le_add (finiteLogSumOn H hH p q hp hq)
    (finiteLogSumOn Hᶜ hHc p q hp hq)
  rw [Finset.sum_add_sum_compl] at hblock
  change A * Real.log (A / B) + (∑ j ∈ Hᶜ, p j) *
    Real.log ((∑ j ∈ Hᶜ, p j) / (∑ j ∈ Hᶜ, q j)) ≤ _ at hblock
  rw [hpc, hqc] at hblock
  have hHabs : (∑ j ∈ H, abs (p j - q j)) = A - B := by
    change _ = (∑ j ∈ H, p j) - ∑ j ∈ H, q j
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)
  have hcabs : (∑ j ∈ Hᶜ, abs (p j - q j)) =
      (∑ j ∈ Hᶜ, q j) - ∑ j ∈ Hᶜ, p j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hh : ¬ q j ≤ p j := by
      intro hh
      exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hh))]
    ring
  have habs : (∑ j, abs (p j - q j)) = 2 * (A - B) := by
    rw [← Finset.sum_add_sum_compl H (fun j => abs (p j - q j)), hHabs, hcabs, hpc, hqc]
    ring
  have hbinary := binaryPinsker A B ⟨hAp, hA1⟩ ⟨hBp, hB1⟩
  rw [habs]
  nlinarith

#print axioms finiteLogSumOn
#print axioms finitePinsker


end LemmaAccuracyPinsker



set_option maxHeartbeats 2000000
open scoped BigOperators Topology

namespace LemmaAccuracyRoot

-- Uniqueness part of the already approved accuracy target's Clause02.
-- No existence claim and no extra imported mathematical contract.
lemma zeroMomentUnique (N d : ℕ) (h : Fin N → Fin d → ℝ)
    (hzero : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range h)))
    (ell : Fin N → ℝ) (z₀ z₁ : Fin d → ℝ)
    (hz₀ : Conway.Shared.convexZeroMoment N d h ell z₀)
    (hz₁ : Conway.Shared.convexZeroMoment N d h ell z₁) : z₀ = z₁ := by
  classical
  let delta : Fin d → ℝ := z₁ - z₀
  let s₀ : Fin N → ℝ := fun i => ell i + ∑ k, h i k * z₀ k
  let s₁ : Fin N → ℝ := fun i => ell i + ∑ k, h i k * z₁ k
  have hd (i : Fin N) : s₁ i - s₀ i = ∑ k, h i k * delta k := by
    dsimp [s₀, s₁, delta]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hm₀ (k : Fin d) : (∑ i, h i k * Real.exp (s₀ i)) = 0 := hz₀ k
  have hm₁ (k : Fin d) : (∑ i, h i k * Real.exp (s₁ i)) = 0 := hz₁ k
  have hm (k : Fin d) : (∑ i, h i k * (Real.exp (s₁ i) - Real.exp (s₀ i))) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hm₁, hm₀]
    simp
  have hterm (i : Fin N) : 0 ≤
      (Real.exp (s₁ i) - Real.exp (s₀ i)) * (s₁ i - s₀ i) := by
    rcases le_total (s₀ i) (s₁ i) with hh | hh
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh)) (sub_nonneg.mpr hh)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hh)) (sub_nonpos.mpr hh)
  have hsum : (∑ i, (Real.exp (s₁ i) - Real.exp (s₀ i)) * (s₁ i - s₀ i)) = 0 := by
    calc
      _ = ∑ k, ∑ i, delta k * (h i k * (Real.exp (s₁ i) - Real.exp (s₀ i))) := by
        simp_rw [hd, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        simp_rw [← Finset.mul_sum, hm, mul_zero]
        simp
  have hscore (i : Fin N) : s₁ i = s₀ i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hsum i (Finset.mem_univ _)
    rcases mul_eq_zero.mp hi with hh | hh
    · exact Real.exp_injective (sub_eq_zero.mp hh)
    · exact sub_eq_zero.mp hh
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun y => ∑ k, y k * delta k
    map_add' := by
      intro y z
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      change (∑ k, (c * y k) * delta k) = c * ∑ k, y k * delta k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring }
  have himage : Set.range h ⊆ (LinearMap.ker L : Set (Fin d → ℝ)) := by
    rintro _ ⟨i, rfl⟩
    change (∑ k, h i k * delta k) = 0
    rw [← hd, hscore, sub_self]
  have hhull : convexHull ℝ (Set.range h) ⊆ (LinearMap.ker L : Set (Fin d → ℝ)) :=
    convexHull_min himage (LinearMap.ker L).convex
  haveI : Filter.NeBot (𝓝[{x : ℝ | IsUnit x}] (0 : ℝ)) := by
    have hset : {x : ℝ | IsUnit x} = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, isUnit_iff_ne_zero, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [hset]
    infer_instance
  have htop : LinearMap.ker L = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' (LinearMap.ker L) ⟨0, interior_mono hhull hzero⟩
  have hdelta : delta ∈ LinearMap.ker L := by rw [htop]; trivial
  have hsquare : (∑ k, (delta k) ^ 2) = 0 := by
    have hh : L delta = 0 := hdelta
    change (∑ k, delta k * delta k) = 0 at hh
    simpa only [pow_two] using hh
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (delta k))).mp
    hsquare k (Finset.mem_univ _)
  have hd0 : delta k = 0 := sq_eq_zero_iff.mp hk
  exact (sub_eq_zero.mp hd0).symm

#print axioms zeroMomentUnique

end LemmaAccuracyRoot


set_option maxHeartbeats 2000000

namespace LemmaAccuracyExistence

open scoped BigOperators Topology

lemma euclideanMomentExists (analytic : Conway.Targets.convexObjectiveAnalyticEncoding) (N d : ℕ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (ell : Fin N → ℝ)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range h))) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (∑ i, Real.exp (ell i + inner ℝ (h i) z) • h i) = 0 := by
  classical
  have hN : 0 < N := by
    by_contra hn
    have hN0 : N = 0 := by omega
    subst N
    have he : Set.range h = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, _⟩
      exact Fin.elim0 i
    have hh := interior_subset hzero
    rw [he, convexHull_empty] at hh
    exact hh
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => ∑ i, Real.exp (ell i + inner ℝ (h i) z)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z => Real.log (G z)
  have hGpos (z : EuclideanSpace ℝ (Fin d)) : 0 < G z :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hGcont : Continuous G := by dsimp [G]; fun_prop
  have hFcont : Continuous F := hGcont.log (fun z => (hGpos z).ne')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  let rho : ℝ := r / 2
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hclosed : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rho ⊆
      convexHull ℝ (Set.range h) := by
    intro y hy
    apply hball
    have hh : ‖y‖ ≤ rho := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    change dist y 0 < r
    rw [dist_zero_right]
    dsimp [rho] at hh
    linarith
  let L : ℝ := -(∑ i, abs (ell i))
  have hell (i : Fin N) : L ≤ ell i := by
    calc
      _ ≤ -abs (ell i) := neg_le_neg (Finset.single_le_sum (fun j _ => abs_nonneg (ell j)) (Finset.mem_univ i))
      _ ≤ ell i := neg_abs_le _
  have hcoercive (z : EuclideanSpace ℝ (Fin d)) : L + rho * ‖z‖ ≤ F z :=
    analytic.2.2.2.2.1 N d h ell L rho hN hrho hclosed hell z
  let R : ℝ := (abs (F 0) + abs L + 1) / rho
  have hR : 0 < R := by dsimp [R]; positivity
  have hrR : rho * R = abs (F 0) + abs L + 1 := by
    dsimp [R]
    field_simp [hrho.ne']
  have h0ball : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R := by
    simp only [Metric.mem_closedBall, dist_self]
    exact hR.le
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
    ⟨0, h0ball⟩ hFcont.continuousOn
  have hminF (y : EuclideanSpace ℝ (Fin d)) : F z ≤ F y := by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hmin hy
    · have hyR : R < ‖y‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy
      have hmul := mul_lt_mul_of_pos_left hyR hrho
      rw [hrR] at hmul
      have hz0 : F z ≤ F 0 := hmin h0ball
      have hc := hcoercive y
      linarith [le_abs_self (F 0), neg_abs_le L]
  have hminG (y : EuclideanSpace ℝ (Fin d)) : G z ≤ G y :=
    (Real.log_le_log_iff (hGpos z) (hGpos y)).mp (hminF y)
  have hdir (v : EuclideanSpace ℝ (Fin d)) :
      (∑ i, Real.exp (ell i + inner ℝ (h i) z) * inner ℝ (h i) v) = 0 := by
    have hdi (i : Fin N) :
        HasDerivAt (fun t : ℝ => Real.exp (ell i + inner ℝ (h i) (z + t • v)))
          (Real.exp (ell i + inner ℝ (h i) z) * inner ℝ (h i) v) 0 := by
      have hf : (fun t : ℝ => Real.exp (ell i + inner ℝ (h i) (z + t • v))) =
          (fun t : ℝ => Real.exp ((ell i + inner ℝ (h i) z) + t * inner ℝ (h i) v)) := by
        funext t
        simp only [inner_add_right, inner_smul_right]
        congr 1
        ring
      rw [hf]
      convert (((hasDerivAt_const (0 : ℝ) (ell i + inner ℝ (h i) z)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ (h i) v))).exp) using 1 <;> simp
    have hd : HasDerivAt (fun t : ℝ => G (z + t • v))
        (∑ i, Real.exp (ell i + inner ℝ (h i) z) * inner ℝ (h i) v) 0 := by
      simpa only [G] using (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hdi i))
    have hlocal : IsLocalMin (fun t : ℝ => G (z + t • v)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simpa only [zero_smul, add_zero] using hminG (z + t • v)
    exact hlocal.hasDerivAt_eq_zero hd
  let gradient : EuclideanSpace ℝ (Fin d) := ∑ i, Real.exp (ell i + inner ℝ (h i) z) • h i
  have hinner : inner ℝ gradient gradient = 0 := by
    change inner ℝ (∑ i, Real.exp (ell i + inner ℝ (h i) z) • h i) gradient = 0
    rw [sum_inner]
    simp only [inner_smul_left, conj_trivial]
    exact hdir gradient
  refine ⟨z, ?_⟩
  change gradient = 0
  exact inner_self_eq_zero.mp hinner

#print axioms euclideanMomentExists


lemma functionMomentExists (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d : ℕ) (h : Fin N → Fin d → ℝ)
    (hzero : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range h)))
    (ell : Fin N → ℝ) :
    ∃ z : Fin d → ℝ, Conway.Shared.convexZeroMoment N d h ell z := by
  classical
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let he : Fin N → EuclideanSpace ℝ (Fin d) := fun i => e.symm (h i)
  have hhull : e.symm '' convexHull ℝ (Set.range h) = convexHull ℝ (Set.range he) := by
    change e.symm.toLinearMap '' convexHull ℝ (Set.range h) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨h i, ⟨i, rfl⟩, rfl⟩
  have hzeroE : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range he)) := by
    have hm : e.symm.toHomeomorph (0 : Fin d → ℝ) ∈
        interior (e.symm.toHomeomorph '' convexHull ℝ (Set.range h)) := by
      rw [← e.symm.toHomeomorph.image_interior]
      exact ⟨0, hzero, rfl⟩
    change e.symm (0 : Fin d → ℝ) ∈ interior (e.symm '' convexHull ℝ (Set.range h)) at hm
    rw [map_zero, hhull] at hm
    exact hm
  obtain ⟨z, hz⟩ := euclideanMomentExists analytic N d he ell hzeroE
  have hscore (i : Fin N) : inner ℝ (he i) z = ∑ k, h i k * (e z) k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    change z k * h i k = h i k * z k
    ring
  have heh (i : Fin N) : e (he i) = h i := e.apply_symm_apply (h i)
  refine ⟨e z, ?_⟩
  intro k
  have hk := congrArg (fun y : EuclideanSpace ℝ (Fin d) => (e y) k) hz
  simp_rw [hscore] at hk
  simp only [map_sum, map_smul, map_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  simp_rw [heh] at hk
  simpa only [mul_comm] using hk

#print axioms functionMomentExists


end LemmaAccuracyExistence



theorem Conway.Proofs.convexRecursiveAccuracyEstimates :
    Conway.Targets.convexCoefficientSensitivity →
      Conway.Targets.convexObjectiveAnalyticEncoding →
        Conway.Targets.convexRecursiveAccuracyEstimates := by
  intro sensitivity analytic
  have birch : LemmaAccuracy.Clause02 := by
    intro N d h hzero ell
    obtain ⟨z, hz⟩ := LemmaAccuracyExistence.functionMomentExists analytic N d h hzero ell
    refine ⟨z, hz, ?_⟩
    intro z' hz'
    exact LemmaAccuracyRoot.zeroMomentUnique N d h hzero ell z' z hz' hz
  have pinsker : LemmaAccuracy.FinitePinskerContract := by
    intro N p q hpos hpsum hqsum
    exact LemmaAccuracyPinsker.finitePinsker N p q
      (fun i => (hpos i).1) (fun i => (hpos i).2) hpsum hqsum
  exact LemmaAccuracy.accuracyFromBirchPinsker birch pinsker sensitivity

#print axioms Conway.Proofs.convexRecursiveAccuracyEstimates

