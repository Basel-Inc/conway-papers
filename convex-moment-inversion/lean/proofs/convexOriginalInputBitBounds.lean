import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 500000
open scoped BigOperators
namespace LemmaBitBounds

def Clause01 : Prop :=
(∀ (S N d Q : ℕ) (a : Fin N → Fin d → ℤ) (b : Fin d → ℤ),
    1 ≤ S → 0 < Q → Q ≤ 2 ^ S →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (2 * S)) →
    (∀ k, (b k).natAbs ≤ 2 ^ (2 * S)) →
    ∃ v : Fin N → Fin d → ℤ,
      (∀ i k, (v i k).natAbs ≤ 2 ^ (3 * S)) ∧
      ∀ i k, ((a i k : ℚ) / (Q : ℚ)) - ((b k : ℚ) / (Q : ℚ)) =
        (v i k : ℚ) / (Q : ℚ))

def Clause02 : Prop :=
(∀ (t d S F B : ℕ) (E : Fin t → ℕ)
      (a : Fin t → Fin d → ℤ),
    (∀ i : Fin t, 0 < E i) →
    (∀ i : Fin t, E i ≤ 2 ^ (20 * S ^ 2)) →
    let x : Fin d → ℚ := fun j : Fin d =>
      Finset.sum Finset.univ (fun i : Fin t =>
        (a i j : ℚ) / ((2 ^ F * E i : ℕ) : ℚ))
    (∀ j : Fin d, abs (x j) ≤ (2 : ℚ) ^ (10 * t * B)) →
    ∃ (D : ℕ) (n : Fin d → ℤ),
      0 < D ∧ D ≤ 2 ^ (F + 20 * t * S ^ 2) ∧
      (∀ j : Fin d, x j = (n j : ℚ) / (D : ℚ)) ∧
      ∀ j : Fin d,
        Int.natAbs (n j) ≤ 2 ^ (F + 20 * t * S ^ 2 + 10 * t * B))

def Clause03 : Prop :=
(∀ (N d S L M Q D : ℕ) (v : Fin N → Fin d → ℤ)
      (n : Fin d → ℤ),
    0 < Q → 0 < D → Q ≤ 2 ^ S → D ≤ 2 ^ M →
    (∀ i : Fin N, ∀ j : Fin d, Int.natAbs (v i j) ≤ 2 ^ (3 * S)) →
    (∀ j : Fin d, Int.natAbs (n j) ≤ 2 ^ L) →
    ∃ a : Fin N → ℤ,
      (∀ i : Fin N,
        Finset.sum Finset.univ (fun j : Fin d =>
          ((v i j : ℚ) / (Q : ℚ)) * ((n j : ℚ) / (D : ℚ))) =
          (a i : ℚ) / ((Q * D : ℕ) : ℚ)) ∧
      (∀ i : Fin N, Int.natAbs (a i) ≤ d * 2 ^ (3 * S + L)) ∧
      Q * D ≤ 2 ^ (S + M))

def Clause04 : Prop :=
(∀ (d q : ℕ)
      (K : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (x s : EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin q)) (R G : ℝ),
    2 ≤ G →
    0 ≤ R →
    R ≤ 4 * G ^ 2 * (1 + ‖x‖) →
    ‖K‖ ≤ G →
    ‖z‖ ≤ 2 * G * R →
    ‖s‖ ≤ ‖K z‖ →
    1 + ‖x + s‖ ≤ G ^ 10 * (1 + ‖x‖))

def Clause05 : Prop :=
(∀ (S p B d N q : ℕ),
    2 ≤ S → S ≤ B → 0 < d → d ≤ S →
    0 < N → N ≤ S → 0 < q → q ≤ d →
    let F : ℕ := 2 * p + 16 * B + 16 * S + 64
    let gamma : ℚ := 1 /
      ((2 : ℚ) ^ (2 * p + 25 + 8 * B) * (d : ℚ) ^ 2 * (N : ℚ) ^ 2)
    1 / (2 : ℚ) ^ F ≤ gamma / (16 * (q : ℚ) * ((2 : ℚ) ^ B + 1)))

def Clause06 : Prop :=
(∀ (S p B d N : ℕ),
    2 ≤ S → S ≤ B → 0 < d → d ≤ S → 0 < N → N ≤ S →
    let gamma : ℚ := 1 /
      ((2 : ℚ) ^ (2 * p + 25 + 8 * B) * (d : ℚ) ^ 2 * (N : ℚ) ^ 2)
    let tau : ℚ := 1 / (64 * (N : ℚ) * ((2 : ℚ) ^ B) ^ 2)
    1 / (2 : ℚ) ^ (2 * p + 8 * B + 4 * S + 32) ≤ gamma / 2 ∧
      1 / (2 : ℚ) ^ (2 * B + S + 8) ≤ tau / 2)

def Clause07 : Prop :=
(∀ (q F : ℕ) (z : Fin q → ℚ),
    ∃ n : Fin q → ℤ, ∀ i : Fin q,
      abs ((n i : ℚ) / (2 : ℚ) ^ F - z i) ≤ 1 / (2 : ℚ) ^ F ∧
      abs (n i : ℚ) ≤ (2 : ℚ) ^ F * (abs (z i) + 1))

def Clause08 : Prop :=
(∀ (H D : ℕ) (n : ℤ) (r : ℚ),
    0 < D → D ≤ 2 ^ H → n.natAbs ≤ 2 ^ H →
    r = (n : ℚ) / (D : ℚ) →
    Nat.log2 r.num.natAbs + 1 + (Nat.log2 r.den + 1) ≤ 2 * H + 2)

def Clause09 : Prop :=
(∀ (S p : ℕ),
    2 ≤ S →
    let B : ℕ := 1000 * (S + 1) ^ 4
    let F : ℕ := 2 * p + 16 * B + 16 * S + 64
    let L : ℕ := 100 * (S + 1) ^ 4 *
      (F + (10 * S + 2) * B + 40 * (S + 1) ^ 3 + 10)
    L ≤ 10 ^ 9 * (S + p + 2) ^ 12)

def Clause10 : Prop :=
(∀ (S p d L C k : ℕ) (cost : Fin d → ℕ),
    d ≤ S → L ≤ 10 ^ 9 * (S + p + 2) ^ 12 →
    (∀ i : Fin d, cost i ≤ C * (L + 1) ^ k) →
    Finset.sum Finset.univ cost ≤
      C * (S + p + 2) * (10 ^ 9 * (S + p + 2) ^ 12 + 1) ^ k)

def Clause11 : Prop :=
(∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
      (r : Fin d → ℚ) (epsilon : ℝ),
    0 < d → 0 ≤ epsilon →
    (∀ i : Fin d, abs ((r i : ℝ) - x i) ≤ epsilon / (4 * (d : ℝ))) →
    ‖(WithLp.toLp 2 (fun i : Fin d => (r i : ℝ))) - x‖ ≤ epsilon / 4)

def GeometryClause01 : Prop :=
(∀ (r q S : ℕ)
      (P : Matrix (Fin r) (Fin r) ℤ)
      (F : Matrix (Fin r) (Fin q) ℤ),
    2 ≤ S → r + q ≤ S →
    (∀ i j : Fin r, Int.natAbs (P i j) ≤ 2 ^ (3 * S)) →
    (∀ (i : Fin r) (j : Fin q), Int.natAbs (F i j) ≤ 2 ^ (3 * S)) →
    P.det ≠ 0 →
    let Pq : Matrix (Fin r) (Fin r) ℚ :=
      fun i j => (P i j : ℚ)
    let Fq : Matrix (Fin r) (Fin q) ℚ :=
      fun i j => (F i j : ℚ)
    let K : Matrix (Fin r) (Fin q) ℚ := -(Pq⁻¹ * Fq)
    ∃ (D : ℕ) (A : Matrix (Fin r) (Fin q) ℤ),
      0 < D ∧ D ≤ 2 ^ (4 * S ^ 2) ∧
      (∀ (i : Fin r) (j : Fin q), K i j = (A i j : ℚ) / (D : ℚ)) ∧
      (∀ (i : Fin r) (j : Fin q), Int.natAbs (A i j) ≤ 2 ^ (4 * S ^ 2)) ∧
      Pq * K + Fq = 0)

def GeometryClause02 : Prop :=
(∀ (S N d q Q D : ℕ) (a : Fin N → Fin d → ℤ)
      (k : Fin d → Fin q → ℤ),
    2 ≤ S → d ≤ S → 0 < Q → 0 < D →
    Q ≤ 2 ^ S → D ≤ 2 ^ (4 * S ^ 2) →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ j l, (k j l).natAbs ≤ 2 ^ (4 * S ^ 2)) →
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (6 * S ^ 2) ∧
      ∀ i l, ∃ n : ℤ, n.natAbs ≤ 2 ^ (6 * S ^ 2) ∧
        Finset.sum Finset.univ (fun j : Fin d =>
          ((a i j : ℚ) / (Q : ℚ)) * ((k j l : ℚ) / (D : ℚ))) =
          (n : ℚ) / (E : ℚ))

def GeometryClause03 : Prop :=
(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ),
    2 ≤ S → d ≤ S → 0 < D → D ≤ 2 ^ (6 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2)) →
    let h : Fin N → Fin d → ℝ := fun i k => (a i k : ℝ) / (D : ℝ)
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun ι i k => Fin.cases (1 : ℝ) (fun r : Fin d => h (ι i) r) k
    ∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤
          (2 : ℝ) ^ (25 * S ^ 3))

def GeometryClause04 : Prop :=
(∀ (S r d : ℕ) (A : Matrix (Fin r) (Fin d) ℤ),
    2 ≤ S → r ≤ S → d ≤ S →
    (∀ i j, (A i j).natAbs ≤ 2 ^ (3 * S)) →
    let A' : Matrix (Fin r) (Fin d) ℚ := fun i j => (A i j : ℚ)
    (A' * A'.transpose).det ≠ 0 →
    let P : Matrix (Fin d) (Fin d) ℚ :=
      1 - A'.transpose * (A' * A'.transpose)⁻¹ * A'
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (8 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, P i j = (n : ℚ) / (D : ℚ) ∧
        abs (P i j) ≤ 1)

def GeometryClause05 : Prop :=
(∀ (S N d Q D : ℕ) (a : Fin N → Fin d → ℤ)
      (P : Matrix (Fin d) (Fin d) ℚ) (i₀ : Fin N),
    2 ≤ S → d ≤ S → 0 < Q → 0 < D →
    Q ≤ 2 ^ S → D ≤ 2 ^ (8 * S ^ 2) →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ j k, ∃ n : ℤ, P j k = (n : ℚ) / (D : ℚ) ∧ abs (P j k) ≤ 1) →
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (9 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, n.natAbs ≤ 2 ^ (11 * S ^ 2) ∧
        Finset.sum Finset.univ (fun k : Fin d => P j k *
          (((a i k : ℚ) - (a i₀ k : ℚ)) / (Q : ℚ))) =
          (n : ℚ) / (E : ℚ))

def GeometryClause06 : Prop :=
(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ)
      (v : Fin N → EuclideanSpace ℝ (Fin d))
      (y : EuclideanSpace ℝ (Fin d)) (epsilon : ℝ),
    2 ≤ S → N ≤ S → d ≤ S →
    0 < D → D ≤ 2 ^ (9 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (11 * S ^ 2)) →
    (∀ i k, v i k = (a i k : ℝ) / (D : ℝ)) →
    y ∈ Submodule.span ℝ (Set.range v) →
    0 ≤ epsilon →
    (∀ i, abs (inner ℝ (v i) y) ≤ epsilon) →
    ‖y‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon)

def GeometryClause07 : Prop :=
(∀ (N d S D : ℕ) (a : Fin N → Fin d → ℤ)
      (h : Fin N → EuclideanSpace ℝ (Fin d))
      (H : Finset (Fin N)),
    2 ≤ S → N ≤ S → d ≤ S → 0 < D →
    D ≤ 2 ^ (6 * S ^ 2) →
    (∀ (i : Fin N) (k : Fin d), Int.natAbs (a i k) ≤ 2 ^ (6 * S ^ 2)) →
    (∀ (i : Fin N) (k : Fin d), h i k = (a i k : ℝ) / (D : ℝ)) →
    (0 : EuclideanSpace ℝ (Fin d)) ∉
      convexHull ℝ (h '' (H : Set (Fin N))) →
    ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ convexHull ℝ (h '' (H : Set (Fin N))) →
      (1 : ℝ) / (2 : ℝ) ^ (18 * S ^ 3) ≤ ‖y‖)

def GeometryClause08 : Prop :=
(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ)
      (h : Fin N → EuclideanSpace ℝ (Fin d)),
    2 ≤ S → N ≤ S → d ≤ S →
    0 < D → D ≤ 2 ^ (6 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2)) →
    (∀ i k, h i k = (a i k : ℝ) / (D : ℝ)) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Set.range h)) →
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (1 / (2 : ℝ) ^ (20 * S ^ 3)) ⊆ convexHull ℝ (Set.range h))

lemma natAbsBoundToRat {n : ℤ} {m : ℕ} (h : n.natAbs ≤ m) :
    abs (n : ℚ) ≤ (m : ℚ) := by
  have h' : (n.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h'
  exact_mod_cast h'

lemma ratAbsBoundToNatAbs {n : ℤ} {m : ℕ} (h : abs (n : ℚ) ≤ (m : ℚ)) :
    n.natAbs ≤ m := by
  have h' : abs n ≤ (m : ℤ) := by exact_mod_cast h
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact h'

lemma originalTargetShift : Clause01 := by
  intro S N d Q a b hS hQ hQbound ha hb
  have hpow : 2 ^ (2 * S) + 2 ^ (2 * S) ≤ 2 ^ (3 * S) := by
    calc
      _ = 2 ^ (2 * S + 1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ (3 * S) := by gcongr; omega
  refine ⟨fun i k => a i k - b k, ?_, ?_⟩
  · intro i k
    exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (ha i k) (hb k)).trans hpow)
  · intro i k
    push_cast
    exact (sub_div _ _ _).symm

lemma cumulativeNumerator
    (denominator : Conway.Targets.convexCumulativeDenominator) : Clause02 := by
  classical
  intro t d S F B E a hE hbound
  dsimp only
  intro hx
  rcases denominator t d S F E a hE hbound with ⟨D, hD, hDb, hn⟩
  choose n hn using hn
  refine ⟨D, n, hD, hDb, hn, ?_⟩
  intro j
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hab : abs ((n j : ℤ) : ℚ) ≤
      (2 : ℚ) ^ (10 * t * B) * (D : ℚ) := by
    have h := hx j
    rw [hn j, abs_div, abs_of_pos hDq] at h
    exact (div_le_iff₀ hDq).mp h
  have hDqb : (D : ℚ) ≤ (2 : ℚ) ^ (F + 20 * t * S ^ 2) := by exact_mod_cast hDb
  have hb : abs ((n j : ℤ) : ℚ) ≤
      (2 : ℚ) ^ (F + 20 * t * S ^ 2 + 10 * t * B) := by
    calc
      _ ≤ (2 : ℚ) ^ (10 * t * B) * (2 : ℚ) ^ (F + 20 * t * S ^ 2) :=
        hab.trans (mul_le_mul_of_nonneg_left hDqb (by positivity))
      _ = _ := by rw [← pow_add]; congr 1; omega
  apply ratAbsBoundToNatAbs
  exact_mod_cast hb

lemma stateNormGrowth : Clause04 := by
  intro d q K x s z R G hG hR hRb hK hz hs
  have hG0 : 0 ≤ G := by linarith
  have h1x : 0 ≤ 1 + ‖x‖ := by positivity
  have hsz : ‖s‖ ≤ 8 * G ^ 4 * (1 + ‖x‖) := by
    calc
      _ ≤ ‖K z‖ := hs
      _ ≤ ‖K‖ * ‖z‖ := K.le_opNorm z
      _ ≤ G * (2 * G * R) := mul_le_mul hK hz (norm_nonneg _) hG0
      _ ≤ G * (2 * G * (4 * G ^ 2 * (1 + ‖x‖))) := by gcongr
      _ = _ := by ring
  have h4 : (1 : ℝ) ≤ G ^ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ G ^ 4 := by gcongr
  have h6 : (64 : ℝ) ≤ G ^ 6 := by
    calc
      _ = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ G ^ 6 := by gcongr
  have hpoly : 1 + 8 * G ^ 4 ≤ G ^ 10 := by
    have hid : G ^ 10 = G ^ 4 * G ^ 6 := by ring
    rw [hid]
    nlinarith [mul_nonneg (sub_nonneg.mpr h6) (by positivity : 0 ≤ G ^ 4)]
  calc
    1 + ‖x + s‖ ≤ 1 + (‖x‖ + ‖s‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ (1 + 8 * G ^ 4) * (1 + ‖x‖) := by nlinarith
    _ ≤ G ^ 10 * (1 + ‖x‖) := mul_le_mul_of_nonneg_right hpoly h1x

lemma costAggregation : Clause10 := by
  intro S p d L C k cost hd hL hcost
  calc
    (∑ i : Fin d, cost i) ≤ ∑ _i : Fin d, C * (L + 1) ^ k :=
      Finset.sum_le_sum fun i _ => hcost i
    _ = d * (C * (L + 1) ^ k) := by simp
    _ ≤ (S + p + 2) * (C * (10 ^ 9 * (S + p + 2) ^ 12 + 1) ^ k) := by
      gcongr
      omega
    _ = _ := by ring

#print axioms originalTargetShift
#print axioms cumulativeNumerator
#print axioms stateNormGrowth
#print axioms costAggregation

lemma rationalShiftHeight : Clause03 := by
  intro N d S L M Q D v n hQ hD hQb hDb hv hn
  refine ⟨fun i => ∑ j : Fin d, v i j * n j, ?_, ?_, ?_⟩
  · intro i
    simp only [Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    exact div_mul_div_comm _ _ _ _
  · intro i
    have hab : abs (((∑ j : Fin d, v i j * n j : ℤ) : ℚ)) ≤
        (d : ℚ) * (2 : ℚ) ^ (3 * S + L) := by
      push_cast
      calc
        _ ≤ ∑ j : Fin d, abs ((v i j : ℚ) * (n j : ℚ)) := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (2 : ℚ) ^ (3 * S) * (2 : ℚ) ^ L := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          apply mul_le_mul
          · exact_mod_cast natAbsBoundToRat (hv i j)
          · exact_mod_cast natAbsBoundToRat (hn j)
          · exact abs_nonneg _
          · positivity
        _ = _ := by rw [pow_add]; simp
    apply ratAbsBoundToNatAbs
    exact_mod_cast hab
  · exact (Nat.mul_le_mul hQb hDb).trans_eq (pow_add _ _ _).symm

lemma dyadicRounding : Clause07 := by
  intro q F z
  let scale : ℚ := 2 ^ F
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hone : (1 : ℚ) ≤ scale := by dsimp [scale]; exact one_le_pow₀ (by norm_num)
  refine ⟨fun i => ⌊scale * z i⌋, ?_⟩
  intro i
  have hlo := Int.floor_le (scale * z i)
  have hhi := Int.lt_floor_add_one (scale * z i)
  have herr : abs ((⌊scale * z i⌋ : ℤ) - scale * z i) ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  constructor
  · change abs (((⌊scale * z i⌋ : ℤ) : ℚ) / scale - z i) ≤ 1 / scale
    have hid : ((⌊scale * z i⌋ : ℤ) : ℚ) / scale - z i =
        (((⌊scale * z i⌋ : ℤ) : ℚ) - scale * z i) / scale := by field_simp
    rw [hid, abs_div, abs_of_pos hscale]
    exact div_le_div_of_nonneg_right herr hscale.le
  · change abs (((⌊scale * z i⌋ : ℤ) : ℚ)) ≤ scale * (abs (z i) + 1)
    calc
      _ = abs ((((⌊scale * z i⌋ : ℤ) : ℚ) - scale * z i) + scale * z i) := by congr 1; ring
      _ ≤ abs (((⌊scale * z i⌋ : ℤ) : ℚ) - scale * z i) + abs (scale * z i) := abs_add_le _ _
      _ ≤ 1 + scale * abs (z i) := by rw [abs_mul, abs_of_pos hscale]; gcongr
      _ ≤ scale * (abs (z i) + 1) := by nlinarith

#print axioms rationalShiftHeight
#print axioms dyadicRounding

lemma finalEuclideanRounding : Clause11 := by
  intro d x r epsilon hd he hr
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (r i : ℝ)) - x
  let delta : ℝ := epsilon / (4 * (d : ℝ))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdelta : 0 ≤ delta := by dsimp [delta]; positivity
  have hcoord (i : Fin d) : abs (y i) ≤ delta := hr i
  have hsquare : ‖y‖ ^ 2 ≤ (d : ℝ) * delta ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, delta ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hdelta).2 (hcoord i)
      _ = _ := by simp
  have hid : (d : ℝ) * delta = epsilon / 4 := by dsimp [delta]; field_simp
  have hs : ((d : ℝ) * delta) ^ 2 = (epsilon / 4) ^ 2 := congrArg (fun a : ℝ => a ^ 2) hid
  have hp : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) * delta ^ 2 := by positivity
  change ‖y‖ ≤ epsilon / 4
  nlinarith [norm_nonneg y]

lemma uniformCallLength : Clause09 := by
  intro S p hS
  dsimp only
  let M : ℕ := S + p + 2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hS' : S ≤ M := by dsimp [M]; omega
  have hS1 : S + 1 ≤ M := by dsimp [M]; omega
  have hp : p ≤ M := by dsimp [M]; omega
  calc
    _ ≤ 100 * M ^ 4 * (2 * M + 16 * (1000 * M ^ 4) + 16 * M + 64 +
        (10 * M + 2) * (1000 * M ^ 4) + 40 * M ^ 3 + 10) := by gcongr
    _ = 1000000 * M ^ 9 + 1800000 * M ^ 8 + 4000 * M ^ 7 +
        1800 * M ^ 5 + 7400 * M ^ 4 := by ring
    _ ≤ 1000000 * M ^ 12 + 1800000 * M ^ 12 + 4000 * M ^ 12 +
        1800 * M ^ 12 + 7400 * M ^ 12 := by gcongr <;> norm_num
    _ ≤ 10 ^ 9 * M ^ 12 := by omega

lemma log2Bound {n H : ℕ} (h : n ≤ 2 ^ H) : n.log2 ≤ H := by
  by_cases hz : n = 0
  · simp [hz]
  by_contra hh
  have hp : 2 ^ (H + 1) ≤ n := (Nat.le_log2 hz).mp (by omega)
  have hpow : 2 ^ H < 2 ^ (H + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ H := by positivity
    omega
  omega

lemma canonicalRationalEncoding : Clause08 := by
  intro H D n r hD hDb hnb hr
  have hrepr : r = Rat.divInt n (D : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hr
  rcases Rat.num_den_mk (q := r) (n := n) (d := (D : ℤ))
      (by exact_mod_cast (ne_of_gt hD)) hrepr with ⟨c, hn, hcD⟩
  have hrd : (0 : ℤ) < r.den := by exact_mod_cast Nat.pos_of_ne_zero (Rat.den_nz r)
  have hcprod : (0 : ℤ) < c * (r.den : ℤ) := by rw [← hcD]; exact_mod_cast hD
  have hc : 0 < c := (mul_pos_iff_of_pos_right hrd).mp hcprod
  have hc1 : (1 : ℤ) ≤ c := by omega
  have hnum : r.num.natAbs ≤ n.natAbs := by
    rw [hn, Int.natAbs_mul]
    have hcabs : 1 ≤ c.natAbs := by omega
    calc
      _ = 1 * r.num.natAbs := by simp
      _ ≤ c.natAbs * r.num.natAbs := Nat.mul_le_mul_right _ hcabs
  have hden : r.den ≤ D := by
    have h : (r.den : ℤ) ≤ (D : ℤ) := by
      calc
        _ = 1 * (r.den : ℤ) := by ring
        _ ≤ c * (r.den : ℤ) := mul_le_mul_of_nonneg_right hc1 hrd.le
        _ = D := hcD.symm
    exact_mod_cast h
  have hnlog := log2Bound (hnum.trans hnb)
  have hdlog := log2Bound (hden.trans hDb)
  omega

#print axioms finalEuclideanRounding
#print axioms uniformCallLength
#print axioms canonicalRationalEncoding

lemma natSizeBound (n S : ℕ) (hn : n ≤ S) : n ≤ 2 ^ S := by
  have hs : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega
  exact hn.trans (hs S)

lemma squareProductSize (d N S : ℕ) (hd : d ≤ S) (hN : N ≤ S) :
    d ^ 2 * N ^ 2 ≤ 2 ^ (4 * S) := by
  calc
    _ ≤ (2 ^ S) ^ 2 * (2 ^ S) ^ 2 := by
      gcongr <;> exact natSizeBound _ _ (by assumption)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

lemma reciprocalNatBound (m n : ℕ) (hm : 0 < m) (h : m ≤ n) :
    (1 : ℚ) / (n : ℚ) ≤ 1 / (m : ℚ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h)

lemma oraclePrecisionSchedule : Clause06 := by
  intro S p B d N hS hSB hd hdS hN hNS
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hprod := squareProductSize d N S hdS hNS
  have hobj : 2 * (2 ^ (2 * p + 25 + 8 * B) * d ^ 2 * N ^ 2) ≤
      2 ^ (2 * p + 8 * B + 4 * S + 32) := by
    calc
      _ ≤ 2 * (2 ^ (2 * p + 25 + 8 * B) * 2 ^ (4 * S)) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_left
          (2 * 2 ^ (2 * p + 25 + 8 * B)) hprod
      _ = 2 ^ (2 * p + 25 + 8 * B + 4 * S + 1) := by
        rw [← pow_add, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hprob : 2 * (64 * N * (2 ^ B) ^ 2) ≤ 2 ^ (2 * B + S + 8) := by
    calc
      _ ≤ 2 * (64 * 2 ^ S * (2 ^ B) ^ 2) := by gcongr; exact natSizeBound N S hNS
      _ = 2 ^ (1 + 6 + S + B * 2) := by
        simp only [pow_add, pow_mul]
        norm_num
        ring
      _ = 2 ^ (2 * B + S + 7) := by congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ho := reciprocalNatBound _ _ (by positivity) hobj
  have hp := reciprocalNatBound _ _ (by positivity) hprob
  dsimp only
  constructor
  · convert ho using 1 <;> push_cast <;> field_simp <;> ring
  · convert hp using 1 <;> push_cast <;> field_simp <;> ring

lemma objectiveRoundingGrid : Clause05 := by
  intro S p B d N q hS hSB hd hdS hN hNS hq hqd
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hprod := squareProductSize d N S hdS hNS
  have hqS : q ≤ 2 ^ S := natSizeBound q S (hqd.trans hdS)
  have hplus : 2 ^ B + 1 ≤ 2 ^ (B + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ B := by positivity
    omega
  have hb : (2 ^ (2 * p + 25 + 8 * B) * d ^ 2 * N ^ 2) *
      (16 * q * (2 ^ B + 1)) ≤ 2 ^ (2 * p + 16 * B + 16 * S + 64) := by
    calc
      _ ≤ (2 ^ (2 * p + 25 + 8 * B) * 2 ^ (4 * S)) *
          (16 * 2 ^ S * 2 ^ (B + 1)) := by
        apply Nat.mul_le_mul
        · simpa only [mul_assoc] using Nat.mul_le_mul_left _ hprod
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hqS) hplus
      _ = 2 ^ ((2 * p + 25 + 8 * B) + 4 * S + 4 + S + (B + 1)) := by
        simp only [pow_add]
        norm_num
        ring
      _ = 2 ^ (2 * p + 30 + 9 * B + 5 * S) := by congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := reciprocalNatBound _ _ (by positivity) hb
  dsimp only
  convert hb' using 1 <;> push_cast <;> field_simp <;> ring

#print axioms oraclePrecisionSchedule
#print axioms objectiveRoundingGrid

lemma projectedSupportHeight : GeometryClause02 := by
  classical
  intro S N d q Q D a k hS hd hQ hD hQb hDb ha hk
  have H (l : Fin q) := rationalShiftHeight N d S (4 * S ^ 2) (4 * S ^ 2)
    Q D a (fun j => k j l) hQ hD hQb hDb ha (fun j => hk j l)
  choose n heq hnum hden using H
  refine ⟨Q * D, Nat.mul_pos hQ hD, ?_, ?_⟩
  · calc
      Q * D ≤ 2 ^ S * 2 ^ (4 * S ^ 2) := Nat.mul_le_mul hQb hDb
      _ = 2 ^ (S + 4 * S ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (6 * S ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · intro i l
    refine ⟨n l i, ?_, heq l i⟩
    calc
      _ ≤ d * 2 ^ (3 * S + 4 * S ^ 2) := hnum l i
      _ ≤ 2 ^ S * 2 ^ (3 * S + 4 * S ^ 2) :=
        Nat.mul_le_mul_right _ (natSizeBound d S hd)
      _ = 2 ^ (4 * S + 4 * S ^ 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (6 * S ^ 2) := Nat.pow_le_pow_right (by decide)
        (by nlinarith [Nat.mul_le_mul_left S hS])

lemma projectedDifferenceHeight : GeometryClause05 := by
  classical
  intro S N d Q D a P i₀ hS hd hQ hD hQb hDb ha hP
  choose m hm hab using hP
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hmBound (j k : Fin d) : (m j k).natAbs ≤ 2 ^ (8 * S ^ 2) := by
    apply ratAbsBoundToNatAbs
    have h := hab j k
    rw [hm j k, abs_div, abs_of_pos hDq] at h
    have hh : abs (m j k : ℚ) ≤ (D : ℚ) := by
      have := (div_le_iff₀ hDq).mp h
      simpa using this
    have hDqb : (D : ℚ) ≤ (2 : ℚ) ^ (8 * S ^ 2) := by exact_mod_cast hDb
    exact_mod_cast hh.trans hDqb
  let v : Fin N → Fin d → ℤ := fun i k => a i k - a i₀ k
  have hv (i : Fin N) (k : Fin d) : (v i k).natAbs ≤ 2 ^ (3 * (S + 1)) := by
    calc
      _ ≤ (a i k).natAbs + (a i₀ k).natAbs := Int.natAbs_sub_le _ _
      _ ≤ 2 ^ (3 * S) + 2 ^ (3 * S) := Nat.add_le_add (ha i k) (ha i₀ k)
      _ = 2 ^ (3 * S + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have HQ : Q ≤ 2 ^ (S + 1) := hQb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have H (j : Fin d) := rationalShiftHeight N d (S + 1) (8 * S ^ 2)
    (8 * S ^ 2) Q D v (m j) hQ hD HQ hDb hv (hmBound j)
  choose n heq hnum hden using H
  refine ⟨Q * D, Nat.mul_pos hQ hD, ?_, ?_⟩
  · calc
      Q * D ≤ 2 ^ S * 2 ^ (8 * S ^ 2) := Nat.mul_le_mul hQb hDb
      _ = 2 ^ (S + 8 * S ^ 2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · intro i j
    refine ⟨n j i, ?_, ?_⟩
    · calc
        _ ≤ d * 2 ^ (3 * (S + 1) + 8 * S ^ 2) := hnum j i
        _ ≤ 2 ^ S * 2 ^ (3 * (S + 1) + 8 * S ^ 2) :=
          Nat.mul_le_mul_right _ (natSizeBound d S hd)
        _ = 2 ^ (8 * S ^ 2 + 4 * S + 3) := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := Nat.pow_le_pow_right (by decide)
          (by nlinarith [Nat.mul_le_mul_left S hS])
    · simp_rw [hm]
      simpa only [v, Int.cast_sub, mul_comm] using heq j i

#print axioms projectedSupportHeight
#print axioms projectedDifferenceHeight

lemma rationalDeterminantBound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (M : ℚ) (hM : 0 ≤ M) (hA : ∀ i j, abs (A i j) ≤ M) :
    abs A.det ≤ (n.factorial : ℚ) * M ^ n := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ sigma : Equiv.Perm (Fin n),
        abs (((Equiv.Perm.sign sigma : ℤ) : ℚ) * ∏ i, A (sigma i) i) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _sigma : Equiv.Perm (Fin n), M ^ n := by
      apply Finset.sum_le_sum
      intro sigma _
      have hs : abs (((Equiv.Perm.sign sigma : ℤ) : ℚ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h <;> simp [h]
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, M := by
          gcongr with i
          exact hA (sigma i) i
        _ = M ^ n := by simp
    _ = _ := by simp [Fintype.card_perm]

#print axioms rationalDeterminantBound


lemma castIntegerDet (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.det : ℚ) = Matrix.det (fun i j => (A i j : ℚ)) := by
  exact (Int.castRingHom ℚ).map_det A

lemma integerDeterminantBound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (M : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ n.factorial * M ^ n := by
  apply ratAbsBoundToNatAbs
  rw [castIntegerDet]
  have hb := rationalDeterminantBound n (fun i j => (A i j : ℚ)) (M : ℚ)
    (by positivity) (fun i j => natAbsBoundToRat (hA i j))
  exact_mod_cast hb

lemma originalDeterminantHeight (n S : ℕ) (hn : n ≤ S)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ (3 * S)) :
    A.det.natAbs ≤ 2 ^ (4 * S ^ 2) := by
  have hn2 : n ≤ 2 ^ S := natSizeBound n S hn
  have hf : n.factorial ≤ 2 ^ (S * n) := by
    calc
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ S) ^ n := Nat.pow_le_pow_left hn2 n
      _ = _ := (pow_mul _ _ _).symm
  calc
    _ ≤ n.factorial * (2 ^ (3 * S)) ^ n := integerDeterminantBound n A _ hA
    _ ≤ 2 ^ (S * n) * (2 ^ (3 * S)) ^ n := Nat.mul_le_mul_right _ hf
    _ = 2 ^ (4 * S * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma canonicalKernelHeight : GeometryClause01 := by
  classical
  intro r q S P F hS hrq hP hF hdet
  dsimp only
  let Pq : Matrix (Fin r) (Fin r) ℚ := fun i j => (P i j : ℚ)
  let Fq : Matrix (Fin r) (Fin q) ℚ := fun i j => (F i j : ℚ)
  let C : Matrix (Fin r) (Fin q) ℤ :=
    fun i j => (P.updateCol i (fun k => F k j)).det
  let sign : ℤ := if 0 ≤ P.det then 1 else -1
  have hsign : sign.natAbs = 1 := by dsimp [sign]; split <;> norm_num
  have hD : (P.det.natAbs : ℤ) = sign * P.det := by
    rw [Int.natCast_natAbs]
    dsimp [sign]
    split_ifs with hs
    · rw [abs_of_nonneg hs]; ring
    · rw [abs_of_neg (lt_of_not_ge hs)]; ring
  have hDpos : 0 < P.det.natAbs := Int.natAbs_pos.mpr hdet
  have hDq : (P.det.natAbs : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  have hPd : Pq.det = (P.det : ℚ) := (castIntegerDet r P).symm
  have hPdet : Pq.det ≠ 0 := by rw [hPd]; exact_mod_cast hdet
  have hDqeq : (P.det.natAbs : ℚ) = (sign : ℚ) * Pq.det := by
    rw [hPd]
    have hc := congrArg (fun z : ℤ => (z : ℚ)) hD
    simpa only [Int.cast_natCast, Int.cast_mul] using hc
  have hC (i : Fin r) (j : Fin q) :
      (Pq.updateCol i (fun k => Fq k j)).det = (C i j : ℚ) := by
    dsimp only [C]
    rw [castIntegerDet]
    apply congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M.det)
    ext k l
    by_cases hl : l = i
    · subst l; simp [Pq, Fq, Matrix.updateCol]
    · simp [Pq, Fq, Matrix.updateCol, hl]
  have hcramer (i : Fin r) (j : Fin q) :
      Pq.det * ((Pq⁻¹ * Fq) i j) = (C i j : ℚ) := by
    have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer Pq
      (fun k => Fq k j) (isUnit_iff_ne_zero.mpr hPdet)) i
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hC,
      Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  refine ⟨P.det.natAbs, fun i j => -sign * C i j, hDpos,
    originalDeterminantHeight r S (by omega) P hP, ?_, ?_, ?_⟩
  · intro i j
    apply (eq_div_iff hDq).mpr
    change -((Pq⁻¹ * Fq) i j) * (P.det.natAbs : ℚ) = ((-sign * C i j : ℤ) : ℚ)
    push_cast
    rw [hDqeq]
    calc
      _ = -(sign : ℚ) * (Pq.det * ((Pq⁻¹ * Fq) i j)) := by ring
      _ = _ := by rw [hcramer]
  · intro i j
    simp only [Int.natAbs_mul, Int.natAbs_neg, hsign, one_mul]
    apply originalDeterminantHeight r S (by omega)
    intro k l
    by_cases hl : l = i
    · subst l; simpa [Matrix.updateCol] using hF k j
    · simpa [Matrix.updateCol, hl] using hP k l
  · change Pq * -(Pq⁻¹ * Fq) + Fq = 0
    rw [Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPdet),
      Matrix.one_mul, neg_add_cancel]

#print axioms canonicalKernelHeight


lemma realDeterminantBound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, abs (A i j) ≤ M) :
    abs A.det ≤ (n.factorial : ℝ) * M ^ n := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ sigma : Equiv.Perm (Fin n),
        abs (((Equiv.Perm.sign sigma : ℤ) : ℝ) * ∏ i, A (sigma i) i) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _sigma : Equiv.Perm (Fin n), M ^ n := by
      apply Finset.sum_le_sum
      intro sigma _
      have hs : abs (((Equiv.Perm.sign sigma : ℤ) : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h <;> simp [h]
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, M := by
          gcongr with i
          exact hA (sigma i) i
        _ = M ^ n := by simp
    _ = _ := by simp [Fintype.card_perm]

lemma integerDenominatorInverseBound (n D : ℕ)
    (A : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hD : 0 < D) (hB : 1 ≤ B)
    (hscaled : (fun i j => (A i j : ℝ) : Matrix (Fin n) (Fin n) ℝ) = (D : ℝ) • T)
    (hT : ∀ i j, abs (T i j) ≤ B) (hdet : T.det ≠ 0) :
    ∀ i j, abs (T⁻¹ i j) ≤ (D : ℝ) ^ n * (n.factorial : ℝ) * B ^ n := by
  classical
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hdcast : (A.det : ℝ) = (D : ℝ) ^ n * T.det := by
    have hcast : (A.det : ℝ) = Matrix.det (fun i j => (A i j : ℝ)) :=
      (Int.castRingHom ℝ).map_det A
    rw [hcast, hscaled, Matrix.det_smul]
    simp [Fintype.card_fin, smul_eq_mul]
  have hAne : A.det ≠ 0 := by
    intro hz
    have hh := mul_ne_zero (pow_ne_zero n hDreal.ne') hdet
    rw [← hdcast, hz, Int.cast_zero] at hh
    exact hh rfl
  have hone : (1 : ℝ) ≤ abs (A.det : ℝ) := by
    have hh : 1 ≤ A.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hAne)
    have hhZ : (1 : ℤ) ≤ (A.det.natAbs : ℤ) := by exact_mod_cast hh
    rw [Int.natCast_natAbs] at hhZ
    exact_mod_cast hhZ
  have hlow : (1 : ℝ) ≤ (D : ℝ) ^ n * abs T.det := by
    rw [hdcast, abs_mul, abs_of_pos (pow_pos hDreal n)] at hone
    exact hone
  intro i j
  let e : Fin n → ℝ := Pi.single j 1
  have he (k : Fin n) : abs (e k) ≤ B := by
    by_cases hk : k = j
    · subst k; simpa [e] using hB
    · simp [e, Pi.single_apply, hk, Ne.symm hk, le_trans (by norm_num : (0 : ℝ) ≤ 1) hB]
  have hreplacement : ∀ k l, abs ((T.updateCol i e) k l) ≤ B := by
    intro k l
    by_cases hl : l = i
    · subst l; simpa [Matrix.updateCol] using he k
    · simpa [Matrix.updateCol, hl] using hT k l
  have hnum := realDeterminantBound n (T.updateCol i e) B (by linarith) hreplacement
  have hc : T.det * (T⁻¹ i j) = (T.updateCol i e).det := by
    have hh := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer T e
      (isUnit_iff_ne_zero.mpr hdet)) i
    simpa only [e, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
      Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using hh
  have hca : abs T.det * abs (T⁻¹ i j) = abs (T.updateCol i e).det := by
    rw [← abs_mul, hc]
  calc
    _ = 1 * abs (T⁻¹ i j) := (one_mul _).symm
    _ ≤ ((D : ℝ) ^ n * abs T.det) * abs (T⁻¹ i j) :=
      mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
    _ = (D : ℝ) ^ n * abs (T.updateCol i e).det := by rw [mul_assoc, hca]
    _ ≤ (D : ℝ) ^ n * ((n.factorial : ℝ) * B ^ n) := by gcongr
    _ = _ := by ring

lemma affineBasisInverseHeight : GeometryClause03 := by
  classical
  intro S N d D a hS hd hD hDb ha
  dsimp only
  intro iota hdet k
  let T : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun i l => Fin.cases (1 : ℝ) (fun r : Fin d => (a (iota i) r : ℝ) / (D : ℝ)) l
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    fun i l => Fin.cases (D : ℤ) (fun r : Fin d => a (iota i) r) l
  let B : ℝ := (2 : ℝ) ^ (6 * S ^ 2)
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hB : (1 : ℝ) ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  have hscaled : (fun i j => (A i j : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = (D : ℝ) • T := by
    ext i l
    refine Fin.cases ?_ (fun r => ?_) l
    · change (D : ℝ) = (D : ℝ) * 1
      ring
    · change (a (iota i) r : ℝ) = (D : ℝ) * ((a (iota i) r : ℝ) / (D : ℝ))
      field_simp
  have hT (i l : Fin (d + 1)) : abs (T i l) ≤ B := by
    refine Fin.cases ?_ (fun r => ?_) l
    · simpa [T] using hB
    · have hab : abs (a (iota i) r : ℝ) ≤ B := by
        dsimp [B]
        have hh : (|(a (iota i) r)| : ℤ) ≤ (2 ^ (6 * S ^ 2) : ℕ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast ha (iota i) r
        exact_mod_cast hh
      simp only [T, Fin.cases_succ, abs_div, abs_of_pos hDreal]
      exact (div_le_iff₀ hDreal).mpr (hab.trans (by nlinarith))
  have hb := integerDenominatorInverseBound (d + 1) D A T B hD hB hscaled hT hdet
  have hn : d + 1 ≤ 2 ^ S := by
    have hh : S < 2 ^ S := Nat.lt_two_pow_self
    omega
  have hnreal : (d + 1 : ℕ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hn
  have hfact : ((d + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (S * (d + 1)) := by
    have hh : (d + 1).factorial ≤ (2 ^ S) ^ (d + 1) :=
      (Nat.factorial_le_pow (d + 1)).trans (Nat.pow_le_pow_left hn (d + 1))
    rw [← pow_mul] at hh
    exact_mod_cast hh
  have hDupper : (D : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (6 * S ^ 2 * (d + 1)) := by
    have hh : (D : ℝ) ≤ (2 : ℝ) ^ (6 * S ^ 2) := by exact_mod_cast hDb
    calc
      _ ≤ ((2 : ℝ) ^ (6 * S ^ 2)) ^ (d + 1) := by gcongr
      _ = _ := (pow_mul _ _ _).symm
  have hsum : ∑ j : Fin (d + 1), abs (T⁻¹ k j) ≤
      (d + 1 : ℕ) * ((D : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) * B ^ (d + 1)) := by
    calc
      _ ≤ ∑ _j : Fin (d + 1), (D : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) * B ^ (d + 1) :=
        Finset.sum_le_sum (fun j _ => hb k j)
      _ = _ := by simp
  change ∑ j : Fin (d + 1), abs (T⁻¹ k j) ≤ _
  calc
    _ ≤ (d + 1 : ℕ) * ((D : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) * B ^ (d + 1)) := hsum
    _ ≤ (2 : ℝ) ^ S * ((2 : ℝ) ^ (6 * S ^ 2 * (d + 1)) *
        (2 : ℝ) ^ (S * (d + 1)) * B ^ (d + 1)) := by gcongr
    _ = (2 : ℝ) ^ (S + (12 * S ^ 2 + S) * (d + 1)) := by
      dsimp [B]
      rw [← pow_mul]
      repeat rw [← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.mul_le_mul_left (12 * S ^ 2 + S) hd,
        Nat.mul_le_mul_left S hS]

#print axioms affineBasisInverseHeight


lemma symmetricIdempotentEntryBound (n : ℕ) (P : Matrix (Fin n) (Fin n) ℚ)
    (hsym : P.transpose = P) (hidem : P * P = P) : ∀ i j, abs (P i j) ≤ 1 := by
  classical
  have diagNonneg (T : Matrix (Fin n) (Fin n) ℚ)
      (htsym : T.transpose = T) (htidem : T * T = T) (i : Fin n) : 0 ≤ T i i := by
    have he := congrFun (congrFun htidem i) i
    rw [Matrix.mul_apply] at he
    rw [← he]
    apply Finset.sum_nonneg
    intro j _
    have hs : T j i = T i j := congrFun (congrFun htsym i) j
    rw [hs]
    exact mul_self_nonneg _
  have hcsym : (1 - P).transpose = 1 - P := by simp [Matrix.transpose_sub, hsym]
  have hcidem : (1 - P) * (1 - P) = 1 - P := by
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hidem]; abel
  intro i j
  have hdiag : P i i ≤ 1 := by
    have hh := diagNonneg (1 - P) hcsym hcidem i
    simpa using hh
  have hsq : P i j * P i j ≤ P i i := by
    have hs : ∀ k, P k i = P i k := fun k => congrFun (congrFun hsym i) k
    have he := congrFun (congrFun hidem i) i
    rw [Matrix.mul_apply] at he
    simp_rw [hs] at he
    rw [← he]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (P i k)) (Finset.mem_univ j)
  have habsq : abs (P i j) * abs (P i j) ≤ 1 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    exact hsq.trans hdiag
  nlinarith [abs_nonneg (P i j)]

lemma rationalNormalProjectorEntryBound (r d : ℕ)
    (A : Matrix (Fin r) (Fin d) ℚ) (hdet : (A * A.transpose).det ≠ 0) :
    ∀ i j, abs ((1 - A.transpose * (A * A.transpose)⁻¹ * A :
      Matrix (Fin d) (Fin d) ℚ) i j) ≤ 1 := by
  let G := A * A.transpose
  let B := A.transpose * G⁻¹ * A
  have hGsym : G.transpose = G := by simp [G, Matrix.transpose_mul]
  have hGinv : G⁻¹.transpose = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGsym]
  have hBsym : B.transpose = B := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv]
    exact (Matrix.mul_assoc _ _ _).symm
  have hBidem : B * B = B := by
    dsimp [B]
    calc
      _ = A.transpose * G⁻¹ * G * G⁻¹ * A := by dsimp [G]; simp only [Matrix.mul_assoc]
      _ = A.transpose * (G⁻¹ * G) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have hPsym : (1 - B).transpose = 1 - B := by simp [Matrix.transpose_sub, hBsym]
  have hPidem : (1 - B) * (1 - B) = 1 - B := by
    calc
      _ = 1 - B - B + B * B := by noncomm_ring
      _ = _ := by rw [hBidem]; abel
  exact symmetricIdempotentEntryBound d (1 - B) hPsym hPidem

#print axioms rationalNormalProjectorEntryBound

lemma integerGramDeterminantHeight (r d S : ℕ) (A : Matrix (Fin r) (Fin d) ℤ)
    (hr : r ≤ S) (hd : d ≤ S)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ (3 * S)) :
    (A * A.transpose).det.natAbs ≤ 2 ^ (8 * S ^ 2) := by
  have hg (i j : Fin r) : ((A * A.transpose) i j).natAbs ≤ 2 ^ (7 * S) := by
    apply ratAbsBoundToNatAbs
    have ha (i : Fin r) (k : Fin d) : abs (A i k : ℚ) ≤ (2 : ℚ) ^ (3 * S) := by
      exact_mod_cast natAbsBoundToRat (hA i k)
    have hh : abs (((A * A.transpose) i j : ℤ) : ℚ) ≤ (2 : ℚ) ^ (7 * S) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
      calc
        _ ≤ ∑ k : Fin d, abs ((A i k : ℚ) * (A j k : ℚ)) := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (2 : ℚ) ^ (3 * S) * (2 : ℚ) ^ (3 * S) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul (ha i k) (ha j k) (abs_nonneg _) (by positivity)
        _ = (d : ℚ) * (2 : ℚ) ^ (6 * S) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← pow_add]
          congr 1
          ring
        _ ≤ (2 : ℚ) ^ S * (2 : ℚ) ^ (6 * S) := by
          gcongr
          exact_mod_cast natSizeBound d S hd
        _ = _ := by rw [← pow_add]; congr 1; ring
    exact_mod_cast hh
  have hfact : r.factorial ≤ 2 ^ (S * r) := by
    calc
      _ ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ S) ^ r := Nat.pow_le_pow_left (natSizeBound r S hr) r
      _ = _ := (pow_mul _ _ _).symm
  calc
    _ ≤ r.factorial * (2 ^ (7 * S)) ^ r := integerDeterminantBound r _ _ hg
    _ ≤ 2 ^ (S * r) * (2 ^ (7 * S)) ^ r := Nat.mul_le_mul_right _ hfact
    _ = 2 ^ (8 * S * r) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma rationalNormalProjectorDenominator (r d : ℕ)
    (A : Matrix (Fin r) (Fin d) ℤ)
    (hdet : Matrix.det (fun i j => ((A * A.transpose) i j : ℚ)) ≠ 0) :
    let Aq : Matrix (Fin r) (Fin d) ℚ := fun i j => (A i j : ℚ)
    let P : Matrix (Fin d) (Fin d) ℚ := 1 - Aq.transpose * (Aq * Aq.transpose)⁻¹ * Aq
    ∃ D : ℕ, D = (A * A.transpose).det.natAbs ∧ 0 < D ∧
      ∀ i j, ∃ n : ℤ, P i j = (n : ℚ) / (D : ℚ) := by
  classical
  dsimp only
  let Aq : Matrix (Fin r) (Fin d) ℚ := fun i j => (A i j : ℚ)
  let G : Matrix (Fin r) (Fin r) ℤ := A * A.transpose
  let Gq : Matrix (Fin r) (Fin r) ℚ := fun i j => (G i j : ℚ)
  let C : Matrix (Fin d) (Fin d) ℤ := A.transpose * G.adjugate * A
  let J : Matrix (Fin r) (Fin r) ℚ := fun i j => (G.adjugate i j : ℚ)
  let Cq : Matrix (Fin d) (Fin d) ℚ := fun i j => (C i j : ℚ)
  have hG : Gq = Aq * Aq.transpose := by
    ext i j
    change ((∑ k : Fin d, A i k * A j k : ℤ) : ℚ) =
      ∑ k : Fin d, (A i k : ℚ) * (A j k : ℚ)
    push_cast
    rfl
  have hdetq : Gq.det = (G.det : ℚ) := (castIntegerDet r G).symm
  have hgunit : (G.det : ℚ) ≠ 0 := by rw [← hdetq]; exact hdet
  have hGne : G.det ≠ 0 := by exact_mod_cast hgunit
  have hAdj : Gq.adjugate = J := by
    exact ((Int.castRingHom ℚ).map_adjugate G).symm
  have hinv : Gq⁻¹ = (G.det : ℚ)⁻¹ • J := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hdetq, hAdj]
  have hCcast : Cq = Aq.transpose * J * Aq := by
    ext i j
    change ((∑ k : Fin r, (∑ l : Fin r, A l i * G.adjugate l k) * A k j : ℤ) : ℚ) =
      ∑ k : Fin r, (∑ l : Fin r, (A l i : ℚ) * (G.adjugate l k : ℚ)) * (A k j : ℚ)
    push_cast
    rfl
  have hformula : Aq.transpose * Gq⁻¹ * Aq =
      (G.det : ℚ)⁻¹ • Cq := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, ← hCcast]
  let sign : ℤ := if 0 ≤ G.det then 1 else -1
  have hD : (G.det.natAbs : ℤ) = sign * G.det := by
    rw [Int.natCast_natAbs]
    dsimp [sign]
    split_ifs with hs
    · rw [abs_of_nonneg hs]; ring
    · rw [abs_of_neg (lt_of_not_ge hs)]; ring
  have hDpos : 0 < G.det.natAbs := Int.natAbs_pos.mpr hGne
  have hDq : (G.det.natAbs : ℚ) = (sign : ℚ) * (G.det : ℚ) := by
    have hc := congrArg (fun z : ℤ => (z : ℚ)) hD
    simpa only [Int.cast_natCast, Int.cast_mul] using hc
  have hDne : (G.det.natAbs : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  refine ⟨G.det.natAbs, rfl, hDpos, ?_⟩
  intro i j
  refine ⟨sign * (G.det * (if i = j then 1 else 0) - C i j), ?_⟩
  change (1 - Aq.transpose * (Aq * Aq.transpose)⁻¹ * Aq : Matrix (Fin d) (Fin d) ℚ) i j = _
  rw [← hG, hformula]
  apply (eq_div_iff hDne).mpr
  change ((if i = j then 1 else 0) - (G.det : ℚ)⁻¹ * (C i j : ℚ)) *
    (G.det.natAbs : ℚ) = _
  rw [hDq]
  split_ifs
  all_goals simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_zero]
  all_goals field_simp [hgunit]
  all_goals ring

lemma originalNormalProjectorHeight : GeometryClause04 := by
  classical
  intro S r d A hS hr hd hA
  dsimp only
  intro hdet
  let Aq : Matrix (Fin r) (Fin d) ℚ := fun i j => (A i j : ℚ)
  have hG : ((fun i j => ((A * A.transpose) i j : ℚ)) : Matrix (Fin r) (Fin r) ℚ) =
      Aq * Aq.transpose := by
    ext i j
    change ((∑ k : Fin d, A i k * A j k : ℤ) : ℚ) =
      ∑ k : Fin d, (A i k : ℚ) * (A j k : ℚ)
    push_cast
    rfl
  have hdet' : Matrix.det (fun i j => ((A * A.transpose) i j : ℚ)) ≠ 0 := by
    rw [hG]; exact hdet
  rcases rationalNormalProjectorDenominator r d A hdet' with ⟨D, hDeq, hDpos, hrepr⟩
  refine ⟨D, hDpos, ?_, ?_⟩
  · rw [hDeq]
    exact integerGramDeterminantHeight r d S A hr hd hA
  · intro i j
    rcases hrepr i j with ⟨n, hn⟩
    exact ⟨n, hn, rationalNormalProjectorEntryBound r d Aq hdet i j⟩

#print axioms originalNormalProjectorHeight

def GeometryContracts : Prop :=
(∀ (r q S : ℕ)
      (P : Matrix (Fin r) (Fin r) ℤ)
      (F : Matrix (Fin r) (Fin q) ℤ),
    2 ≤ S → r + q ≤ S →
    (∀ i j : Fin r, Int.natAbs (P i j) ≤ 2 ^ (3 * S)) →
    (∀ (i : Fin r) (j : Fin q), Int.natAbs (F i j) ≤ 2 ^ (3 * S)) →
    P.det ≠ 0 →
    let Pq : Matrix (Fin r) (Fin r) ℚ :=
      fun i j => (P i j : ℚ)
    let Fq : Matrix (Fin r) (Fin q) ℚ :=
      fun i j => (F i j : ℚ)
    let K : Matrix (Fin r) (Fin q) ℚ := -(Pq⁻¹ * Fq)
    ∃ (D : ℕ) (A : Matrix (Fin r) (Fin q) ℤ),
      0 < D ∧ D ≤ 2 ^ (4 * S ^ 2) ∧
      (∀ (i : Fin r) (j : Fin q), K i j = (A i j : ℚ) / (D : ℚ)) ∧
      (∀ (i : Fin r) (j : Fin q), Int.natAbs (A i j) ≤ 2 ^ (4 * S ^ 2)) ∧
      Pq * K + Fq = 0) ∧

(∀ (S N d q Q D : ℕ) (a : Fin N → Fin d → ℤ)
      (k : Fin d → Fin q → ℤ),
    2 ≤ S → d ≤ S → 0 < Q → 0 < D →
    Q ≤ 2 ^ S → D ≤ 2 ^ (4 * S ^ 2) →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ j l, (k j l).natAbs ≤ 2 ^ (4 * S ^ 2)) →
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (6 * S ^ 2) ∧
      ∀ i l, ∃ n : ℤ, n.natAbs ≤ 2 ^ (6 * S ^ 2) ∧
        Finset.sum Finset.univ (fun j : Fin d =>
          ((a i j : ℚ) / (Q : ℚ)) * ((k j l : ℚ) / (D : ℚ))) =
          (n : ℚ) / (E : ℚ)) ∧

(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ),
    2 ≤ S → d ≤ S → 0 < D → D ≤ 2 ^ (6 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2)) →
    let h : Fin N → Fin d → ℝ := fun i k => (a i k : ℝ) / (D : ℝ)
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun ι i k => Fin.cases (1 : ℝ) (fun r : Fin d => h (ι i) r) k
    ∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤
          (2 : ℝ) ^ (25 * S ^ 3)) ∧

(∀ (S r d : ℕ) (A : Matrix (Fin r) (Fin d) ℤ),
    2 ≤ S → r ≤ S → d ≤ S →
    (∀ i j, (A i j).natAbs ≤ 2 ^ (3 * S)) →
    let A' : Matrix (Fin r) (Fin d) ℚ := fun i j => (A i j : ℚ)
    (A' * A'.transpose).det ≠ 0 →
    let P : Matrix (Fin d) (Fin d) ℚ :=
      1 - A'.transpose * (A' * A'.transpose)⁻¹ * A'
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (8 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, P i j = (n : ℚ) / (D : ℚ) ∧
        abs (P i j) ≤ 1) ∧

(∀ (S N d Q D : ℕ) (a : Fin N → Fin d → ℤ)
      (P : Matrix (Fin d) (Fin d) ℚ) (i₀ : Fin N),
    2 ≤ S → d ≤ S → 0 < Q → 0 < D →
    Q ≤ 2 ^ S → D ≤ 2 ^ (8 * S ^ 2) →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ j k, ∃ n : ℤ, P j k = (n : ℚ) / (D : ℚ) ∧ abs (P j k) ≤ 1) →
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (9 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, n.natAbs ≤ 2 ^ (11 * S ^ 2) ∧
        Finset.sum Finset.univ (fun k : Fin d => P j k *
          (((a i k : ℚ) - (a i₀ k : ℚ)) / (Q : ℚ))) =
          (n : ℚ) / (E : ℚ)) ∧

(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ)
      (v : Fin N → EuclideanSpace ℝ (Fin d))
      (y : EuclideanSpace ℝ (Fin d)) (epsilon : ℝ),
    2 ≤ S → N ≤ S → d ≤ S →
    0 < D → D ≤ 2 ^ (9 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (11 * S ^ 2)) →
    (∀ i k, v i k = (a i k : ℝ) / (D : ℝ)) →
    y ∈ Submodule.span ℝ (Set.range v) →
    0 ≤ epsilon →
    (∀ i, abs (inner ℝ (v i) y) ≤ epsilon) →
    ‖y‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon) ∧

(∀ (N d S D : ℕ) (a : Fin N → Fin d → ℤ)
      (h : Fin N → EuclideanSpace ℝ (Fin d))
      (H : Finset (Fin N)),
    2 ≤ S → N ≤ S → d ≤ S → 0 < D →
    D ≤ 2 ^ (6 * S ^ 2) →
    (∀ (i : Fin N) (k : Fin d), Int.natAbs (a i k) ≤ 2 ^ (6 * S ^ 2)) →
    (∀ (i : Fin N) (k : Fin d), h i k = (a i k : ℝ) / (D : ℝ)) →
    (0 : EuclideanSpace ℝ (Fin d)) ∉
      convexHull ℝ (h '' (H : Set (Fin N))) →
    ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ convexHull ℝ (h '' (H : Set (Fin N))) →
      (1 : ℝ) / (2 : ℝ) ^ (18 * S ^ 3) ≤ ‖y‖) ∧

(∀ (S N d D : ℕ) (a : Fin N → Fin d → ℤ)
      (h : Fin N → EuclideanSpace ℝ (Fin d)),
    2 ≤ S → N ≤ S → d ≤ S →
    0 < D → D ≤ 2 ^ (6 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2)) →
    (∀ i k, h i k = (a i k : ℝ) / (D : ℝ)) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Set.range h)) →
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (1 / (2 : ℝ) ^ (20 * S ^ 3)) ⊆ convexHull ℝ (Set.range h))

lemma originalInputBoundsFromGeometry
    (geometry : GeometryContracts)
    (denominator : Conway.Targets.convexCumulativeDenominator) :
    Conway.Targets.convexOriginalInputBitBounds := by
  change GeometryContracts ∧ (Clause01 ∧ Clause02 ∧ Clause03 ∧ Clause04 ∧
    Clause05 ∧ Clause06 ∧ Clause07 ∧ Clause08 ∧ Clause09 ∧ Clause10 ∧ Clause11)
  exact ⟨geometry, originalTargetShift, cumulativeNumerator denominator,
    rationalShiftHeight, stateNormGrowth, objectiveRoundingGrid,
    oraclePrecisionSchedule, dyadicRounding, canonicalRationalEncoding,
    uniformCallLength, costAggregation, finalEuclideanRounding⟩

#print axioms originalInputBoundsFromGeometry

def RemainingGeometryContracts : Prop :=
  GeometryClause06 ∧ GeometryClause07 ∧ GeometryClause08

lemma geometryFromRemaining (remaining : RemainingGeometryContracts) :
    GeometryContracts := by
  rcases remaining with ⟨g6, g7, g8⟩
  change GeometryClause01 ∧ GeometryClause02 ∧ GeometryClause03 ∧ GeometryClause04 ∧
    GeometryClause05 ∧ GeometryClause06 ∧ GeometryClause07 ∧ GeometryClause08
  exact ⟨canonicalKernelHeight, projectedSupportHeight, affineBasisInverseHeight,
    originalNormalProjectorHeight, projectedDifferenceHeight, g6, g7, g8⟩

lemma originalInputBoundsFromRemainingGeometry
    (remaining : RemainingGeometryContracts)
    (denominator : Conway.Targets.convexCumulativeDenominator) :
    Conway.Targets.convexOriginalInputBitBounds :=
  originalInputBoundsFromGeometry (geometryFromRemaining remaining) denominator

#print axioms originalInputBoundsFromRemainingGeometry

end LemmaBitBounds



set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaGeometryRecovery

-- Algebraic helper for approved original-input geometry Clause06.
-- Explicit inverse/norm premises are to be proved from integer heights later.
lemma recoveryFromGramInverse (r d : ℕ)
    (v : Fin r → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    (M H epsilon : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) (he : 0 ≤ epsilon)
    (hy : y ∈ Submodule.span ℝ (Set.range v))
    (hdet : (Matrix.gram ℝ v).det ≠ 0)
    (hinv : ∀ i j, abs ((Matrix.gram ℝ v)⁻¹ i j) ≤ H)
    (hv : ∀ i, ‖v i‖ ≤ M)
    (hmeasure : ∀ i, abs (inner ℝ (v i) y) ≤ epsilon) :
    ‖y‖ ≤ (r : ℝ) ^ 2 * H * M * epsilon := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.gram ℝ v
  let b : Fin r → ℝ := fun i => inner ℝ (v i) y
  have hGc : G.mulVec c = b := by
    funext i
    change (∑ j, inner ℝ (v i) (v j) * c j) = inner ℝ (v i) y
    rw [← hc, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right]
    ring
  have hceq : c = G⁻¹.mulVec b := by
    rw [← hGc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hcbound (i : Fin r) : abs (c i) ≤ (r : ℝ) * H * epsilon := by
    calc
      _ = abs (∑ j, (G⁻¹ i j) * b j) := by rw [hceq]; rfl
      _ ≤ ∑ j, abs ((G⁻¹ i j) * b j) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, H * epsilon := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hinv i j) (hmeasure j) (abs_nonneg _) hH
      _ = _ := by simp; ring
  calc
    ‖y‖ = ‖∑ i, c i • v i‖ := congrArg norm hc.symm
    _ ≤ ∑ i, ‖c i • v i‖ := norm_sum_le _ _
    _ = ∑ i, abs (c i) * ‖v i‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin r, ((r : ℝ) * H * epsilon) * M := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (hcbound i) (hv i) (norm_nonneg _) (by positivity)
    _ = _ := by simp; ring

#print axioms recoveryFromGramInverse

end LemmaGeometryRecovery


namespace LemmaBitBounds

lemma tangentRecoveryHeight : GeometryClause06 := by
  classical
  intro S N d D a v y epsilon hS hN hd hD hDb ha hv hy he hmeasure
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hDupper : (D : ℝ) ≤ (2 : ℝ) ^ (9 * S ^ 2) := by exact_mod_cast hDb
  have hSsq : 2 * S ^ 2 ≤ S ^ 3 := by nlinarith [Nat.mul_le_mul_right (S ^ 2) hS]
  let w : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (a i k : ℝ))
  have hw (i : Fin N) : w i = (D : ℝ) • v i := by
    ext k
    change (a i k : ℝ) = (D : ℝ) * v i k
    rw [hv]
    field_simp [hDreal.ne']
  have hspan : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hh := (Submodule.span ℝ (Set.range w)).smul_mem ((D : ℝ)⁻¹)
        (Submodule.subset_span (Set.mem_range_self i))
      rw [hw i, smul_smul, inv_mul_cancel₀ hDreal.ne', one_smul] at hh
      exact hh
  let r : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range w))
  obtain ⟨u, hu, huspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range w)
  have hindex : ∀ i : Fin r, ∃ j : Fin N, w j = u i := hu
  choose iota hiota using hindex
  have hrD : r ≤ d := by simpa [r] using hlin.fintype_card_le_finrank
  have hrS : r ≤ S := hrD.trans hd
  have hrpow : r ≤ 2 ^ S := natSizeBound r S hrS
  have hrreal : (r : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hrpow
  have hucoord (i : Fin r) (k : Fin d) : u i k = (a (iota i) k : ℝ) := by
    rw [← hiota i]
  have hcoord (i : Fin r) (k : Fin d) : abs (u i k) ≤ (2 : ℝ) ^ (11 * S ^ 2) := by
    rw [hucoord]
    have hh : (|(a (iota i) k)| : ℤ) ≤ (2 ^ (11 * S ^ 2) : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha (iota i) k
    have hhR : ((|(a (iota i) k)| : ℤ) : ℝ) ≤ (2 : ℝ) ^ (11 * S ^ 2) := by
      exact_mod_cast hh
    simpa only [Int.cast_abs] using hhR
  have hdPow : (d : ℝ) ≤ (2 : ℝ) ^ (S ^ 2) := by
    exact_mod_cast natSizeBound d (S ^ 2) (hd.trans (by nlinarith))
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.gram ℝ u
  let A : Matrix (Fin r) (Fin r) ℤ := fun i j => ∑ k, a (iota i) k * a (iota j) k
  have hcast : (fun i j => (A i j : ℝ) : Matrix (Fin r) (Fin r) ℝ) = G := by
    ext i j
    change ((∑ k, a (iota i) k * a (iota j) k : ℤ) : ℝ) = inner ℝ (u i) (u j)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [hucoord, hucoord]
    ring
  have hG (i j : Fin r) : abs (G i j) ≤ (2 : ℝ) ^ (23 * S ^ 2) := by
    change abs (inner ℝ (u i) (u j)) ≤ _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    calc
      _ ≤ ∑ k, abs (u j k * u i k) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (2 : ℝ) ^ (11 * S ^ 2) * (2 : ℝ) ^ (11 * S ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hcoord j k) (hcoord i k) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * ((2 : ℝ) ^ (11 * S ^ 2) * (2 : ℝ) ^ (11 * S ^ 2)) := by simp
      _ ≤ (2 : ℝ) ^ (S ^ 2) * ((2 : ℝ) ^ (11 * S ^ 2) * (2 : ℝ) ^ (11 * S ^ 2)) := by gcongr
      _ = _ := by repeat rw [← pow_add]; congr 1; ring
  have hdet : G.det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hlin
  have hinv0 := integerDenominatorInverseBound r 1 A G ((2 : ℝ) ^ (23 * S ^ 2))
    (by decide) (one_le_pow₀ (by norm_num)) (by simpa only [Nat.cast_one, one_smul] using hcast) hG hdet
  have hfact : (r.factorial : ℝ) ≤ (2 : ℝ) ^ (S * r) := by
    have hh : r.factorial ≤ (2 ^ S) ^ r :=
      (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrpow r)
    rw [← pow_mul] at hh
    exact_mod_cast hh
  have hinv (i j : Fin r) : abs (G⁻¹ i j) ≤ (2 : ℝ) ^ (24 * S ^ 3) := by
    calc
      _ ≤ (r.factorial : ℝ) * ((2 : ℝ) ^ (23 * S ^ 2)) ^ r := by simpa using hinv0 i j
      _ ≤ (2 : ℝ) ^ (S * r) * ((2 : ℝ) ^ (23 * S ^ 2)) ^ r := by gcongr
      _ = (2 : ℝ) ^ (S * r + 23 * S ^ 2 * r) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith [Nat.mul_le_mul_left S hrS, Nat.mul_le_mul_left (23 * S ^ 2) hrS]
  have hunorm (i : Fin r) : ‖u i‖ ≤ (2 : ℝ) ^ (12 * S ^ 2) := by
    let B : ℝ := (2 : ℝ) ^ (11 * S ^ 2)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsquare : ‖u i‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _k : Fin d, B ^ 2 := Finset.sum_le_sum fun k _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 (hcoord i k)
        _ = _ := by simp
    have hdS : (d : ℝ) ≤ S := by exact_mod_cast hd
    have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    have hbound : ‖u i‖ ≤ (S : ℝ) * B := by
      have hp : 0 ≤ (S : ℝ) * ((S : ℝ) - 1) * B ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg S) (by linarith)) (sq_nonneg B)
      have hdsquare := mul_le_mul_of_nonneg_right hdS (sq_nonneg B)
      have hSM : 0 ≤ (S : ℝ) * B := by positivity
      apply (sq_le_sq₀ (norm_nonneg (u i)) hSM).mp
      nlinarith
    calc
      _ ≤ (S : ℝ) * B := hbound
      _ ≤ (2 : ℝ) ^ (S ^ 2) * B := mul_le_mul_of_nonneg_right
        (by exact_mod_cast natSizeBound S (S ^ 2) (by nlinarith)) hB
      _ = _ := by dsimp [B]; rw [← pow_add]; congr 1; ring
  have humeasure (i : Fin r) : abs (inner ℝ (u i) y) ≤ (D : ℝ) * epsilon := by
    rw [← hiota i, hw, inner_smul_left, conj_trivial, abs_mul, abs_of_pos hDreal]
    exact mul_le_mul_of_nonneg_left (hmeasure (iota i)) hDreal.le
  have hyu : y ∈ Submodule.span ℝ (Set.range u) := by
    rw [huspan, hspan]
    exact hy
  have hrecover := LemmaGeometryRecovery.recoveryFromGramInverse r d u y
    ((2 : ℝ) ^ (12 * S ^ 2)) ((2 : ℝ) ^ (24 * S ^ 3)) ((D : ℝ) * epsilon)
    (by positivity) (by positivity) (by positivity) hyu hdet hinv hunorm humeasure
  calc
    ‖y‖ ≤ (r : ℝ) ^ 2 * (2 : ℝ) ^ (24 * S ^ 3) * (2 : ℝ) ^ (12 * S ^ 2) * ((D : ℝ) * epsilon) := hrecover
    _ ≤ ((2 : ℝ) ^ S) ^ 2 * (2 : ℝ) ^ (24 * S ^ 3) * (2 : ℝ) ^ (12 * S ^ 2) *
        ((2 : ℝ) ^ (9 * S ^ 2) * epsilon) := by gcongr
    _ = ((((2 : ℝ) ^ S) ^ 2 * (2 : ℝ) ^ (24 * S ^ 3) *
        (2 : ℝ) ^ (12 * S ^ 2) * (2 : ℝ) ^ (9 * S ^ 2)) * epsilon) := by ring
    _ = (2 : ℝ) ^ (2 * S + 24 * S ^ 3 + 21 * S ^ 2) * epsilon := by
      rw [← pow_mul]
      repeat rw [← pow_add]
      congr 2
      ring
    _ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon := by
      apply mul_le_mul_of_nonneg_right _ he
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.mul_le_mul_left S hS]

#print axioms tangentRecoveryHeight

-- Gap and radius are still UNPROVED and are not approved gate imports.
-- This local assembly records the remaining leaves; it is not submitted as
-- a completed original-input target.
lemma originalInputBoundsFromGapRadius
    (gap : GeometryClause07) (radius : GeometryClause08)
    (denominator : Conway.Targets.convexCumulativeDenominator) :
    Conway.Targets.convexOriginalInputBitBounds :=
  originalInputBoundsFromRemainingGeometry ⟨tangentRecoveryHeight, gap, radius⟩ denominator

#print axioms originalInputBoundsFromGapRadius

end LemmaBitBounds


set_option maxHeartbeats 2000000
open scoped BigOperators Topology

namespace LemmaHullGeometry

lemma supportingFaceHull (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
    (x normal : EuclideanSpace ℝ (Fin d)) (beta : ℝ)
    (hx : x ∈ convexHull ℝ (Set.range h))
    (hbound : ∀ i, inner ℝ normal (h i) ≤ beta)
    (heq : inner ℝ normal x = beta) :
    x ∈ convexHull ℝ (h '' ((Finset.univ.filter
      (fun i : Fin N => inner ℝ normal (h i) = beta) : Finset (Fin N)) : Set (Fin N))) := by
  classical
  obtain ⟨ι, fin, z, w, hz, _hind, hw, hws, hcombo⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := fin
  have hboundz (i : ι) : inner ℝ normal (z i) ≤ beta := by
    obtain ⟨j, hj⟩ := hz (Set.mem_range_self i)
    simpa only [hj] using hbound j
  have hinner : (∑ i, w i * inner ℝ normal (z i)) = beta := by
    have hh := congrArg (fun y => inner ℝ normal y) hcombo
    simpa only [inner_sum, inner_smul_right, heq] using hh
  have hsum : (∑ i, w i * (beta - inner ℝ normal (z i))) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul, hinner, sub_self]
  have hzEq (i : ι) : inner ℝ normal (z i) = beta := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (hboundz i)))).mp hsum i (Finset.mem_univ _)
    have hh := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i))
    exact (sub_eq_zero.mp hh).symm
  apply mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hws _ hcombo
  intro i
  obtain ⟨j, hj⟩ := hz (Set.mem_range_self i)
  refine ⟨j, ?_, hj⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hj] using hzEq i⟩

lemma projectedExposedFace (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range h)))
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∉ convexHull ℝ (Set.range h)) :
    ∃ (x : EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N)),
      x ∈ convexHull ℝ (h '' (H : Set (Fin N))) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (h '' (H : Set (Fin N))) ∧
      ‖x‖ ≤ ‖y‖ := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range h)
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := interior_subset hzero
  have hcompact : IsCompact C := (Set.finite_range h).isCompact_convexHull ℝ
  have hconvex : Convex ℝ C := convex_convexHull ℝ (Set.range h)
  obtain ⟨x, hx, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩
    hcompact.isClosed.isComplete hconvex y
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconvex hx).mp hmin
  let normal : EuclideanSpace ℝ (Fin d) := y - x
  let beta : ℝ := inner ℝ normal x
  have hnormal : normal ≠ 0 := by
    intro hh
    have he : y = x := sub_eq_zero.mp hh
    exact hy (he ▸ hx)
  have hn : 0 < ‖normal‖ := norm_pos_iff.mpr hnormal
  have hbound (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ C) : inner ℝ normal z ≤ beta := by
    have hh := hvar z hz
    change inner ℝ normal (z - x) ≤ 0 at hh
    rw [inner_sub_right] at hh
    exact sub_nonpos.mp hh
  have hbeta : 0 < beta := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
    let z : EuclideanSpace ℝ (Fin d) := (r / (2 * ‖normal‖)) • normal
    have hzNorm : ‖z‖ = r / 2 := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / (2 * ‖normal‖))]
      field_simp [hn.ne']
    have hzC : z ∈ C := by
      apply hball
      change dist z 0 < r
      rw [dist_zero_right, hzNorm]
      linarith
    have hzInner : inner ℝ normal z = r * ‖normal‖ / 2 := by
      dsimp [z]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hn.ne']
      <;> ring
    have hh := hbound z hzC
    rw [hzInner] at hh
    exact lt_of_lt_of_le (by positivity) hh
  have hxnorm : ‖x‖ ≤ ‖y‖ := by
    have hh := hvar 0 h0
    simp only [zero_sub, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hh
    have hc : inner ℝ y x ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    by_contra hnxy
    have hxy : ‖y‖ < ‖x‖ := lt_of_not_ge hnxy
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg y) hxy
    have hm := mul_lt_mul_of_pos_right hxy hxpos
    nlinarith
  let H : Finset (Fin N) := Finset.univ.filter (fun i => inner ℝ normal (h i) = beta)
  have hface : x ∈ convexHull ℝ (h '' (H : Set (Fin N))) :=
    supportingFaceHull N d h x normal beta hx
      (fun i => hbound (h i) (subset_convexHull ℝ _ (Set.mem_range_self i))) rfl
  have hplane : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | inner ℝ normal z = beta} := by
    intro a ha b hb s t _hs _ht hst
    have ha' : inner ℝ normal a = beta := ha
    have hb' : inner ℝ normal b = beta := hb
    change inner ℝ normal (s • a + t • b) = beta
    simp only [inner_add_right, inner_smul_right, ha', hb']
    rw [← add_mul, hst, one_mul]
  have hcontain : convexHull ℝ (h '' (H : Set (Fin N))) ⊆
      {z : EuclideanSpace ℝ (Fin d) | inner ℝ normal z = beta} := by
    apply convexHull_min _ hplane
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hnot : (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (h '' (H : Set (Fin N))) := by
    intro hh
    have hz : inner ℝ normal 0 = beta := hcontain hh
    rw [inner_zero_right] at hz
    linarith
  exact ⟨x, H, hface, hnot, hxnorm⟩

#print axioms supportingFaceHull
#print axioms projectedExposedFace

lemma supportingFaceHullOn (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
    (H : Finset (Fin N)) (x normal : EuclideanSpace ℝ (Fin d)) (beta : ℝ)
    (hx : x ∈ convexHull ℝ (h '' (H : Set (Fin N))))
    (hbound : ∀ i ∈ H, inner ℝ normal (h i) ≤ beta)
    (heq : inner ℝ normal x = beta) :
    x ∈ convexHull ℝ (h '' ((H.filter
      (fun i : Fin N => inner ℝ normal (h i) = beta) : Finset (Fin N)) : Set (Fin N))) := by
  classical
  obtain ⟨ι, fin, z, w, hz, _hind, hw, hws, hcombo⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := fin
  have hboundz (i : ι) : inner ℝ normal (z i) ≤ beta := by
    obtain ⟨j, hjH, hj⟩ := hz (Set.mem_range_self i)
    simpa only [hj] using hbound j hjH
  have hinner : (∑ i, w i * inner ℝ normal (z i)) = beta := by
    have hh := congrArg (fun y => inner ℝ normal y) hcombo
    simpa only [inner_sum, inner_smul_right, heq] using hh
  have hsum : (∑ i, w i * (beta - inner ℝ normal (z i))) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul, hinner, sub_self]
  have hzEq (i : ι) : inner ℝ normal (z i) = beta := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (hboundz i)))).mp hsum i (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i)))).symm
  apply mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hws _ hcombo
  intro i
  obtain ⟨j, hjH, hj⟩ := hz (Set.mem_range_self i)
  exact ⟨j, Finset.mem_filter.mpr ⟨hjH, by simpa only [hj] using hzEq i⟩, hj⟩

lemma closestHullSupport (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
    (H : Finset (Fin N)) (hH : H.Nonempty)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (h '' (H : Set (Fin N)))) :
    ∃ (x : EuclideanSpace ℝ (Fin d)) (J : Finset (Fin N)),
      J ⊆ H ∧ J.Nonempty ∧ x ∈ convexHull ℝ (h '' (J : Set (Fin N))) ∧ x ≠ 0 ∧
      (∀ j ∈ J, inner ℝ (h j) x = ‖x‖ ^ 2) ∧
      ∀ y ∈ convexHull ℝ (h '' (H : Set (Fin N))), ‖x‖ ≤ ‖y‖ := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (h '' (H : Set (Fin N)))
  have hne : C.Nonempty := by
    obtain ⟨i, hi⟩ := hH
    exact ⟨h i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  have hcompact : IsCompact C := (H.finite_toSet.image h).isCompact_convexHull ℝ
  have hconvex : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨x, hx, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    hcompact.isClosed.isComplete hconvex (0 : EuclideanSpace ℝ (Fin d))
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconvex hx).mp hmin
  let normal : EuclideanSpace ℝ (Fin d) := -x
  let beta : ℝ := inner ℝ normal x
  have hbound (i : Fin N) (hi : i ∈ H) : inner ℝ normal (h i) ≤ beta := by
    have hh := hvar (h i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    simp only [zero_sub] at hh
    change inner ℝ normal (h i - x) ≤ 0 at hh
    rw [inner_sub_right] at hh
    exact sub_nonpos.mp hh
  let J := H.filter (fun i => inner ℝ normal (h i) = beta)
  have hface : x ∈ convexHull ℝ (h '' (J : Set (Fin N))) :=
    supportingFaceHullOn N d h H x normal beta hx hbound rfl
  have hJ : J.Nonempty := by
    by_contra hn
    have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa only [he, Finset.coe_empty, Set.image_empty, convexHull_empty, Set.mem_empty_iff_false] using hface
  have hxne : x ≠ 0 := by
    intro he
    apply hzero
    simpa only [he] using hx
  refine ⟨x, J, Finset.filter_subset _ _, hJ, hface, hxne, ?_, ?_⟩
  · intro j hj
    have hh : inner ℝ (-x) (h j) = inner ℝ (-x) x := (Finset.mem_filter.mp hj).2
    simp only [inner_neg_left] at hh
    rw [real_inner_comm, real_inner_self_eq_norm_sq] at hh
    linarith
  · intro y hy
    have hbdd : BddBelow (Set.range (fun w : C => ‖(0 : EuclideanSpace ℝ (Fin d)) - w‖)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have hh := ciInf_le hbdd (⟨y, hy⟩ : C)
    rw [← hmin] at hh
    simpa only [zero_sub, norm_neg] using hh

#print axioms supportingFaceHullOn
#print axioms closestHullSupport

end LemmaHullGeometry


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaIntegralProjection

lemma integerSolutionNumerators (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (t : Fin n → ℝ) (hdet : A.det ≠ 0)
    (hsolve : Matrix.mulVec (fun i j => (A i j : ℝ)) t =
      fun i => (b i : ℝ)) :
    ∃ c : Fin n → ℤ, ∀ i, (A.det : ℝ) * t i = (c i : ℝ) := by
  classical
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j : ℝ)
  let v : Fin n → ℝ := fun i => (b i : ℝ)
  have hdcast : (A.det : ℝ) = R.det := (Int.castRingHom ℝ).map_det A
  have hdR : R.det ≠ 0 := by rw [← hdcast]; exact_mod_cast hdet
  have hsolve' : R.mulVec t = v := hsolve
  have ht : t = R⁻¹.mulVec v := by
    rw [← hsolve', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hdR), Matrix.one_mulVec]
  refine ⟨fun i => (A.updateCol i b).det, ?_⟩
  intro i
  have hupdate : (fun j k => ((A.updateCol i b) j k : ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      R.updateCol i v := by
    ext j k
    by_cases hk : k = i <;> simp [Matrix.updateCol, hk, R, v]
  have hcast : ((A.updateCol i b).det : ℝ) = (R.updateCol i v).det := by
    calc
      _ = Matrix.det (fun j k => ((A.updateCol i b) j k : ℝ)) :=
        (Int.castRingHom ℝ).map_det (A.updateCol i b)
      _ = _ := congrArg Matrix.det hupdate
  have hc := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer R v (isUnit_iff_ne_zero.mpr hdR)) i
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, ← hdcast, ← ht, ← hcast] using hc

lemma affineProjectionDenominator (r d D : ℕ) (A : Matrix (Fin r) (Fin d) ℤ)
    (b : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d))
    (hD : 0 < D)
    (hdet : (A * A.transpose).det ≠ 0)
    (hy : y - WithLp.toLp 2 (fun k => (b k : ℝ) / (D : ℝ)) ∈
      Submodule.span ℝ (Set.range (fun i => WithLp.toLp 2 (fun k => (A i k : ℝ)))))
    (horth : ∀ i, inner ℝ (WithLp.toLp 2 (fun k => (A i k : ℝ))) y = 0) :
    ∃ z : Fin d → ℤ, ∀ k,
      y k = (z k : ℝ) / ((D : ℝ) * ((A * A.transpose).det : ℝ)) := by
  classical
  let w : Fin r → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun k => (A i k : ℝ))
  let base : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (b k : ℝ) / (D : ℝ))
  let bvec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (b k : ℝ))
  let G : Matrix (Fin r) (Fin r) ℤ := A * A.transpose
  let R : Matrix (Fin r) (Fin r) ℝ := fun i j => (G i j : ℝ)
  let rhs : Fin r → ℤ := fun i => -(∑ k, A i k * b k)
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hbase : (D : ℝ) • base = bvec := by
    ext k
    change (D : ℝ) * ((b k : ℝ) / (D : ℝ)) = (b k : ℝ)
    field_simp [hDreal.ne']
  have hGram : R = Matrix.gram ℝ w := by
    ext i j
    change ((∑ k, A i k * A j k : ℤ) : ℝ) = inner ℝ (w i) (w j)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    change (A i k : ℝ) * (A j k : ℝ) = (A j k : ℝ) * (A i k : ℝ)
    ring
  have hbinner (i : Fin r) : (D : ℝ) * inner ℝ (w i) base =
      ((∑ k, A i k * b k : ℤ) : ℝ) := by
    rw [← inner_smul_right, hbase, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    change (b k : ℝ) * (A i k : ℝ) = (A i k : ℝ) * (b k : ℝ)
    ring
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  let t : Fin r → ℝ := fun i => (D : ℝ) * c i
  have hsolve : R.mulVec t = fun i => (rhs i : ℝ) := by
    funext i
    calc
      _ = (D : ℝ) * inner ℝ (w i) (∑ j, c j • w j) := by
        change (∑ j, R i j * ((D : ℝ) * c j)) = _
        rw [inner_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hGram, inner_smul_right]
        change inner ℝ (w i) (w j) * ((D : ℝ) * c j) =
          (D : ℝ) * (c j * inner ℝ (w i) (w j))
        ring
      _ = (D : ℝ) * inner ℝ (w i) (y - base) := by rw [hc]
      _ = _ := by
        rw [inner_sub_right, horth, zero_sub, mul_neg, hbinner]
        simp only [rhs, Int.cast_neg]
  obtain ⟨q, hq⟩ := integerSolutionNumerators r G rhs t hdet hsolve
  have hcoef (i : Fin r) : (G.det : ℝ) * (D : ℝ) * c i = (q i : ℝ) := by
    simpa only [t, mul_assoc] using hq i
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hycoord (k : Fin d) : y k = (b k : ℝ) / (D : ℝ) + ∑ i, c i * (A i k : ℝ) := by
    have hh := congrArg (fun x : EuclideanSpace ℝ (Fin d) => (e x) k) hc
    simp only [map_sum, map_smul, map_sub, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hh
    change (∑ i, c i * (A i k : ℝ)) = y k - (b k : ℝ) / (D : ℝ) at hh
    linarith
  refine ⟨fun k => G.det * b k + ∑ i, q i * A i k, ?_⟩
  intro k
  have hprod : (D : ℝ) * (G.det : ℝ) * y k =
      ((G.det * b k + ∑ i, q i * A i k : ℤ) : ℝ) := by
    calc
      _ = (G.det : ℝ) * (b k : ℝ) +
          ∑ i, ((G.det : ℝ) * (D : ℝ) * c i) * (A i k : ℝ) := by
        rw [hycoord, mul_add, Finset.mul_sum]
        congr 1
        · field_simp [hDreal.ne']
          <;> ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
      _ = _ := by simp_rw [hcoef]; push_cast; rfl
  have hdetReal : (G.det : ℝ) ≠ 0 := by exact_mod_cast hdet
  apply (eq_div_iff (mul_ne_zero hDreal.ne' hdetReal)).mpr
  simpa only [mul_comm] using hprod

#print axioms integerSolutionNumerators
#print axioms affineProjectionDenominator

end LemmaIntegralProjection


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaHullGeometry

lemma hullDisplacementInSpan (N d : ℕ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N))
    (x o : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ convexHull ℝ (h '' (H : Set (Fin N)))) :
    x - o ∈ Submodule.span ℝ ((fun j => h j - o) '' (H : Set (Fin N))) := by
  classical
  obtain ⟨ι, fin, z, w, hz, _hind, _hw, hws, hcombo⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  letI := fin
  let M := Submodule.span ℝ ((fun j => h j - o) '' (H : Set (Fin N)))
  have hmem : (∑ i, w i • (z i - o)) ∈ M := by
    apply M.sum_mem
    intro i _
    apply M.smul_mem
    obtain ⟨j, hj, hzj⟩ := hz (Set.mem_range_self i)
    apply Submodule.subset_span
    exact ⟨j, hj, congrArg (fun v => v - o) hzj⟩
  have heq : (∑ i, w i • (z i - o)) = x - o := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, hcombo, ← Finset.sum_smul, hws, one_smul]
  rw [← heq]
  exact hmem

#print axioms hullDisplacementInSpan

end LemmaHullGeometry


namespace LemmaBitBounds

lemma rationalHullGapHeight : GeometryClause07 := by
  classical
  intro N d S D a h H hS hN hd hD hDb ha hcoord hzero y hy
  have hH : H.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa only [he, Finset.coe_empty, Set.image_empty, convexHull_empty,
      Set.mem_empty_iff_false] using hy
  obtain ⟨x, J, hJH, hJ, hx, hxne, hsupport, hminimal⟩ :=
    LemmaHullGeometry.closestHullSupport N d h H hH hzero
  obtain ⟨j0, hj0⟩ := hJ
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  let v : J → EuclideanSpace ℝ (Fin d) := fun j => h j - h j0
  let w : J → EuclideanSpace ℝ (Fin d) :=
    fun j => WithLp.toLp 2 (fun k => ((a j k - a j0 k : ℤ) : ℝ))
  have hw (j : J) : w j = (D : ℝ) • v j := by
    ext k
    change ((a j k - a j0 k : ℤ) : ℝ) = (D : ℝ) * (h j k - h j0 k)
    rw [hcoord, hcoord]
    push_cast
    field_simp [hDreal.ne']
  have hspan : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hh := (Submodule.span ℝ (Set.range w)).smul_mem ((D : ℝ)⁻¹)
        (Submodule.subset_span (Set.mem_range_self j))
      rw [hw j, smul_smul, inv_mul_cancel₀ hDreal.ne', one_smul] at hh
      exact hh
  have hrange : Set.range v = ((fun j => h j - h j0) '' (J : Set (Fin N))) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hxspan : x - h j0 ∈ Submodule.span ℝ (Set.range w) := by
    rw [hspan, hrange]
    exact LemmaHullGeometry.hullDisplacementInSpan N d h J x (h j0) hx
  have horth (j : J) : inner ℝ (w j) x = 0 := by
    rw [hw, inner_smul_left]
    have hj := hsupport j j.property
    have h0 := hsupport j0 hj0
    change (D : ℝ) * inner ℝ (h j - h j0) x = 0
    rw [inner_sub_left, hj, h0, sub_self, mul_zero]
  let r : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range w))
  obtain ⟨u, hu, huspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range w)
  have hindex : ∀ i : Fin r, ∃ j : J, w j = u i := hu
  choose iota hiota using hindex
  have hrD : r ≤ d := by simpa [r] using hlin.fintype_card_le_finrank
  have hrS : r ≤ S := hrD.trans hd
  let A : Matrix (Fin r) (Fin d) ℤ := fun i k => a (iota i) k - a j0 k
  let G : Matrix (Fin r) (Fin r) ℤ := A * A.transpose
  let R : Matrix (Fin r) (Fin r) ℝ := Matrix.gram ℝ u
  have hucoord (i : Fin r) (k : Fin d) : u i k = (A i k : ℝ) := by
    rw [← hiota i]
  have huroot (i : Fin r) : WithLp.toLp 2 (fun k => (A i k : ℝ)) = u i := by
    ext k
    exact (hucoord i k).symm
  have hcast : (fun i j => (G i j : ℝ) : Matrix (Fin r) (Fin r) ℝ) = R := by
    ext i j
    change ((∑ k, A i k * A j k : ℤ) : ℝ) = inner ℝ (u i) (u j)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [hucoord, hucoord]
    ring
  have hdetR : R.det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hlin
  have hdcast : (G.det : ℝ) = R.det := by
    calc
      _ = Matrix.det (fun i j => (G i j : ℝ)) := (Int.castRingHom ℝ).map_det G
      _ = _ := congrArg Matrix.det hcast
  have hdetG : G.det ≠ 0 := by
    intro he
    apply hdetR
    rw [← hdcast, he, Int.cast_zero]
  have hxspanU : x - WithLp.toLp 2 (fun k => (a j0 k : ℝ) / (D : ℝ)) ∈
      Submodule.span ℝ (Set.range (fun i => WithLp.toLp 2 (fun k => (A i k : ℝ)))) := by
    have hbase : WithLp.toLp 2 (fun k => (a j0 k : ℝ) / (D : ℝ)) = h j0 := by
      ext k
      exact (hcoord j0 k).symm
    rw [hbase]
    simp_rw [huroot]
    rw [huspan]
    exact hxspan
  obtain ⟨z, hz⟩ := LemmaIntegralProjection.affineProjectionDenominator r d D A
    (a j0) x hD hdetG hxspanU (fun i => by rw [huroot, ← hiota i]; exact horth (iota i))
  have hAbound (i : Fin r) (k : Fin d) : (A i k).natAbs ≤ 2 ^ (6 * S ^ 2 + 1) := by
    calc
      _ ≤ (a (iota i) k).natAbs + (a j0 k).natAbs := Int.natAbs_sub_le _ _
      _ ≤ 2 ^ (6 * S ^ 2) + 2 ^ (6 * S ^ 2) := Nat.add_le_add (ha _ _) (ha _ _)
      _ = _ := by rw [pow_succ]; omega
  have hAreal (i : Fin r) (k : Fin d) : abs (A i k : ℝ) ≤ (2 : ℝ) ^ (6 * S ^ 2 + 1) := by
    have hh : (|(A i k)| : ℤ) ≤ (2 ^ (6 * S ^ 2 + 1) : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hAbound i k
    exact_mod_cast hh
  have hdPow : (d : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast natSizeBound d S hd
  have hGreal (i j : Fin r) : abs (G i j : ℝ) ≤ (2 : ℝ) ^ (14 * S ^ 2) := by
    change abs ((∑ k, A i k * A j k : ℤ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ ∑ k, abs ((A i k : ℝ) * (A j k : ℝ)) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (2 : ℝ) ^ (6 * S ^ 2 + 1) * (2 : ℝ) ^ (6 * S ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hAreal i k) (hAreal j k) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * ((2 : ℝ) ^ (6 * S ^ 2 + 1) * (2 : ℝ) ^ (6 * S ^ 2 + 1)) := by simp
      _ ≤ (2 : ℝ) ^ S * ((2 : ℝ) ^ (6 * S ^ 2 + 1) * (2 : ℝ) ^ (6 * S ^ 2 + 1)) := by gcongr
      _ = (2 : ℝ) ^ (S + (6 * S ^ 2 + 1) + (6 * S ^ 2 + 1)) := by
        repeat rw [← pow_add]
        congr 1
        ring
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
  have hGbound (i j : Fin r) : (G i j).natAbs ≤ 2 ^ (14 * S ^ 2) := by
    have hh : (|(G i j)| : ℤ) ≤ (2 ^ (14 * S ^ 2) : ℕ) := by exact_mod_cast hGreal i j
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact hh
  have hfact : r.factorial ≤ 2 ^ (S * r) := by
    calc
      _ ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ S) ^ r := Nat.pow_le_pow_left (natSizeBound r S hrS) r
      _ = _ := (pow_mul _ _ _).symm
  have hdetBound : G.det.natAbs ≤ 2 ^ (15 * S ^ 3) := by
    calc
      _ ≤ r.factorial * (2 ^ (14 * S ^ 2)) ^ r := integerDeterminantBound r G _ hGbound
      _ ≤ 2 ^ (S * r) * (2 ^ (14 * S ^ 2)) ^ r := Nat.mul_le_mul_right _ hfact
      _ = 2 ^ (S * r + 14 * S ^ 2 * r) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.mul_le_mul_left S hrS, Nat.mul_le_mul_left (14 * S ^ 2) hrS]
  have hdenBound : D * G.det.natAbs ≤ 2 ^ (18 * S ^ 3) := by
    calc
      _ ≤ 2 ^ (6 * S ^ 2) * 2 ^ (15 * S ^ 3) := Nat.mul_le_mul hDb hdetBound
      _ = 2 ^ (6 * S ^ 2 + 15 * S ^ 3) := (pow_add _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith [Nat.mul_le_mul_right (S ^ 2) hS]
  have hdenReal : (D : ℝ) * abs (G.det : ℝ) ≤ (2 : ℝ) ^ (18 * S ^ 3) := by
    have hh : (D : ℤ) * |G.det| ≤ (2 ^ (18 * S ^ 3) : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hdenBound
    exact_mod_cast hh
  have hdetReal : (G.det : ℝ) ≠ 0 := by exact_mod_cast hdetG
  have hdenPos : 0 < (D : ℝ) * abs (G.det : ℝ) := mul_pos hDreal (abs_pos.mpr hdetReal)
  have hxcoord : ∃ k : Fin d, x k ≠ 0 := by
    by_contra hn
    apply hxne
    ext k
    exact not_ne_iff.mp (not_exists.mp hn k)
  obtain ⟨k, hk⟩ := hxcoord
  have hznonzero : z k ≠ 0 := by
    intro he
    apply hk
    rw [hz k, he, Int.cast_zero, zero_div]
  have hzabs : (1 : ℝ) ≤ abs (z k : ℝ) := by
    have hh : 1 ≤ (z k).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hznonzero)
    have hhZ : (1 : ℤ) ≤ |z k| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    exact_mod_cast hhZ
  have hxlower : (1 : ℝ) / (2 : ℝ) ^ (18 * S ^ 3) ≤ abs (x k) := by
    rw [hz k, abs_div, abs_mul, abs_of_pos hDreal]
    calc
      _ ≤ 1 / ((D : ℝ) * abs (G.det : ℝ)) :=
        one_div_le_one_div_of_le hdenPos hdenReal
      _ ≤ _ := div_le_div_of_nonneg_right hzabs hdenPos.le
  have hcoordnorm : abs (x k) ≤ ‖x‖ := by
    have hh : (x k) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa only [sq_abs] using hh)
  exact hxlower.trans (hcoordnorm.trans (hminimal y hy))

#print axioms rationalHullGapHeight

end LemmaBitBounds


namespace LemmaBitBounds

-- Gap is the already approved original-input target's unproved Clause07.
-- This implication does not introduce it as an allowed imported contract.
lemma interiorRadiusFromGap (gap : GeometryClause07) : GeometryClause08 := by
  classical
  intro S N d D a h hS hN hd hD hDb ha hcoord hzero y hy
  by_contra hout
  obtain ⟨x, H, hx, hnot, hxnorm⟩ := LemmaHullGeometry.projectedExposedFace N d h hzero y hout
  have hg := gap N d S D a h H hS hN hd hD hDb ha hcoord hnot x hx
  have hynorm : ‖y‖ ≤ (1 : ℝ) / (2 : ℝ) ^ (20 * S ^ 3) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hS3 : 0 < S ^ 3 := by positivity
  have he : 18 * S ^ 3 < 20 * S ^ 3 := by omega
  have hpow : (2 : ℝ) ^ (18 * S ^ 3) < (2 : ℝ) ^ (20 * S ^ 3) :=
    pow_lt_pow_right₀ (by norm_num) he
  have hstrict : (1 : ℝ) / (2 : ℝ) ^ (20 * S ^ 3) <
      (1 : ℝ) / (2 : ℝ) ^ (18 * S ^ 3) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hpow
  linarith

-- The only remaining geometric leaf in this local assembly is the gap.
-- It is still UNPROVED; do not submit this implication as a complete target.
lemma originalInputBoundsFromGap
    (gap : GeometryClause07)
    (denominator : Conway.Targets.convexCumulativeDenominator) :
    Conway.Targets.convexOriginalInputBitBounds :=
  originalInputBoundsFromGapRadius gap (interiorRadiusFromGap gap) denominator

#print axioms interiorRadiusFromGap
#print axioms originalInputBoundsFromGap

end LemmaBitBounds


namespace Conway.Proofs

theorem convexOriginalInputBitBounds
    (denominator : Conway.Targets.convexCumulativeDenominator) :
    Conway.Targets.convexOriginalInputBitBounds :=
  LemmaBitBounds.originalInputBoundsFromGap
    LemmaBitBounds.rationalHullGapHeight denominator

#print axioms convexOriginalInputBitBounds

end Conway.Proofs
