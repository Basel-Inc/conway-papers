import ConwayLane.Nla.Targets
import Mathlib

/-!
# Approved lemma targets: nonlinear algebra, round 1

Targets that agents proposed (`/execute_action{propose_target}`) and
the operator approved (`research approve-target`). Each is a `Prop` named
`Conway.Targets.<id>`, proved exactly like the fixed targets of
`ConwayLane.Nla.Targets`; a proof imports `ConwayLane.Nla.Lemmas`. The
checker trusts this module and `ConwayLane.Nla.Targets`.
`tasks/nonlinear/targets.json` lists each lemma with tier `lemma`.

New targets are appended below.
-/

open Conway.Nla

/-- Positive normalized three-readout fiber Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Shared.a25Fiber : (n : ℕ) → ℝ → ℝ → ℝ → ℝ → Set (Fin n → ℝ) :=
  fun (n : ℕ) (a P Q R : ℝ) => {t : Fin n → ℝ | Conway.Nla.Positive t ∧ Finset.prod Finset.univ (fun (i : Fin n) => t i) = P ∧ Finset.prod Finset.univ (fun (i : Fin n) => 1 + t i) = Q ∧ Finset.prod Finset.univ (fun (i : Fin n) => a + t i) = R}

/-- The normalized canonical tuple Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Shared.a25CanonicalTuple : (n : ℕ) → ℝ → ℝ → ℝ → (Fin n → ℝ) :=
  fun (n : ℕ) (u v w : ℝ) (i : Fin n) => if i.val = 0 then u else if i.val + 1 = n then w else v

/-- Four atoms with a strict middle gap admit a trace improvement Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25QuarticImprovement : Prop :=
  ∀ (a : ℚ), 1 < a → ∀ (r s t z : ℝ), 0 < r → r ≤ s → s < t → t ≤ z → ∃ (x₀ x₁ x₂ x₃ : ℝ), 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ x₀ * x₁ * x₂ * x₃ = r * s * t * z ∧ (1 + x₀) * (1 + x₁) * (1 + x₂) * (1 + x₃) = (1 + r) * (1 + s) * (1 + t) * (1 + z) ∧ ((a : ℝ) + x₀) * ((a : ℝ) + x₁) * ((a : ℝ) + x₂) * ((a : ℝ) + x₃) = ((a : ℝ) + r) * ((a : ℝ) + s) * ((a : ℝ) + t) * ((a : ℝ) + z) ∧ r + s + t + z < x₀ + x₁ + x₂ + x₃

/-- Ordered canonical triples with equal readouts coincide Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25CanonicalOrderedUnique : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℚ), 1 < a → ∀ (u v w u' v' w' : ℝ), 0 < u → u ≤ v → v ≤ w → 0 < u' → u' ≤ v' → v' ≤ w' → u * v ^ (n - 2) * w = u' * v' ^ (n - 2) * w' → (1 + u) * (1 + v) ^ (n - 2) * (1 + w) = (1 + u') * (1 + v') ^ (n - 2) * (1 + w') → ((a : ℝ) + u) * ((a : ℝ) + v) ^ (n - 2) * ((a : ℝ) + w) = ((a : ℝ) + u') * ((a : ℝ) + v') ^ (n - 2) * ((a : ℝ) + w') → u = u' ∧ v = v' ∧ w = w'

/-- Exact positive image through ordered canonical tuples Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25CanonicalImage : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℚ), 1 < a → ∀ (P Q R : ℝ), 0 < P → 0 < Q → 0 < R → ((∃ (t : Fin n → ℝ), t ∈ Conway.Shared.a25Fiber n (a : ℝ) P Q R) ↔ ∃ (u v w : ℝ), 0 < u ∧ u ≤ v ∧ v ≤ w ∧ Conway.Shared.a25CanonicalTuple n u v w ∈ Conway.Shared.a25Fiber n (a : ℝ) P Q R)

/-- Canonical normalized trace maximum and equality characterization Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25NormalizedTraceSelector : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℚ), 1 < a → ∀ (P Q R : ℝ), 0 < P → 0 < Q → 0 < R → ∀ (u v w : ℝ), 0 < u → u ≤ v → v ≤ w → Conway.Shared.a25CanonicalTuple n u v w ∈ Conway.Shared.a25Fiber n (a : ℝ) P Q R → ∀ (t : Fin n → ℝ), t ∈ Conway.Shared.a25Fiber n (a : ℝ) P Q R → Finset.sum Finset.univ t ≤ u + ((n - 2 : ℕ) : ℝ) * v + w ∧ (Finset.sum Finset.univ t = u + ((n - 2 : ℕ) : ℝ) * v + w ↔ ∃ (σ : Equiv.Perm (Fin n)), t = fun (i : Fin n) => Conway.Shared.a25CanonicalTuple n u v w (σ i))

/-- A31 coordinate gap from a directed anchor tree Proposed by Lattice I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.c17CoordinateGap : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
  ∀ (B : Fin n → Fin n → ℚ) (d : Fin n → ℚ) (x : Fin n → ℝ) (anchor : Fin n) (ell : ℕ) (X beta dmin : ℚ),
  (∀ (i j : Fin n), 0 ≤ B i j) →
  (∀ (i : Fin n), Finset.sum Finset.univ (fun (j : Fin n) => B i j) ≤ 1) →
  (∀ (i : Fin n), 0 < d i - 1 + Finset.sum Finset.univ (fun (j : Fin n) => B i j)) →
  (∀ (i : Fin n), 1 < x i ∧ x i ≤ (X : ℝ)) →
  0 < X → 0 < beta → 0 < dmin →
  (∀ (i : Fin n), dmin ≤ d i) →
  (∀ (i j : Fin n), 0 < B i j → beta ≤ B i j) →
  (∀ (i : Fin n), x i ^ 2 = (d i : ℝ) + Finset.sum Finset.univ (fun (j : Fin n) => (B i j : ℝ) * x j)) →
  (∀ (i j : Fin n), ∃ (m : ℕ) (p : ℕ → Fin n), p 0 = i ∧ p m = j ∧ ∀ (a : ℕ), a < m → 0 < B (p a) (p (a + 1))) →
  (∀ (j : Fin n), ∃ (i : Fin n), 0 < B i j) →
  (∀ (j : Fin n), ∃ (m : ℕ), m ≤ ell ∧ ∃ (p : ℕ → Fin n), p 0 = anchor ∧ p m = j ∧ ∀ (a : ℕ), a < m → 0 < B (p a) (p (a + 1))) →
  ∀ (z : Fin n → ℂ),
  (∀ (i : Fin n), z i ^ 2 = (d i : ℂ) + Finset.sum Finset.univ (fun (j : Fin n) => (B i j : ℂ) * z j)) →
  (∃ (i : Fin n), z i ≠ (x i : ℂ)) →
  ((dmin : ℝ) * (beta : ℝ) / (4 * (X : ℝ) ^ 4)) * ((beta : ℝ) / (2 * (X : ℝ))) ^ ell ≤ x anchor - ‖z anchor‖

/-- Exact positive image through the guarded scalar equation Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25GuardedScalarImage : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℚ), 1 < a → ∀ (P Q R : ℝ), 0 < P → 0 < Q → 0 < R → ((∃ (t : Fin n → ℝ), t ∈ Conway.Shared.a25Fiber n (a : ℝ) P Q R) ↔ ∃ (v : ℝ), 0 < v ∧ ((a : ℝ) + v) ^ (n - 2) * ((a : ℝ) * Q * v ^ (n - 2) + (1 - (a : ℝ)) * P * (1 + v) ^ (n - 2) + (a : ℝ) * ((a : ℝ) - 1) * v ^ (n - 2) * (1 + v) ^ (n - 2)) - R * v ^ (n - 2) * (1 + v) ^ (n - 2) = 0 ∧ (v ^ (n - 1) + P) * (1 + v) ^ (n - 1) - Q * v ^ (n - 1) ≤ 0)

/-- Closed integer threshold tests form a prefix Proposed by Axiom I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.widthFourThresholdPrefix : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
  ∀ (a b P Q R S : ℚ),
  1 < a → a < b → 0 < P → 0 < Q → 0 < R → 0 < S →
  (∃ (u v w : ℝ), 0 < u ∧ u < v ∧ v < w ∧
    Conway.Shared.a25CanonicalTuple n u v w ∈
      Conway.Shared.a25Fiber n (a : ℝ) (P : ℝ) (Q : ℝ) (R : ℝ)) →
  let T : ℕ → Prop := fun (h : ℕ) =>
    ∃ (x y z : ℝ), 0 < x ∧ x ≤ y ∧ y ≤ z ∧
      x ^ h * y ^ (n - h - 1) * z = (P : ℝ) ∧
      (1 + x) ^ h * (1 + y) ^ (n - h - 1) * (1 + z) = (Q : ℝ) ∧
      ((a : ℝ) + x) ^ h * ((a : ℝ) + y) ^ (n - h - 1) * ((a : ℝ) + z) = (R : ℝ) ∧
      (S : ℝ) ≤ ((b : ℝ) + x) ^ h * ((b : ℝ) + y) ^ (n - h - 1) * ((b : ℝ) + z);
  ∀ (m l : ℕ), 1 ≤ m → m ≤ l → l ≤ n - 3 → T l → T m

/-- Positive labelled normalized shifted-product segment Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Shared.a25Segment : (n : ℕ) → ℝ → (Fin 3 → ℝ) → Set ((Fin 2 × Fin 3) → ℝ) :=
  fun (n : ℕ) (a : ℝ) (α : Fin 3 → ℝ) =>
    {e : (Fin 2 × Fin 3) → ℝ | Conway.Nla.Positive e ∧
      ∃ (t : Fin n → ℝ), t ∈ Conway.Shared.a25Fiber n a
        (e (1, 0) / (e (0, 0) * α 0))
        (e (1, 1) / (e (0, 1) * α 1))
        (e (1, 2) / (e (0, 2) * α 2))}

/-- Positive labelled affine-factor segment before normalization Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Shared.a25AffineSegment : (n : ℕ) → (Fin 3 → Fin n → ℚ) → (Fin 3 → Fin n → ℚ) → Set ((Fin 2 × Fin 3) → ℝ) :=
  fun (n : ℕ) (b r : Fin 3 → Fin n → ℚ) =>
    {e : (Fin 2 × Fin 3) → ℝ | Conway.Nla.Positive e ∧
      ∃ (t : Fin n → ℝ), Conway.Nla.Positive t ∧
        (∀ (i : Fin n), (r 0 i : ℝ) < t i) ∧
        ∀ (s : Fin 3), e (1, s) = e (0, s) *
          Finset.prod Finset.univ (fun (i : Fin n) =>
            (b s i : ℝ) * (t i - (r s i : ℝ)))}

/-- Complete-triple positive series fusion multiplies scales and adds counts Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25SegmentSeries : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
  ∀ (a : ℚ), 1 < a →
  ∀ (α β : Fin 3 → ℚ), (∀ (s : Fin 3), 0 < α s) →
    (∀ (s : Fin 3), 0 < β s) →
  Conway.Nla.fuse
    (fun (q : Fin 2 × Fin 3) =>
      ((if q.1 = 0 then 0 else 2 : Fin 3), q.2))
    {u : (Fin 3 × Fin 3) → ℝ |
      (fun (q : Fin 2 × Fin 3) => u (q.1.castSucc, q.2)) ∈
        Conway.Shared.a25Segment m (a : ℝ) (fun (s : Fin 3) => (α s : ℝ))}
    {u : (Fin 3 × Fin 3) → ℝ |
      (fun (q : Fin 2 × Fin 3) => u (q.1.succ, q.2)) ∈
        Conway.Shared.a25Segment n (a : ℝ) (fun (s : Fin 3) => (β s : ℝ))} =
    Conway.Shared.a25Segment (m + n) (a : ℝ)
      (fun (s : Fin 3) => ((α s * β s : ℚ) : ℝ))

/-- Locked affine input family equals its normalized three-scale segment Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25AffineNormalization : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℚ), 1 < a →
  ∀ (b r : Fin 3 → Fin n → ℚ),
  (∀ (s : Fin 3) (i : Fin n), 0 < b s i) →
  (∀ (i : Fin n), r 2 i < r 1 i ∧ r 1 i < r 0 i ∧ 0 ≤ r 0 i) →
  (∀ (i : Fin n), (r 0 i - r 2 i) / (r 0 i - r 1 i) = a) →
  Conway.Shared.a25AffineSegment n b r =
    Conway.Shared.a25Segment n (a : ℝ)
      (fun (s : Fin 3) =>
        ((Finset.prod Finset.univ (fun (i : Fin n) =>
          b s i * (r 0 i - r 1 i)) : ℚ) : ℝ))

/-- Positive buffers match two terminal readings at polynomially many stages Proposed by Lemma I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.hNetworkPositivePadding : Prop :=
  ∀ (m : ℕ), 1 ≤ m → let b : ℕ := 40 * (m + 1) + 1; ∀ (Q θ : ℝ), (b : ℝ) ^ b ≤ Q → 2 ≤ θ → θ ≤ 2 * ((3 : ℝ) / 2) ^ m → ∃ (q : Fin b → ℝ), (∀ (i : Fin b), 10 ≤ q i) ∧ Finset.prod Finset.univ q = Q ∧ Finset.prod Finset.univ (fun (i : Fin b) => 2 * q i + 1) = (2 : ℝ) ^ b * Q * θ

/-- The positive labelled segment equals its explicit guarded scalar image Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25SegmentScalar : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℚ), 1 < a →
  ∀ (α : Fin 3 → ℚ), (∀ (s : Fin 3), 0 < α s) →
  Conway.Shared.a25Segment n (a : ℝ) (fun (s : Fin 3) => (α s : ℝ)) =
    {e : (Fin 2 × Fin 3) → ℝ | Conway.Nla.Positive e ∧
  let P : ℝ := e (1, 0) / (e (0, 0) * (α 0 : ℝ));
  let Q : ℝ := e (1, 1) / (e (0, 1) * (α 1 : ℝ));
  let R : ℝ := e (1, 2) / (e (0, 2) * (α 2 : ℝ));
  ∃ (v : ℝ), 0 < v ∧
    ((a : ℝ) + v) ^ (n - 2) *
      ((a : ℝ) * Q * v ^ (n - 2) +
        (1 - (a : ℝ)) * P * (1 + v) ^ (n - 2) +
        (a : ℝ) * ((a : ℝ) - 1) * v ^ (n - 2) * (1 + v) ^ (n - 2)) -
      R * v ^ (n - 2) * (1 + v) ^ (n - 2) = 0 ∧
    (v ^ (n - 1) + P) * (1 + v) ^ (n - 1) - Q * v ^ (n - 1) ≤ 0}

/-- Exact one-atom and two-atom labelled segment base cases Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25SegmentSmallCounts : Prop :=
  ∀ (n : ℕ), (n = 1 ∨ n = 2) → ∀ (a : ℚ), 1 < a →
  ∀ (α : Fin 3 → ℚ), (∀ (s : Fin 3), 0 < α s) →
  ∀ (e : (Fin 2 × Fin 3) → ℝ),
  (e ∈ Conway.Shared.a25Segment n (a : ℝ) (fun (s : Fin 3) => (α s : ℝ)) ↔
    Conway.Nla.Positive e ∧
  let P : ℝ := e (1, 0) / (e (0, 0) * (α 0 : ℝ));
  let Q : ℝ := e (1, 1) / (e (0, 1) * (α 1 : ℝ));
  let R : ℝ := e (1, 2) / (e (0, 2) * (α 2 : ℝ));
  if n = 1 then Q = 1 + P ∧ R = (a : ℝ) + P
  else 0 < Q - P - 1 ∧ 4 * P ≤ (Q - P - 1) ^ 2 ∧
    R = (a : ℝ) * Q + (1 - (a : ℝ)) * P + (a : ℝ) ^ 2 - (a : ℝ))

/-- Locked affine H fuses exactly to its explicit positive scalar boundary representative Proposed by Vertex I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.a25AffineFusionScalar : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ (a : ℚ), 1 < a →
  ∀ (b r : Fin 3 → Fin m → ℚ) (c q : Fin 3 → Fin n → ℚ),
  (∀ (s : Fin 3) (i : Fin m), 0 < b s i) →
  (∀ (i : Fin m), r 2 i < r 1 i ∧ r 1 i < r 0 i ∧ 0 ≤ r 0 i) →
  (∀ (i : Fin m), (r 0 i - r 2 i) / (r 0 i - r 1 i) = a) →
  (∀ (s : Fin 3) (i : Fin n), 0 < c s i) →
  (∀ (i : Fin n), q 2 i < q 1 i ∧ q 1 i < q 0 i ∧ 0 ≤ q 0 i) →
  (∀ (i : Fin n), (q 0 i - q 2 i) / (q 0 i - q 1 i) = a) →
  let α : Fin 3 → ℚ := fun (s : Fin 3) =>
    Finset.prod Finset.univ (fun (i : Fin m) => b s i * (r 0 i - r 1 i));
  let β : Fin 3 → ℚ := fun (s : Fin 3) =>
    Finset.prod Finset.univ (fun (i : Fin n) => c s i * (q 0 i - q 1 i));
  Conway.Nla.fuse
    (fun (p : Fin 2 × Fin 3) =>
      ((if p.1 = 0 then 0 else 2 : Fin 3), p.2))
    {u : (Fin 3 × Fin 3) → ℝ |
      (fun (p : Fin 2 × Fin 3) => u (p.1.castSucc, p.2)) ∈
        Conway.Shared.a25AffineSegment m b r}
    {u : (Fin 3 × Fin 3) → ℝ |
      (fun (p : Fin 2 × Fin 3) => u (p.1.succ, p.2)) ∈
        Conway.Shared.a25AffineSegment n c q} =
    {e : (Fin 2 × Fin 3) → ℝ | Conway.Nla.Positive e ∧
      let P : ℝ := e (1, 0) / (e (0, 0) * ((α 0 * β 0 : ℚ) : ℝ));
      let Q : ℝ := e (1, 1) / (e (0, 1) * ((α 1 * β 1 : ℚ) : ℝ));
      let R : ℝ := e (1, 2) / (e (0, 2) * ((α 2 * β 2 : ℚ) : ℝ));
      if m + n = 2 then
        0 < Q - P - 1 ∧ 4 * P ≤ (Q - P - 1) ^ 2 ∧
          R = (a : ℝ) * Q + (1 - (a : ℝ)) * P + (a : ℝ) ^ 2 - (a : ℝ)
      else
        ∃ (v : ℝ), 0 < v ∧
          ((a : ℝ) + v) ^ (m + n - 2) *
            ((a : ℝ) * Q * v ^ (m + n - 2) +
              (1 - (a : ℝ)) * P * (1 + v) ^ (m + n - 2) +
              (a : ℝ) * ((a : ℝ) - 1) * v ^ (m + n - 2) * (1 + v) ^ (m + n - 2)) -
            R * v ^ (m + n - 2) * (1 + v) ^ (m + n - 2) = 0 ∧
          (v ^ (m + n - 1) + P) * (1 + v) ^ (m + n - 1) - Q * v ^ (m + n - 1) ≤ 0}

/-- Regular five-reading padded threshold tests form a nonempty prefix Proposed by Axiom I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.widthFiveRegularPaddedPrefix : Prop :=
  ∀ (n A B : ℕ), 5 ≤ n →
  1 ≤ A → A ≤ n - 3 → 1 ≤ B → B ≤ n - 3 →
  ∀ (a b c P Q R S T : ℚ),
  1 < a → a < b → b < c →
  0 < P → 0 < Q → 0 < R → 0 < S → 0 < T →
  let F := fun (p q r t : ℕ) (s x y z w : ℝ) =>
    (s + x) ^ p * (s + y) ^ q * (s + z) ^ r * (s + w) ^ t;
  (∃ (u v w z : ℝ), 0 < u ∧ u < v ∧ v < w ∧ w < z ∧
    F A 1 (n - A - 2) 1 0 u v w z = (P : ℝ) ∧
    F A 1 (n - A - 2) 1 1 u v w z = (Q : ℝ) ∧
    F A 1 (n - A - 2) 1 (a : ℝ) u v w z = (R : ℝ) ∧
    F A 1 (n - A - 2) 1 (b : ℝ) u v w z = (S : ℝ) ∧
    (T : ℝ) < F A 1 (n - A - 2) 1 (c : ℝ) u v w z) →
  (∃ (u v w z : ℝ), 0 < u ∧ u < v ∧ v < w ∧ w < z ∧
    F 1 B 1 (n - B - 2) 0 u v w z = (P : ℝ) ∧
    F 1 B 1 (n - B - 2) 1 u v w z = (Q : ℝ) ∧
    F 1 B 1 (n - B - 2) (a : ℝ) u v w z = (R : ℝ) ∧
    F 1 B 1 (n - B - 2) (b : ℝ) u v w z = (S : ℝ) ∧
    F 1 B 1 (n - B - 2) (c : ℝ) u v w z < (T : ℝ)) →
  let H : ℕ → Prop := fun (h : ℕ) =>
    ∃ (x y z w : ℝ), 0 < x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧
      F 1 h (n - h - 2) 1 0 x y z w = (P : ℝ) ∧
      F 1 h (n - h - 2) 1 1 x y z w = (Q : ℝ) ∧
      F 1 h (n - h - 2) 1 (a : ℝ) x y z w = (R : ℝ) ∧
      F 1 h (n - h - 2) 1 (b : ℝ) x y z w = (S : ℝ) ∧
      (T : ℝ) ≤ F 1 h (n - h - 2) 1 (c : ℝ) x y z w;
  let D : ℕ → Prop := fun (m : ℕ) =>
    m < A ∨ (A ≤ m ∧ m ≤ B ∧ H m);
  (∃ (m : ℕ), 1 ≤ m ∧ m ≤ n - 4 ∧ D m) ∧
  ∀ (m l : ℕ), 1 ≤ m → m ≤ l → l ≤ n - 4 → D l → D m

/-- A sufficient four-atom global trace-minimum criterion Proposed by Lattice I in run 2026-11-12T00-09-26-778Z-a4f7f853. -/
def Conway.Targets.u1QuarticLowerTrace : Prop :=
  ∀ (a : ℚ), 1 < a →
  ∀ (P Q R x z w : ℝ),
  0 < x → x ≤ z → z ≤ w →
  x * z * w ^ 2 = P →
  (1 + x) * (1 + z) * (1 + w) ^ 2 = Q →
  ((a : ℝ) + x) * ((a : ℝ) + z) * ((a : ℝ) + w) ^ 2 = R →
  z ^ 4 ≤ P →
  ∀ (t : Fin 4 → ℝ),
  t ∈ Conway.Shared.a25Fiber 4 (a : ℝ) P Q R →
  x + z + 2 * w ≤ Finset.sum Finset.univ t

/-- Rank-two exact-sign logarithmic residual estimate Proposed by Axiom I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.twoFiberLogResidual : Prop :=
  ∀ (N M : ℕ) (V : Fin N → Fin 2 → ℤ) (p q : Fin N → ℝ),
    1 ≤ M →
    (∀ j k, Int.natAbs (V j k) ≤ M) →
    (∃ i j, V i 0 * V j 1 - V i 1 * V j 0 ≠ 0) →
    (∀ j, 0 < p j ∧ 0 < q j) →
    (∃ a : Fin 2 → ℝ, ∀ j,
      (0 < p j - q j ↔ 0 < ∑ k : Fin 2, (V j k : ℝ) * a k) ∧
      (p j - q j < 0 ↔ (∑ k : Fin 2, (V j k : ℝ) * a k) < 0)) →
    (∑ j : Fin N, abs (Real.log (p j) - Real.log (q j))) ≤
      (4 : ℝ) * (M : ℝ) *
        max (abs (∑ j : Fin N, (V j 0 : ℝ) * (Real.log (p j) - Real.log (q j))))
            (abs (∑ j : Fin N, (V j 1 : ℝ) * (Real.log (p j) - Real.log (q j))))

/-- Quartic shunted-path objective in resistance coordinates Proposed by Kernel I in run 2026-11-13T01-09-21-489Z-1b272386. -/
noncomputable def Conway.Shared.fanQuarticObjective : (n : ℕ) → (Fin (n + 1) → ℝ) → (Fin n → ℝ) → (Fin (n + 2) → ℝ) → ℝ :=
  fun (n : ℕ) (r : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (u : Fin (n + 2) → ℝ) =>
    Finset.sum Finset.univ (fun (i : Fin (n + 1)) =>
      (u i.castSucc - u i.succ) ^ 4 / (r i) ^ 3) +
    Finset.sum Finset.univ (fun (i : Fin n) =>
      s i * (u i.castSucc.succ) ^ 4)

/-- Resistance-linear endpoint trial profile Proposed by Kernel I in run 2026-11-13T01-09-21-489Z-1b272386. -/
noncomputable def Conway.Shared.fanResistanceLinear : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ → ℝ → (Fin (n + 2) → ℝ) :=
  fun (n : ℕ) (r : Fin (n + 1) → ℝ) (b c : ℝ) (i : Fin (n + 2)) =>
    let total : ℝ := Finset.sum Finset.univ r
    let t : ℝ := (Finset.sum Finset.univ (fun (j : Fin (n + 1)) =>
      if j.val < i.val then r j else 0)) / total
    (1 - t) * b + t * c

/-- Imported rank-two basic feasible point contract Proposed by Axiom I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.rankTwoBasicFeasiblePoint : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → Fin 2 → ℤ) (b : ι → ℤ),
    (∃ i j, A i 0 * A j 1 - A i 1 * A j 0 ≠ 0) →
    (∃ x : Fin 2 → ℝ, ∀ i, (b i : ℝ) ≤ ∑ k : Fin 2, (A i k : ℝ) * x k) →
    ∃ (x : Fin 2 → ℝ) (i j : ι),
      (∀ l, (b l : ℝ) ≤ ∑ k : Fin 2, (A l k : ℝ) * x k) ∧
      A i 0 * A j 1 - A i 1 * A j 0 ≠ 0 ∧
      (∑ k : Fin 2, (A i k : ℝ) * x k) = (b i : ℝ) ∧
      (∑ k : Fin 2, (A j k : ℝ) * x k) = (b j : ℝ)

/-- Logarithmic transport bound for a positive logistic mixture Proposed by Axiom I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.positiveTwoCornerLogTransport : Prop :=
  ∀ (a b s t : ℝ), 0 ≤ a → 0 ≤ b → 0 < a + b →
    abs (Real.log ((a + b * Real.exp s) / (1 + Real.exp s)) -
         Real.log ((a + b * Real.exp t) / (1 + Real.exp t))) ≤ abs (s - t)

/-- Uniform sensitivity to logarithmic coefficients Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexCoefficientSensitivity : Prop :=
  ∀ (N d : ℕ) (h : Fin N → Fin d → ℝ) (B : ℝ),
    0 ≤ B →
    (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range h)) →
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun ι i k => Fin.cases (1 : ℝ) (fun r : Fin d => h (ι i) r) k
    (∃ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0) →
    (∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (d + 1),
        Finset.sum Finset.univ
          (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤ B) →
    ∀ (ell₀ ell₁ : Fin N → ℝ) (z₀ z₁ : Fin d → ℝ),
      (∀ k : Fin d,
        Finset.sum Finset.univ (fun j : Fin N =>
          h j k * Real.exp (ell₀ j +
            Finset.sum Finset.univ (fun l : Fin d => h j l * z₀ l))) = 0) →
      (∀ k : Fin d,
        Finset.sum Finset.univ (fun j : Fin N =>
          h j k * Real.exp (ell₁ j +
            Finset.sum Finset.univ (fun l : Fin d => h j l * z₁ l))) = 0) →
      ‖z₁ - z₀‖ ≤ B * ‖ell₁ - ell₀‖

/-- Finite unnormalized exponential zero-moment equation Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexZeroMoment : (N d : ℕ) → (Fin N → Fin d → ℝ) →
    (Fin N → ℝ) → (Fin d → ℝ) → Prop :=
  fun (N d : ℕ) (h : Fin N → Fin d → ℝ)
      (ell : Fin N → ℝ) (z : Fin d → ℝ) =>
    ∀ k : Fin d,
      Finset.sum Finset.univ (fun j : Fin N =>
        h j k * Real.exp (ell j +
          Finset.sum Finset.univ (fun l : Fin d => h j l * z l))) = 0

/-- Common inverse bound for nonsingular affine interpolation bases Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexAffineBasisBound : (N d : ℕ) → (Fin N → Fin d → ℝ) → ℝ → Prop :=
  fun (N d : ℕ) (h : Fin N → Fin d → ℝ) (B : ℝ) =>
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun ι i k => Fin.cases (1 : ℝ) (fun r : Fin d => h (ι i) r) k
    (∃ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0) ∧
      ∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
        ∀ k : Fin (d + 1),
          Finset.sum Finset.univ
            (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤ B

/-- Common denominators across convex recursion Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexCumulativeDenominator : Prop :=
  ∀ (t d S F : ℕ) (E : Fin t → ℕ) (a : Fin t → Fin d → ℤ),
    (∀ i : Fin t, 0 < E i) →
    (∀ i : Fin t, E i ≤ 2 ^ (20 * S ^ 2)) →
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (F + 20 * t * S ^ 2) ∧
      ∀ j : Fin d, ∃ n : ℤ,
        Finset.sum Finset.univ (fun i : Fin t =>
          (a i j : ℚ) / ((2 ^ F * E i : ℕ) : ℚ)) =
          (n : ℚ) / (D : ℚ)

/-- A22 reduced-master transport estimate with explicit residual contract Proposed by Axiom I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.fixedFiberReducedLipschitz : Prop :=
  ∀ (N k : ℕ) (V : Fin N → Fin k → ℝ) (v : Fin N → ℝ)
    (H C s t : ℝ) (p0 p1 q : Fin N → ℝ),
    0 ≤ H → 0 ≤ C →
    (∀ j, 0 < p0 j ∧ 0 < p1 j ∧ 0 < q j) →
    (∑ j : Fin N, abs (v j)) ≤ C →
    (∀ i : Fin k, (∑ j : Fin N, abs (V j i)) ≤ C) →
    (∀ i : Fin k,
      (∑ j : Fin N, V j i * (Real.log (p1 j) - Real.log (p0 j))) = 0) →
    (∀ j : Fin N,
      abs (Real.log (q j) - Real.log (p0 j)) ≤ abs (t - s)) →
    (∀ ε : ℝ, 0 ≤ ε →
      (∀ i : Fin k,
        abs (∑ j : Fin N,
          V j i * (Real.log (q j) - Real.log (p1 j))) ≤ ε) →
      (∑ j : Fin N, abs (Real.log (q j) - Real.log (p1 j))) ≤ H * ε) →
    abs (∑ j : Fin N,
      v j * (Real.log (p1 j) - Real.log (p0 j))) ≤
      C * (1 + H * C) * abs (t - s)

/-- Imported weighted affine interpolation bound Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexWeightedInterpolation : Prop :=
  ∀ (N d : ℕ) (h : Fin N → Fin d → ℝ) (B : ℝ),
    0 ≤ B →
    let X : Fin N → Fin (d + 1) → ℝ :=
      fun i k => Fin.cases (1 : ℝ) (fun r : Fin d => h i r) k
    let M : (Fin (d + 1) → Fin N) →
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun ι i k => X (ι i) k
    (∃ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0) →
    (∀ ι : Fin (d + 1) → Fin N, (M ι).det ≠ 0 →
      ∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun j : Fin (d + 1) => abs (((M ι)⁻¹) k j)) ≤ B) →
    ∀ (w y : Fin N → ℝ) (theta : Fin (d + 1) → ℝ),
      (∀ i : Fin N, 0 < w i) →
      (∀ k : Fin (d + 1), Finset.sum Finset.univ
        (fun i : Fin N => w i * X i k *
          (Finset.sum Finset.univ
            (fun l : Fin (d + 1) => X i l * theta l) - y i)) = 0) →
      ‖theta‖ ≤ B * ‖y‖

/-- Normal space determined by selected original feature rows Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
noncomputable def Conway.Shared.convexOriginalNormalSpace : (N d : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) →
    Finset (Fin N) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  fun (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
      (J : Finset (Fin N)) =>
    (Submodule.span ℝ (v '' (J : Set (Fin N)))).orthogonal

/-- Convex objective with separately stored rational logarithmic shifts Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
noncomputable def Conway.Shared.convexShiftedObjective : (N d : ℕ) → (Fin N → Fin d → ℚ) →
    (Fin N → ℚ) → (Fin N → ℚ) → (Fin d → ℝ) → ℝ :=
  fun (N d : ℕ) (h : Fin N → Fin d → ℚ)
      (lambda shift : Fin N → ℚ) (z : Fin d → ℝ) =>
    Real.log (Finset.sum Finset.univ (fun i : Fin N =>
      (lambda i : ℝ) * Real.exp ((shift i : ℝ) +
        Finset.sum Finset.univ (fun k : Fin d => (h i k : ℝ) * z k))))

/-- Accuracy interfaces for convex parameter recursion Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexRecursiveAccuracyEstimates : Prop :=
  (∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d)),
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Set.range h)) →
    ∃ p : Fin N → ℝ,
      (∀ i : Fin N, 0 < p i) ∧
      Finset.sum Finset.univ p = 1 ∧
      Finset.sum Finset.univ (fun i : Fin N => p i • h i) = 0) ∧
  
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
    Finset.sum Finset.univ (fun i : Fin N => abs (p z₀ i - p zstar i)) ≤ nu) ∧
  
  (∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (p q : Fin N → ℝ) (M nu : ℝ),
    0 ≤ M → 0 ≤ nu →
    (∀ i : Fin N, ‖h i‖ ≤ M) →
    Finset.sum Finset.univ (fun i : Fin N => q i • h i) = 0 →
    Finset.sum Finset.univ (fun i : Fin N => abs (p i - q i)) ≤ nu →
    ‖Finset.sum Finset.univ (fun i : Fin N => p i • h i)‖ ≤ M * nu) ∧
  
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
        2 * (N : ℝ) * tau) ∧
  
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
      ‖y‖ ≤ ‖mu‖ + omitted * D) ∧
  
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
        (fun k : Fin d => (h i k - h j k) * v k)) ≤ 4 * nu / tau) ∧
  
  (∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (H : Finset (Fin N)) (i₀ : Fin N),
    i₀ ∈ H →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      affineSpan ℝ (h '' (H : Set (Fin N))) →
    Submodule.span ℝ (h '' (H : Set (Fin N))) =
      Submodule.span ℝ
        ((fun i : Fin N => h i - h i₀) '' (H : Set (Fin N)))) ∧
  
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
    ‖tangent‖ ≤ 4 * R * nu / tau) ∧
  
  (∀ (N d : ℕ) (h : Fin N → Fin d → ℝ)
      (ell : Fin N → ℝ) (z : Fin d → ℝ) (I : Finset (Fin N)),
    (∀ i : Fin N, i ∉ I → h i = 0) →
    ((∀ k : Fin d, Finset.sum Finset.univ
      (fun i : Fin N => h i k * Real.exp (ell i +
        Finset.sum Finset.univ (fun l : Fin d => h i l * z l))) = 0) ↔
     (∀ k : Fin d, Finset.sum I
      (fun i : Fin N => h i k * Real.exp (ell i +
        Finset.sum Finset.univ (fun l : Fin d => h i l * z l))) = 0))) ∧
  
  (∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (p : Fin N → ℝ),
    0 < d →
    (∀ i : Fin N, 0 < p i) →
    Finset.sum Finset.univ p = 1 →
    Finset.sum Finset.univ (fun i : Fin N => p i • h i) = 0 →
    Submodule.span ℝ (Set.range h) = ⊤ →
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (h '' {i : Fin N | h i ≠ 0}))) ∧
  
  (∀ (N d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (h : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N)),
    (∀ i : Fin N, i ∈ H → h i ∈ V) →
    (∃ i : Fin N, i ∈ H ∧ h i ≠ 0) →
    Module.finrank ℝ
      ↥(V ⊓ (Submodule.span ℝ (h '' (H : Set (Fin N)))).orthogonal) <
      Module.finrank ℝ V) ∧
  
  (∀ (d : ℕ) (V T : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (x s : EuclideanSpace ℝ (Fin d)),
    x ∈ V.orthogonal →
    s ∈ T →
    x + s ∈ (V ⊓ T.orthogonal).orthogonal) ∧
  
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
      (1 + ‖K‖ * B * A) * ‖s₀ - s₁‖) ∧
  
  (∀ (d N : ℕ) (G e : ℝ),
    0 < d → 0 < N → 1 ≤ G → 0 ≤ e → e ≤ 1 →
    let tau : ℝ := 1 / (64 * (N : ℝ) * G ^ 2)
    let nu : ℝ := e * tau / (64 * (d : ℝ) * G ^ 2)
    0 < tau ∧ 2 * (N : ℝ) * tau < 1 ∧
      nu ≤ tau / 2 ∧
      G * nu + 2 * (N : ℝ) * tau * G < 1 / G ∧
      (1 + G) * 4 * G * nu / tau ≤ e / (8 * (d : ℝ))) ∧
  
  (∀ (T d : ℕ) (e : ℝ)
      (u : Fin (T + 1) → EuclideanSpace ℝ (Fin d)),
    0 < d → T ≤ d → 0 ≤ e →
    (∀ i : Fin T,
      ‖u i.succ - u i.castSucc‖ ≤ e / (8 * (d : ℝ))) →
    ‖u (Fin.last T) - u 0‖ ≤ e / 8)

/-- Universal two-interior quartic branch-deletion bound Proposed by Lattice I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.twoInteriorDeletionBound : Prop :=
  let z : (Fin 3 → Fin 2) → Fin 3 → Fin 2 → ℝ :=
    fun σ g b => if σ g = b then 1 else -1
  let other : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  ∀ (w : Fin 2 → Fin 3 → Fin 2 → ℝ) (lambda : ℝ)
    (p : (Fin 3 → Fin 2) → Fin 2 → ℝ)
    (r : (Fin 3 → Fin 2) → Fin 3 → Fin 2 → ℝ)
    (R : Fin 2 → ℝ),
    (∀ i g b, 0 ≤ w i g b) →
    0 ≤ lambda →
    (∀ σ i, -1 ≤ p σ i ∧ p σ i ≤ 1) →
    (∀ σ i,
      Finset.sum Finset.univ (fun g : Fin 3 =>
        Finset.sum Finset.univ (fun b : Fin 2 =>
          w i g b * (p σ i - z σ g b) ^ 3)) +
        lambda * (p σ i - p σ (other i)) ^ 3 = 0) →
    (∀ i, 0 ≤ R i) →
    (∀ i g, R i ≤
      Finset.sum Finset.univ (fun h : Fin 3 =>
        Finset.sum Finset.univ (fun b : Fin 2 =>
          if h = g then 0 else w i h b))) →
    (1 / (2 : ℝ) ^ 20) * Finset.sum Finset.univ R ≤
      (12 / 8 : ℝ) *
        Finset.sum Finset.univ (fun σ : Fin 3 → Fin 2 =>
          Finset.sum Finset.univ (fun j : Fin 3 =>
            Finset.sum Finset.univ (fun i : Fin 2 =>
              Finset.sum Finset.univ (fun g : Fin 3 =>
                Finset.sum Finset.univ (fun b : Fin 2 =>
                  w i g b * (p σ i - z σ g b) ^ 2 *
                    (r σ j i - (if g = j then 1 else 0)) ^ 2))) +
            lambda * (p σ 0 - p σ 1) ^ 2 *
              (r σ j 0 - r σ j 1) ^ 2))

/-- Original-input geometry and recursive binary bounds Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexOriginalInputBitBounds : Prop :=
  ((∀ (r q S : ℕ)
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
        (1 / (2 : ℝ) ^ (20 * S ^ 3)) ⊆ convexHull ℝ (Set.range h))) ∧
  
  ((∀ (S N d Q : ℕ) (a : Fin N → Fin d → ℤ) (b : Fin d → ℤ),
      1 ≤ S → 0 < Q → Q ≤ 2 ^ S →
      (∀ i k, (a i k).natAbs ≤ 2 ^ (2 * S)) →
      (∀ k, (b k).natAbs ≤ 2 ^ (2 * S)) →
      ∃ v : Fin N → Fin d → ℤ,
        (∀ i k, (v i k).natAbs ≤ 2 ^ (3 * S)) ∧
        ∀ i k, ((a i k : ℚ) / (Q : ℚ)) - ((b k : ℚ) / (Q : ℚ)) =
          (v i k : ℚ) / (Q : ℚ)) ∧
  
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
          Int.natAbs (n j) ≤ 2 ^ (F + 20 * t * S ^ 2 + 10 * t * B)) ∧
  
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
        Q * D ≤ 2 ^ (S + M)) ∧
  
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
      1 + ‖x + s‖ ≤ G ^ 10 * (1 + ‖x‖)) ∧
  
  (∀ (S p B d N q : ℕ),
      2 ≤ S → S ≤ B → 0 < d → d ≤ S →
      0 < N → N ≤ S → 0 < q → q ≤ d →
      let F : ℕ := 2 * p + 16 * B + 16 * S + 64
      let gamma : ℚ := 1 /
        ((2 : ℚ) ^ (2 * p + 25 + 8 * B) * (d : ℚ) ^ 2 * (N : ℚ) ^ 2)
      1 / (2 : ℚ) ^ F ≤ gamma / (16 * (q : ℚ) * ((2 : ℚ) ^ B + 1))) ∧
  
  (∀ (S p B d N : ℕ),
      2 ≤ S → S ≤ B → 0 < d → d ≤ S → 0 < N → N ≤ S →
      let gamma : ℚ := 1 /
        ((2 : ℚ) ^ (2 * p + 25 + 8 * B) * (d : ℚ) ^ 2 * (N : ℚ) ^ 2)
      let tau : ℚ := 1 / (64 * (N : ℚ) * ((2 : ℚ) ^ B) ^ 2)
      1 / (2 : ℚ) ^ (2 * p + 8 * B + 4 * S + 32) ≤ gamma / 2 ∧
        1 / (2 : ℚ) ^ (2 * B + S + 8) ≤ tau / 2) ∧
  
  (∀ (q F : ℕ) (z : Fin q → ℚ),
      ∃ n : Fin q → ℤ, ∀ i : Fin q,
        abs ((n i : ℚ) / (2 : ℚ) ^ F - z i) ≤ 1 / (2 : ℚ) ^ F ∧
        abs (n i : ℚ) ≤ (2 : ℚ) ^ F * (abs (z i) + 1)) ∧
  
  (∀ (H D : ℕ) (n : ℤ) (r : ℚ),
      0 < D → D ≤ 2 ^ H → n.natAbs ≤ 2 ^ H →
      r = (n : ℚ) / (D : ℚ) →
      Nat.log2 r.num.natAbs + 1 + (Nat.log2 r.den + 1) ≤ 2 * H + 2) ∧
  
  (∀ (S p : ℕ),
      2 ≤ S →
      let B : ℕ := 1000 * (S + 1) ^ 4
      let F : ℕ := 2 * p + 16 * B + 16 * S + 64
      let L : ℕ := 100 * (S + 1) ^ 4 *
        (F + (10 * S + 2) * B + 40 * (S + 1) ^ 3 + 10)
      L ≤ 10 ^ 9 * (S + p + 2) ^ 12) ∧
  
  (∀ (S p d L C k : ℕ) (cost : Fin d → ℕ),
      d ≤ S → L ≤ 10 ^ 9 * (S + p + 2) ^ 12 →
      (∀ i : Fin d, cost i ≤ C * (L + 1) ^ k) →
      Finset.sum Finset.univ cost ≤
        C * (S + p + 2) * (10 ^ 9 * (S + p + 2) ^ 12 + 1) ^ k) ∧
  
  (∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
        (r : Fin d → ℚ) (epsilon : ℝ),
      0 < d → 0 ≤ epsilon →
      (∀ i : Fin d, abs ((r i : ℝ) - x i) ≤ epsilon / (4 * (d : ℝ))) →
      ‖(WithLp.toLp 2 (fun i : Fin d => (r i : ℝ))) - x‖ ≤ epsilon / 4))

/-- Explicit self-delimiting binary rational codec Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexBinaryCodec : List ℕ → List ℤ → List ℚ → List Bool :=
  let encNat : ℕ → List Bool := fun n =>
      List.replicate (Nat.bits n).length true ++ false :: Nat.bits n
    let encInt : ℤ → List Bool := fun n => decide (n < 0) :: encNat n.natAbs
    let encRat : ℚ → List Bool := fun r => encInt r.num ++ encNat r.den
    fun header integers rationals =>
      encNat header.length ++ header.flatMap encNat ++
        encNat integers.length ++ integers.flatMap encInt ++
        encNat rationals.length ++ rationals.flatMap encRat

/-- Fixed-program binary stack-machine run semantics Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexBitRuns : (R : ℕ) →
      List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
        (Fin (R + 1) × ℕ × ℕ × ℕ))) →
      List Bool → List Bool → ℕ → Prop :=
  fun R program input output steps =>
      let step :
          ((ℕ × (Fin (R + 1) → List Bool)) ⊕ List Bool) →
          ((ℕ × (Fin (R + 1) → List Bool)) ⊕ List Bool) :=
        fun config => match config with
          | Sum.inr bits => Sum.inr bits
          | Sum.inl (pc, bank) =>
            match (program[pc]?).join with
            | none => Sum.inr (bank 0)
            | some (Sum.inl (i, bit, next)) =>
                Sum.inl (next, Function.update bank i (bit :: bank i))
            | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
                match bank i with
                | [] => Sum.inl (emptyTarget, bank)
                | false :: rest => Sum.inl (zeroTarget, Function.update bank i rest)
                | true :: rest => Sum.inl (oneTarget, Function.update bank i rest)
      step^[steps] (Sum.inl (0, fun i => if i = 0 then input else [])) = Sum.inr output

/-- Provable objective adapter and binary encoding estimates Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexObjectiveAnalyticEncoding : Prop :=
  (∀ (R : ℕ)
        (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
          (Fin (R + 1) × ℕ × ℕ × ℕ))))
        (input output : List Bool) (steps : ℕ),
      Conway.Shared.convexBitRuns R program input output steps → output.length ≤ input.length + steps) ∧
  
  (∀ (K H : ℕ) (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
      header.length ≤ K → integers.length ≤ K → rationals.length ≤ K →
      (∀ n : ℕ, n ∈ header → n ≤ 2 ^ H) →
      (∀ n : ℤ, n ∈ integers → n.natAbs ≤ 2 ^ H) →
      (∀ r : ℚ, r ∈ rationals → r.num.natAbs ≤ 2 ^ H ∧ r.den ≤ 2 ^ H) →
      (Conway.Shared.convexBinaryCodec header integers rationals).length ≤
        (3 * K + 3) * (4 * H + 10)) ∧
  
  (∀ (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
      rationals.length ≤ (Conway.Shared.convexBinaryCodec header integers rationals).length) ∧
  
  (∀ (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
      let L : ℕ := (Conway.Shared.convexBinaryCodec header integers rationals).length
      ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2 ^ L ∧
        ∀ r : ℚ, r ∈ rationals → ∃ a : ℤ,
          a.natAbs ≤ 2 ^ (2 * L) ∧ r = (a : ℚ) / (Q : ℚ)) ∧
  
  ((∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
        (ell : Fin N → ℝ) (L rho : ℝ),
      0 < N → 0 < rho →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rho ⊆
        convexHull ℝ (Set.range h) →
      (∀ i : Fin N, L ≤ ell i) →
      ∀ z : EuclideanSpace ℝ (Fin d),
        L + rho * ‖z‖ ≤ Real.log (Finset.sum Finset.univ
          (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z)))) ∧
  
  (∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
        (ell : Fin N → ℝ) (M : ℝ),
      0 < N → 0 ≤ M →
      (∀ i : Fin N, ‖h i‖ ≤ M) →
      ∀ z z' : EuclideanSpace ℝ (Fin d),
        abs (Real.log (Finset.sum Finset.univ
          (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z))) -
          Real.log (Finset.sum Finset.univ
          (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z')))) ≤
        M * ‖z - z'‖) ∧
  
  (∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
        (M R Fzero U : ℝ),
      0 ≤ M → 1 ≤ R → F 0 ≤ Fzero → Fzero + 2 ≤ U →
      (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
      ∀ (z : EuclideanSpace ℝ (Fin q)) (t : ℝ),
        ‖z‖ ≤ 1 / (2 * (M + 1)) →
        abs (t - (U - 1)) ≤ 1 / (2 * (M + 1)) →
        (∀ i : Fin q, abs (z i) ≤ 2 * R) ∧ F z ≤ t ∧ t ≤ U) ∧
  
  (∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
        (M R Fzero : ℝ),
      0 ≤ M → 0 ≤ R → F 0 ≤ Fzero →
      (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
      ∀ z : EuclideanSpace ℝ (Fin q),
        (∀ i : Fin q, abs (z i) ≤ 2 * R) →
        F z ≤ Fzero + 2 * (q : ℝ) * M * R) ∧
  
  (∀ (q : ℕ) (x y center g approximate : EuclideanSpace ℝ (Fin q))
        (Fx Fy t ty eta R : ℝ),
      0 < eta → 0 < R →
      ‖x - center‖ ≤ R → ‖y - center‖ ≤ R →
      ‖approximate - g‖ ≤ eta / (16 * R) →
      t + 3 * eta / 16 ≤ Fx →
      Fx + inner ℝ g (y - x) ≤ Fy → Fy ≤ ty →
      inner ℝ approximate (y - x) - (ty - t) ≤ -(eta / 16)) ∧
  
  (∀ (Fx approximate t U eta : ℝ),
      0 ≤ eta → abs (approximate - Fx) ≤ eta / 16 →
      approximate ≤ t + eta / 4 → t ≤ U → Fx ≤ U →
      ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + 5 * eta / 16 ∧ Fx ≤ t' ∧ t' ≤ U) ∧
  
  (∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
        (M gamma delta fstar t tE : ℝ)
        (z zE zround : EuclideanSpace ℝ (Fin q)),
      0 ≤ M → 0 < gamma → 0 ≤ delta →
      delta ≤ gamma / (16 * ((q : ℝ) + 1) * (M + 1)) →
      (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
      F zE ≤ tE → ‖z - zE‖ ≤ delta → abs (t - tE) ≤ delta →
      t ≤ fstar + delta →
      ‖zround - z‖ ≤ gamma / (16 * (M + 1)) →
      F zround ≤ fstar + gamma) ∧
  
  (∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
        (L Fzero rho epsilon : ℝ) (z : EuclideanSpace ℝ (Fin q)),
      0 < rho → 0 ≤ epsilon → F 0 ≤ Fzero →
      (∀ y : EuclideanSpace ℝ (Fin q), L + rho * ‖y‖ ≤ F y) →
      F z ≤ F 0 + epsilon →
      ‖z‖ ≤ (Fzero - L + epsilon) / rho) ∧
  
  (∀ (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
        (ell : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) (A L : ℝ),
      0 ≤ A → 0 ≤ L →
      (∀ i : Fin N, ‖v i‖ ≤ A) →
      (∀ i : Fin N, abs (ell i) ≤ L) →
      ∀ i j : Fin N,
        (ell i + inner ℝ (v i) x) - (ell j + inner ℝ (v j) x) ≤
          2 * L + 2 * A * ‖x‖))

/-- A25 shifted-objective approximation adapter Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexShiftedObjectiveApproximation : Prop :=
  ∃ (R C k : ℕ)
        (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
          (Fin (R + 1) × ℕ × ℕ × ℕ)))),
      ∀ (N d p : ℕ) (h : Fin N → Fin d → ℚ)
          (lambda shift : Fin N → ℚ),
        0 < N → (∀ i : Fin N, 0 < lambda i) →
        (0 : Fin d → ℝ) ∈ interior (convexHull ℝ
          (Set.range (fun i : Fin N => fun j : Fin d => (h i j : ℝ)))) →
        let input : List Bool := Conway.Shared.convexBinaryCodec [N, d, p] []
          ((List.finRange N).flatMap (fun i => (List.finRange d).map (h i)) ++
            List.ofFn lambda ++ List.ofFn shift)
        let F : (Fin d → ℝ) → ℝ := fun z => Real.log
          (Finset.sum Finset.univ (fun i : Fin N =>
            (lambda i : ℝ) * Real.exp ((shift i : ℝ) +
              Finset.sum Finset.univ (fun j : Fin d => (h i j : ℝ) * z j))))
        ∃ (z : Fin d → ℚ) (steps : ℕ),
          Conway.Shared.convexBitRuns R program input
            (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn z)) steps ∧
          steps ≤ C * (input.length + p + 1) ^ k ∧
          ∀ y : Fin d → ℝ, F (fun j : Fin d => (z j : ℝ)) ≤ F y + 1 / (2 : ℝ) ^ p

/-- Imported polynomial-bit exact rational matrix inversion Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBitMatrixInverse : Prop :=
  ∃ (R C k : ℕ)
        (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
          (Fin (R + 1) × ℕ × ℕ × ℕ)))),
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
        let input : List Bool := Conway.Shared.convexBinaryCodec [n] []
          ((List.finRange n).flatMap (fun i => (List.finRange n).map (A i)))
        ∃ (B : Matrix (Fin n) (Fin n) ℚ) (steps : ℕ),
          Conway.Shared.convexBitRuns R program input
            (Conway.Shared.convexBinaryCodec [if A.det = 0 then 0 else 1, n] []
              ((List.finRange n).flatMap (fun i => (List.finRange n).map (B i)))) steps ∧
          steps ≤ C * (input.length + 1) ^ k ∧ B = A⁻¹

/-- Imported polynomial-bit logarithmic exponential-family evaluation Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBitEvaluation : Prop :=
  ∃ (R C k : ℕ)
        (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
          (Fin (R + 1) × ℕ × ℕ × ℕ)))),
      ∀ (N d p : ℕ) (h : Fin N → Fin d → ℚ)
          (lambda shift : Fin N → ℚ) (z : Fin d → ℚ),
        0 < N → (∀ i : Fin N, 0 < lambda i) →
        let input : List Bool := Conway.Shared.convexBinaryCodec [N, d, p] []
          ((List.finRange N).flatMap (fun i => (List.finRange d).map (h i)) ++
            List.ofFn lambda ++ List.ofFn shift ++ List.ofFn z)
        let score : Fin N → ℝ := fun i => (shift i : ℝ) +
          Finset.sum Finset.univ (fun j : Fin d => (h i j : ℝ) * (z j : ℝ))
        let mass : ℝ := Finset.sum Finset.univ
          (fun i : Fin N => (lambda i : ℝ) * Real.exp (score i))
        ∃ (value : ℚ) (gradient : Fin d → ℚ)
            (probability : Fin N → ℚ) (steps : ℕ),
          Conway.Shared.convexBitRuns R program input
            (Conway.Shared.convexBinaryCodec [d + 1, N] []
              (value :: (List.ofFn gradient ++ List.ofFn probability))) steps ∧
          steps ≤ C * (input.length + p + 1) ^ k ∧
          abs ((value : ℝ) - Real.log mass) ≤ 1 / (2 : ℝ) ^ p ∧
          (∀ j : Fin d, abs ((gradient j : ℝ) -
            (Finset.sum Finset.univ (fun i : Fin N =>
              (lambda i : ℝ) * Real.exp (score i) * (h i j : ℝ))) / mass) ≤
                1 / (2 : ℝ) ^ p) ∧
          ∀ i : Fin N, abs ((probability i : ℝ) -
            (lambda i : ℝ) * Real.exp (score i) / mass) ≤ 1 / (2 : ℝ) ^ p

/-- Recursive endpoint accuracy and projected-increment encoding Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexStageAssemblyEstimates : Prop :=
  (∀ (T d : ℕ) (epsilon : ℝ)
      (root : Fin (T + 1) → EuclideanSpace ℝ (Fin d))
      (increment : Fin T → EuclideanSpace ℝ (Fin d))
      (terminal : EuclideanSpace ℝ (Fin d)),
    0 < d → T ≤ d → 0 ≤ epsilon →
    (∀ i : Fin T,
      ‖root i.castSucc - (increment i + root i.succ)‖ ≤
        epsilon / (8 * (d : ℝ))) →
    ‖terminal - root (Fin.last T)‖ ≤ epsilon / (8 * (d : ℝ)) →
    ‖(Finset.sum Finset.univ increment + terminal) - root 0‖ ≤ epsilon / 4) ∧
  
  (∀ (S d q F Dk D₀ D₁ : ℕ)
      (k : Fin d → Fin q → ℤ)
      (p₀ p₁ : Matrix (Fin d) (Fin d) ℤ) (z : Fin q → ℤ),
    2 ≤ S → d ≤ S → q ≤ S →
    0 < Dk → 0 < D₀ → 0 < D₁ →
    Dk ≤ 2 ^ (4 * S ^ 2) → D₀ ≤ 2 ^ (8 * S ^ 2) → D₁ ≤ 2 ^ (8 * S ^ 2) →
    let increment : Fin d → ℚ := fun i =>
      Finset.sum Finset.univ (fun j : Fin d =>
        (((p₀ i j : ℚ) / (D₀ : ℚ)) - ((p₁ i j : ℚ) / (D₁ : ℚ))) *
          Finset.sum Finset.univ (fun l : Fin q =>
            ((k j l : ℚ) / (Dk : ℚ)) * ((z l : ℚ) / (2 : ℚ) ^ F)))
    ∃ (E : ℕ) (n : Fin d → ℤ),
      0 < E ∧ E ≤ 2 ^ (20 * S ^ 2) ∧
      ∀ i : Fin d, increment i = (n i : ℚ) / ((2 ^ F * E : ℕ) : ℚ)) ∧
  
  (∀ S : ℕ, 2 ≤ S →
    1000 * S ^ 3 + 100 * S ^ 2 + 10 * S + 10 ≤ 1000 * (S + 1) ^ 4)

/-- Sequential composition in the shared binary stack machine Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBitProgramComposition : Prop :=
  ∀ (R₁ R₂ : ℕ)
      (P₁ : List (Option ((Fin (R₁ + 1) × Bool × ℕ) ⊕
        (Fin (R₁ + 1) × ℕ × ℕ × ℕ))))
      (P₂ : List (Option ((Fin (R₂ + 1) × Bool × ℕ) ⊕
        (Fin (R₂ + 1) × ℕ × ℕ × ℕ)))),
    ∃ P : List (Option ((Fin (R₁ + R₂ + 2) × Bool × ℕ) ⊕
        (Fin (R₁ + R₂ + 2) × ℕ × ℕ × ℕ))),
      P.length ≤ P₁.length + P₂.length + 1 ∧
      ∀ (input middle output : List Bool) (s₁ s₂ : ℕ),
        Conway.Shared.convexBitRuns R₁ P₁ input middle s₁ →
        Conway.Shared.convexBitRuns R₂ P₂ middle output s₂ →
        Conway.Shared.convexBitRuns (R₁ + R₂ + 1) P input output (s₁ + s₂)

/-- Imported polynomial-bit exact rational max-affine optimization Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBitMaxAffineOptimization : Prop :=
  ∃ (R C k : ℕ)
      (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
        (Fin (R + 1) × ℕ × ℕ × ℕ)))),
    ∀ (N d : ℕ) (h : Fin N → Fin d → ℚ) (beta : Fin N → ℚ),
      0 < N →
      (0 : Fin d → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i : Fin N => fun j : Fin d => (h i j : ℝ)))) →
      let input : List Bool := Conway.Shared.convexBinaryCodec [N, d] []
        ((List.finRange N).flatMap (fun i => (List.finRange d).map (h i)) ++ List.ofFn beta)
      ∃ (z : Fin d → ℚ) (t : ℚ) (steps : ℕ),
        Conway.Shared.convexBitRuns R program input
          (Conway.Shared.convexBinaryCodec [d] [] (t :: List.ofFn z)) steps ∧
        steps ≤ C * (input.length + 1) ^ k ∧
        (∀ i : Fin N, beta i + Finset.sum Finset.univ
          (fun j : Fin d => h i j * z j) ≤ t) ∧
        ∀ y : Fin d → ℝ, ∃ i : Fin N,
          (t : ℝ) ≤ (beta i : ℝ) + Finset.sum Finset.univ
            (fun j : Fin d => (h i j : ℝ) * y j)

/-- Imported polynomial-bit rational-coefficient objective approximation Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBitRationalObjective : Prop :=
  ∃ (R C k : ℕ)
      (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
        (Fin (R + 1) × ℕ × ℕ × ℕ)))),
    ∀ (N d p : ℕ) (h : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ),
      0 < N → (∀ i : Fin N, 0 < lambda i) →
      (0 : Fin d → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i : Fin N => fun j : Fin d => (h i j : ℝ)))) →
      let input : List Bool := Conway.Shared.convexBinaryCodec [N, d, p] []
        ((List.finRange N).flatMap (fun i => (List.finRange d).map (h i)) ++ List.ofFn lambda)
      let F : (Fin d → ℝ) → ℝ := fun z => Real.log
        (Finset.sum Finset.univ (fun i : Fin N => (lambda i : ℝ) *
          Real.exp (Finset.sum Finset.univ (fun j : Fin d => (h i j : ℝ) * z j))))
      ∃ (z : Fin d → ℚ) (steps : ℕ),
        Conway.Shared.convexBitRuns R program input
          (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn z)) steps ∧
        steps ≤ C * (input.length + p + 1) ^ k ∧
        ∀ y : Fin d → ℝ, F (fun j : Fin d => (z j : ℝ)) ≤ F y + 1 / (2 : ℝ) ^ p

/-- Transition already used by the shared binary stack run relation Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexBitTransition : (R : ℕ) →
    List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
      (Fin (R + 1) × ℕ × ℕ × ℕ))) →
    ((ℕ × (Fin (R + 1) → List Bool)) ⊕ List Bool) →
    ((ℕ × (Fin (R + 1) → List Bool)) ⊕ List Bool) :=
  fun R program config => match config with
    | Sum.inr bits => Sum.inr bits
    | Sum.inl (pc, bank) =>
      match (program[pc]?).join with
      | none => Sum.inr (bank 0)
      | some (Sum.inl (i, bit, next)) =>
        Sum.inl (next, Function.update bank i (bit :: bank i))
      | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
        match bank i with
        | [] => Sum.inl (emptyTarget, bank)
        | false :: rest => Sum.inl (zeroTarget, Function.update bank i rest)
        | true :: rest => Sum.inl (oneTarget, Function.update bank i rest)

/-- Computed convex heavy-stage accuracy and dimension decrease Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexComputedHeavyStage : Prop :=
  (∀ (N d S D p : ℕ) (a : Fin N → Fin d → ℤ)
      (h : Fin N → EuclideanSpace ℝ (Fin d)) (ell : Fin N → ℝ)
      (raw rounded : Fin d → ℚ) (zstar : EuclideanSpace ℝ (Fin d))
      (approximate : Fin N → ℚ),
    2 ≤ S → 0 < N → N ≤ S → 0 < d → d ≤ S →
    0 < D → D ≤ 2 ^ (6 * S ^ 2) →
    (∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2)) →
    (∀ i k, h i k = (a i k : ℝ) / (D : ℝ)) →
    (∀ i, h i ≠ 0) →
    let B : ℕ := 1000 * (S + 1) ^ 4
    let G : ℝ := (2 : ℝ) ^ B
    let e : ℝ := 1 / (2 : ℝ) ^ p
    let tau : ℝ := 1 / (64 * (N : ℝ) * G ^ 2)
    let nu : ℝ := e * tau / (64 * (d : ℝ) * G ^ 2)
    let F : ℕ := 2 * p + 16 * B + 16 * S + 64
    let pOBJ : ℕ := 2 * p + 8 * B + 4 * S + 32
    let pEVAL : ℕ := 2 * B + S + 8
    let zraw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (raw k : ℝ))
    let z0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (rounded k : ℝ))
    let score : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => ell i + inner ℝ (h i) z
    let Z : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => Finset.sum Finset.univ (fun i => Real.exp (score z i))
    let prob : EuclideanSpace ℝ (Fin d) → Fin N → ℝ :=
      fun z i => Real.exp (score z i) / Z z
    let H : Finset (Fin N) := Finset.univ.filter
      (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (h '' (H : Set (Fin N)))
    Finset.sum Finset.univ (fun i => Real.exp (score zstar i) • h i) = 0 →
    Real.log (Z zraw) - Real.log (Z zstar) ≤ 1 / (2 : ℝ) ^ pOBJ →
    ‖z0 - zraw‖ ≤ (d : ℝ) / (2 : ℝ) ^ F →
    (∀ i, abs ((approximate i : ℝ) - prob z0 i) ≤ 1 / (2 : ℝ) ^ pEVAL) →
    Real.log (Z z0) - Real.log (Z zstar) ≤ nu ^ 2 / 2 ∧
    H.Nonempty ∧
    (∀ i ∈ H, tau ≤ prob z0 i) ∧
    Finset.sum Finset.univ (fun i => if i ∈ H then 0 else prob z0 i) ≤
      2 * (N : ℝ) * tau ∧
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (h '' (H : Set (Fin N))) ∧
    (∀ i ∈ H, ∀ j ∈ H,
      abs (inner ℝ (h i - h j) (z0 - zstar)) ≤ 4 * nu / tau) ∧
    ‖T.starProjection (z0 - zstar)‖ ≤
      4 * (2 : ℝ) ^ (40 * S ^ 3) * nu / tau ∧
    Module.finrank ℝ T.orthogonal < d)

/-- Parent moment equation and computed child-root transport Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexNormalRootTransition : Prop :=
  (∀ (N d q : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
      (K : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (h : Fin N → Fin q → ℝ) (ell : Fin N → ℝ)
      (parent ideal computed : EuclideanSpace ℝ (Fin d))
      (idealNormal child : Fin q → ℝ) (A B : ℝ),
    0 ≤ A → 0 ≤ B →
    (∀ i, ‖v i‖ ≤ A) →
    (∀ i k, h i k = inner ℝ (v i) (K (Pi.single k (1 : ℝ)))) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range h)) →
    Conway.Shared.convexAffineBasisBound N q h B →
    parent = ideal + K idealNormal →
    Finset.sum Finset.univ
      (fun i => Real.exp (ell i + inner ℝ (v i) parent) • v i) = 0 →
    let I : Finset (Fin N) := Finset.univ.filter (fun i => h i ≠ 0)
    (∀ k, Finset.sum I (fun i => h i k * Real.exp
      (ell i + inner ℝ (v i) computed +
        Finset.sum Finset.univ (fun l => h i l * child l))) = 0) →
    (∀ k, Finset.sum Finset.univ (fun i => h i k * Real.exp
      (ell i + inner ℝ (v i) ideal +
        Finset.sum Finset.univ (fun l => h i l * idealNormal l))) = 0) ∧
    (∀ k, Finset.sum Finset.univ (fun i => h i k * Real.exp
      (ell i + inner ℝ (v i) computed +
        Finset.sum Finset.univ (fun l => h i l * child l))) = 0) ∧
    ‖parent - (computed + K child)‖ ≤
      (1 + ‖K‖ * B * A) * ‖ideal - computed‖)

/-- Original-row rational normal chart and projector Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexCanonicalNormalChart : (N d q : ℕ) → (Fin N → Fin d → ℚ) → Finset (Fin N) →
    Matrix (Fin d) (Fin q) ℚ → Matrix (Fin d) (Fin d) ℚ → Prop :=
  fun (N d q : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
      (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ) =>
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
    ∃ (r : ℕ) (rows : Fin r → Fin N) (pivot : Fin r → Fin d)
        (free : Fin q → Fin d),
      r + q = d ∧ Function.Injective rows ∧
      (∀ i, rows i ∈ J) ∧
      Submodule.span ℝ (Set.range (fun i => vReal (rows i))) =
        Submodule.span ℝ (vReal '' (J : Set (Fin N))) ∧
      Function.Injective pivot ∧ Function.Injective free ∧
      Disjoint (Set.range pivot) (Set.range free) ∧
      Set.range pivot ∪ Set.range free = Set.univ ∧
      let A : Matrix (Fin r) (Fin d) ℚ := fun i k => v (rows i) k
      let C : Matrix (Fin r) (Fin r) ℚ := fun i j => v (rows i) (pivot j)
      let F : Matrix (Fin r) (Fin q) ℚ := fun i j => v (rows i) (free j)
      C.det ≠ 0 ∧
      (∀ i k, K (pivot i) k = -(C⁻¹ * F) i k) ∧
      (∀ i k, K (free i) k = if i = k then 1 else 0) ∧
      P = 1 - A.transpose * (A * A.transpose)⁻¹ * A

/-- Rational convex recursion stage with fixed response functions Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexRecursiveStage : (N d S p : ℕ) → (Fin N → Fin d → ℚ) → (Fin N → ℚ) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) →
      (Fin n → ℚ) → (Fin q → ℚ)) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) →
      (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)) →
    (Finset (Fin N) × (Fin d → ℚ)) →
    List (List Bool) →
    Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ) → Prop :=
  fun (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
      (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
      (state : Finset (Fin N) × (Fin d → ℚ))
      (queries : List (List Bool))
      (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ)) =>
    let J := state.1
    let x := state.2
    let B : ℕ := 1000 * (S + 1) ^ 4
    let G : ℝ := (2 : ℝ) ^ B
    let pStage : ℕ := p + S + 3
    let Fgrid : ℕ := 2 * pStage + 16 * B + 16 * S + 64
    let pOBJ : ℕ := 2 * pStage + 8 * B + 4 * S + 32
    let pEVAL : ℕ := 2 * B + S + 8
    ∃ (q : ℕ) (K : Matrix (Fin d) (Fin q) ℚ)
        (P : Matrix (Fin d) (Fin d) ℚ),
      Conway.Shared.convexCanonicalNormalChart N d q v J K P ∧
      ((q = 0 ∧ queries = [] ∧ result = Sum.inr x) ∨
        (0 < q ∧ ∃ (n : ℕ) (active : Fin n → Fin N)
            (raw rounded : Fin q → ℚ) (gridNumerator : Fin q → ℤ)
            (approximate : Fin n → ℚ),
          0 < n ∧ Function.Injective active ∧
          (∀ i : Fin N,
            (∃ j : Fin n, active j = i) ↔
              (fun k : Fin q => Finset.sum Finset.univ
                (fun l : Fin d => v i l * K l k)) ≠ 0) ∧
          let h : Fin n → Fin q → ℚ := fun i k =>
            Finset.sum Finset.univ (fun l => v (active i) l * K l k)
          let shift : Fin n → ℚ := fun i =>
            Finset.sum Finset.univ (fun l => v (active i) l * x l)
          let objective := Conway.Shared.convexShiftedObjective n q h
            (fun i => lambda (active i)) shift
          let rawReal : Fin q → ℝ := fun k => (raw k : ℝ)
          let roundedReal : Fin q → ℝ := fun k => (rounded k : ℝ)
          let tau : ℝ := 1 / (64 * (n : ℝ) * G ^ 2)
          let mass : ℝ := Finset.sum Finset.univ (fun i =>
            (lambda (active i) : ℝ) * Real.exp ((shift i : ℝ) +
              Finset.sum Finset.univ (fun k => (h i k : ℝ) * roundedReal k)))
          let probability : Fin n → ℝ := fun i =>
            (lambda (active i) : ℝ) * Real.exp ((shift i : ℝ) +
              Finset.sum Finset.univ (fun k => (h i k : ℝ) * roundedReal k)) / mass
          let H : Finset (Fin n) := Finset.univ.filter
            (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
          let nextJ : Finset (Fin N) := J ∪ H.image active
          let hReal : Fin n → EuclideanSpace ℝ (Fin q) :=
            fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
          let u : Fin d → ℚ := fun i =>
            Finset.sum Finset.univ (fun k => K i k * rounded k)
          raw = objectiveOracle n q pOBJ h (fun i => lambda (active i)) shift ∧
          approximate = probabilityOracle n q pEVAL h (fun i => lambda (active i))
            shift rounded ∧
          queries = [
            Conway.Shared.convexBinaryCodec [n, q, pOBJ] []
              ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
                List.ofFn (fun i => lambda (active i)) ++ List.ofFn shift),
            Conway.Shared.convexBinaryCodec [n, q, pEVAL] []
              ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
                List.ofFn (fun i => lambda (active i)) ++ List.ofFn shift ++
                  List.ofFn rounded)] ∧
          (∀ z : Fin q → ℝ,
            objective rawReal ≤ objective z + 1 / (2 : ℝ) ^ pOBJ) ∧
          (∀ k, rounded k = (gridNumerator k : ℚ) / (2 : ℚ) ^ Fgrid) ∧
          (∀ k, abs (rounded k - raw k) ≤ 1 / (2 : ℚ) ^ Fgrid) ∧
          (∀ i, abs ((approximate i : ℝ) - probability i) ≤
            1 / (2 : ℝ) ^ pEVAL) ∧
          ((affineSpan ℝ (hReal '' (H : Set (Fin n))) = ⊤ ∧
              result = Sum.inr (fun i => x i + u i)) ∨
            (affineSpan ℝ (hReal '' (H : Set (Fin n))) ≠ ⊤ ∧
              ∃ (q' : ℕ) (K' : Matrix (Fin d) (Fin q') ℚ)
                  (P' : Matrix (Fin d) (Fin d) ℚ),
                Conway.Shared.convexCanonicalNormalChart N d q' v nextJ K' P' ∧
                result = Sum.inl (nextJ, fun i => x i +
                  Finset.sum Finset.univ (fun j => (P i j - P' i j) * u j))))))

/-- Reached convex recursion: termination, accuracy and retained sizes Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexRecursiveTraceAccuracyAndSize : Prop :=
  ∃ C k : ℕ, 0 < C ∧
    ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ)
        (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
        (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
          (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
        (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
          (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)),
      2 ≤ S → 0 < N → N ≤ S → d ≤ S →
      0 < Q → Q ≤ 2 ^ S →
      (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
      (∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) →
      (∀ i, 0 < lambda i) →
      (∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S) →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
        (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
      (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
          (weights shift : Fin n → ℚ),
        0 < n → (∀ i, 0 < weights i) →
        (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
          (Set.range (fun i j => (h i j : ℝ)))) →
        ∀ z : Fin q → ℝ,
          Conway.Shared.convexShiftedObjective n q h weights shift
            (fun j => (objectiveOracle n q precision h weights shift j : ℝ)) ≤
          Conway.Shared.convexShiftedObjective n q h weights shift z +
            1 / (2 : ℝ) ^ precision) →
      (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
          (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
        0 < n → (∀ i, 0 < weights i) →
        let terms : Fin n → ℝ := fun i => (weights i : ℝ) * Real.exp
          ((shift i : ℝ) + Finset.sum Finset.univ (fun j => (h i j : ℝ) * (z j : ℝ)))
        ∀ i, abs ((probabilityOracle n q precision h weights shift z i : ℝ) -
          terms i / Finset.sum Finset.univ terms) ≤ 1 / (2 : ℝ) ^ precision) →
      let Step := Conway.Shared.convexRecursiveStage N d S p v lambda
        objectiveOracle probabilityOracle
      let bound : ℕ := C * (S + p + 2) ^ k
      let stateWord : (Finset (Fin N) × (Fin d → ℚ)) → List Bool := fun state =>
        Conway.Shared.convexBinaryCodec
          ([N, d, p] ++ state.1.toList.map (fun i => i.val)) []
          ((List.finRange N).flatMap (fun i => (List.finRange d).map (v i)) ++
            List.ofFn lambda ++ List.ofFn state.2)
      (∃ (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
          (queries : Fin T → List (List Bool)) (terminalQueries : List (List Bool))
          (terminal : Fin d → ℚ),
        states 0 = (∅, 0) ∧
        (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) ∧
        Step (states (Fin.last T)) terminalQueries (Sum.inr terminal)) ∧
      (∀ (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
          (queries : Fin T → List (List Bool)) (terminalQueries : List (List Bool))
          (terminal : Fin d → ℚ),
        states 0 = (∅, 0) →
        (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) →
        Step (states (Fin.last T)) terminalQueries (Sum.inr terminal) →
        T ≤ d ∧
        (∀ i, (stateWord (states i)).length ≤ bound) ∧
        (∀ i, (queries i).length = 2 ∧ ∀ word ∈ queries i, word.length ≤ bound) ∧
        terminalQueries.length ≤ 2 ∧
        (∀ word ∈ terminalQueries, word.length ≤ bound) ∧
        (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ bound ∧
        ∀ root : EuclideanSpace ℝ (Fin d),
          Finset.sum Finset.univ (fun i => ((lambda i : ℝ) * Real.exp
            (Finset.sum Finset.univ (fun j => (v i j : ℝ) * root j))) •
              WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0 →
          ‖WithLp.toLp 2 (fun j => (terminal j : ℝ)) - root‖ ≤
            1 / (4 * (2 : ℝ) ^ p))

/-- Every reached convex prefix: domain, state and progress Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexRecursivePrefixInvariants : Prop :=
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ)
      (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
      (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)),
    2 ≤ S → 0 < N → N ≤ S → d ≤ S →
    0 < Q → Q ≤ 2 ^ S →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) →
    (∀ i, 0 < lambda i) →
    (∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => (objectiveOracle n q precision h weights shift j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z +
          1 / (2 : ℝ) ^ precision) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let terms : Fin n → ℝ := fun i => (weights i : ℝ) * Real.exp
        ((shift i : ℝ) + Finset.sum Finset.univ (fun j => (h i j : ℝ) * (z j : ℝ)))
      ∀ i, abs ((probabilityOracle n q precision h weights shift z i : ℝ) -
        terms i / Finset.sum Finset.univ terms) ≤ 1 / (2 : ℝ) ^ precision) →
    let Step := Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))
    let V : (Finset (Fin N) × (Fin d → ℚ)) →
        Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun state =>
      Conway.Shared.convexOriginalNormalSpace N d vReal state.1
    let stateVector : (Finset (Fin N) × (Fin d → ℚ)) →
        EuclideanSpace ℝ (Fin d) := fun state =>
      WithLp.toLp 2 (fun j => (state.2 j : ℝ))
    ∀ (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
        (queries : Fin T → List (List Bool)),
      states 0 = (∅, 0) →
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) →
      T ≤ d ∧
      (∀ i, stateVector (states i) ∈ (V (states i)).orthogonal) ∧
      (∀ i, Module.finrank ℝ ↥(V (states i)) + i.val ≤ d) ∧
      (∀ i : Fin T, Module.finrank ℝ ↥(V (states i.succ)) <
        Module.finrank ℝ ↥(V (states i.castSucc))) ∧
      (∀ i, ∃ (nextQueries : List (List Bool))
          (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ)),
        Step (states i) nextQueries result) ∧
      (∀ (i : Fin (T + 1)) (q : ℕ) (K : Matrix (Fin d) (Fin q) ℚ)
          (P : Matrix (Fin d) (Fin d) ℚ),
        Conway.Shared.convexCanonicalNormalChart N d q v (states i).1 K P →
        0 < q →
        let hReal : Fin N → EuclideanSpace ℝ (Fin q) := fun j =>
          WithLp.toLp 2 (fun k => ((Finset.sum Finset.univ
            (fun l => v j l * K l k) : ℚ) : ℝ))
        (∃ j, hReal j ≠ 0) ∧
        (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
          (hReal '' {j : Fin N | hReal j ≠ 0})))

/-- Greedy rational basis scan and its candidate tests Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexGreedyRationalBasisData : (N d : ℕ) → (Fin N → Fin d → ℚ) → List (Fin N) →
    ((m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool) →
    List (Fin N) × List (List (Fin N)) :=
  fun (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
      (nonsingular : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool) =>
    source.foldl
      (fun (state : List (Fin N) × List (List (Fin N))) row =>
        let candidate : List (Fin N) := state.1 ++ [row]
        let gram : Matrix (Fin candidate.length) (Fin candidate.length) ℚ :=
          fun i j => Finset.sum Finset.univ
            (fun k => v (candidate.get i) k * v (candidate.get j) k)
        (if nonsingular candidate.length gram then candidate else state.1,
          state.2 ++ [candidate]))
      ([], [])

/-- Computed rational basis selection and candidate rank bounds Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexGreedyRationalBasisCorrect : Prop :=
  ∀ (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
      (nonsingular : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool),
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      nonsingular m A = true ↔ A.det ≠ 0) →
    let result := Conway.Shared.convexGreedyRationalBasisData N d v source nonsingular
    let original : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
    result.1.Sublist source ∧
    LinearIndependent ℝ (fun i : Fin result.1.length => original (result.1.get i)) ∧
    Submodule.span ℝ (original '' {i : Fin N | i ∈ result.1}) =
      Submodule.span ℝ (original '' {i : Fin N | i ∈ source}) ∧
    result.1.length ≤ d ∧
    result.2.length = source.length ∧
    ∀ candidate ∈ result.2, candidate.Sublist source ∧ candidate.length ≤ d+1

/-- Greedy Gram scan with complete inverse transactions Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexGreedyInverseBasisData : (N d : ℕ) → (Fin N → Fin d → ℚ) → List (Fin N) →
    ((m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) →
    List (Fin N) × List (List Bool × List Bool × ℕ) :=
  fun (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) =>
    source.foldl
      (fun (state : List (Fin N) × List (List Bool × List Bool × ℕ)) row =>
        let candidate : List (Fin N) := state.1 ++ [row]
        let m := candidate.length
        let gram : Matrix (Fin m) (Fin m) ℚ := fun i j =>
          Finset.sum Finset.univ
            (fun k => v (candidate.get i) k*v (candidate.get j) k)
        let answer := inverseResponse m gram
        let input := Conway.Shared.convexBinaryCodec [m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map (gram i)))
        let output := Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i)))
        (if answer.1 then candidate else state.1,
          state.2 ++ [(input,output,answer.2.2)]))
      ([],[])

/-- Fixed backend responses with actual runs and complete output lengths Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexFixedBackendResponses : Prop :=
  (∃ (R C k : ℕ)
      (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕
        (Fin (R+1) × ℕ × ℕ × ℕ))))
      (inverseResponse : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ →
        Bool × Matrix (Fin n) (Fin n) ℚ × ℕ),
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      let answer := inverseResponse n A
      let input := Conway.Shared.convexBinaryCodec [n] []
        ((List.finRange n).flatMap (fun i => (List.finRange n).map (A i)))
      let output := Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,n] []
        ((List.finRange n).flatMap (fun i => (List.finRange n).map (answer.2.1 i)))
      (answer.1 = true ↔ A.det ≠ 0) ∧
      answer.2.1 = A⁻¹ ∧
      Conway.Shared.convexBitRuns R program input output answer.2.2 ∧
      answer.2.2 ≤ C*(input.length+1)^k ∧
      output.length ≤ input.length+C*(input.length+1)^k) ∧
  (∃ (R C k : ℕ)
      (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕
        (Fin (R+1) × ℕ × ℕ × ℕ))))
      (objectiveResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ),
    ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      let answer := objectiveResponse n q precision h weights shift
      let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift)
      let output := Conway.Shared.convexBinaryCodec [q] [] (List.ofFn answer.1)
      Conway.Shared.convexBitRuns R program input output answer.2 ∧
      answer.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k ∧
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => (answer.1 j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z +
          1/(2 : ℝ)^precision) ∧
  (∃ (R C k : ℕ)
      (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕
        (Fin (R+1) × ℕ × ℕ × ℕ))))
      (evaluationResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
        ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ),
    ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let answer := evaluationResponse n q precision h weights shift z
      let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
      let output := Conway.Shared.convexBinaryCodec [q+1,n] []
        (answer.1 :: (List.ofFn answer.2.1 ++ List.ofFn answer.2.2.1))
      let score : Fin n → ℝ := fun i => (shift i : ℝ) +
        Finset.sum Finset.univ (fun j => (h i j : ℝ)*(z j : ℝ))
      let mass : ℝ := Finset.sum Finset.univ
        (fun i => (weights i : ℝ)*Real.exp (score i))
      Conway.Shared.convexBitRuns R program input output answer.2.2.2 ∧
      answer.2.2.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k ∧
      abs ((answer.1 : ℝ)-Real.log mass) ≤ 1/(2 : ℝ)^precision ∧
      (∀ j, abs ((answer.2.1 j : ℝ)-
        (Finset.sum Finset.univ (fun i =>
          (weights i : ℝ)*Real.exp (score i)*(h i j : ℝ)))/mass) ≤
            1/(2 : ℝ)^precision) ∧
      ∀ i, abs ((answer.2.2.1 i : ℝ)-
        (weights i : ℝ)*Real.exp (score i)/mass) ≤ 1/(2 : ℝ)^precision)

/-- Quartic energy of finite edge records Proposed by Kernel II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.quarticFiniteEnergy : (N m : ℕ) → (Fin m → Fin N) → (Fin m → Fin N) → (Fin m → ℝ) → (Fin N → ℝ) → ℝ :=
  fun (N m : ℕ) (src dst : Fin m → Fin N) (w : Fin m → ℝ) (u : Fin N → ℝ) =>
    Finset.sum Finset.univ (fun e => w e*(u (src e)-u (dst e))^4)

/-- Faithful boundary minimizer for finite quartic records Proposed by Kernel II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.quarticFiniteMinimum : (N m k : ℕ) → (Fin m → Fin N) → (Fin m → Fin N) → (Fin m → ℝ) → (Fin k → Fin N) → (Fin k → ℝ) → (Fin N → ℝ) → Prop :=
  fun (N m k : ℕ) (src dst : Fin m → Fin N) (w : Fin m → ℝ)
    (term : Fin k → Fin N) (z : Fin k → ℝ) (u : Fin N → ℝ) =>
    let E : (Fin N → ℝ) → ℝ := fun x =>
      Finset.sum Finset.univ (fun e => w e*(x (src e)-x (dst e))^4)
    (∀ j, u (term j) = z j) ∧
      ∀ v : Fin N → ℝ, (∀ j, v (term j) = z j) → E u ≤ E v

/-- A14 resistance-linear trial bound for weak fans Proposed by Kernel II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.quarticFanWeakBridge : Prop :=
  ∀ (n : ℕ) (r : Fin (n+1) → ℝ) (s : Fin n → ℝ)
    (b c h : ℝ) (u : Fin (n+2) → ℝ),
  (∀ i, 0 < r i) → (∀ i, 0 ≤ s i) →
  u 0 = b → u (Fin.last (n+1)) = c → 0 ≤ h →
  (∑ i, s i) * (∑ i, r i)^3 ≤ h^4 →
  Conway.Shared.fanQuarticObjective n r s (Conway.Shared.fanResistanceLinear n r b c) ≤
    (1+2*h)^4 * Conway.Shared.fanQuarticObjective n r s u

/-- A40 central-difference estimate for faithful quartic graph traces Proposed by Kernel II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.quarticTraceCentralDifference : Prop :=
  ∀ (N m : ℕ) (src dst : Fin m → Fin N) (w : Fin m → ℝ)
    (term : Fin 3 → Fin N) (F : (Fin 3 → ℝ) → ℝ),
  let E : (Fin N → ℝ) → ℝ := fun u =>
    Finset.sum Finset.univ (fun e => w e*(u (src e)-u (dst e))^4)
  (∀ e, 0 ≤ w e) → Function.Injective term →
  (∀ z, ∃ u : Fin N → ℝ, (∀ j, u (term j) = z j) ∧
    (∀ v : Fin N → ℝ, (∀ j, v (term j) = z j) → E u ≤ E v) ∧ F z = E u) →
  ∀ (z d : Fin 3 → ℝ) (r : ℝ),
    0 ≤ F (fun j => z j+r*d j)+F (fun j => z j-r*d j)-2*F z ∧
    F (fun j => z j+r*d j)+F (fun j => z j-r*d j)-2*F z ≤
      12*r^2*Real.sqrt (F z*F d)+2*r^4*F d

/-- Computed original-row chart and inverse transaction data Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexComputedNormalChartData : (N d : ℕ) → (Fin N → Fin d → ℚ) → Finset (Fin N) →
    ((m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) →
    Σ q : ℕ, Matrix (Fin d) (Fin q) ℚ × Matrix (Fin d) (Fin d) ℚ ×
      List (Fin N) × List (Fin d) × List (Fin d) ×
      List (List Bool × List Bool × ℕ) :=
  fun (N d : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) =>
    let source := (List.finRange N).filter (fun i => decide (i ∈ J))
    let rowResult := Conway.Shared.convexGreedyInverseBasisData N d v source inverseResponse
    let rows := rowResult.1
    let r := rows.length
    let A : Matrix (Fin r) (Fin d) ℚ := fun i j => v (rows.get i) j
    let columns : Fin d → Fin r → ℚ := fun j i => A i j
    let columnResult := Conway.Shared.convexGreedyInverseBasisData d r columns
      (List.finRange d) inverseResponse
    let pivots := columnResult.1
    let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
    let C : Matrix (Fin r) (Fin r) ℚ := fun i j =>
      match pivots[j.val]? with
      | some l => A i l
      | none => 0
    let F : Matrix (Fin r) (Fin free.length) ℚ := fun i j => A i (free.get j)
    let gram : Matrix (Fin r) (Fin r) ℚ :=
      fun i j => Finset.sum Finset.univ (fun l => A i l*A j l)
    let pivotAnswer := inverseResponse r C
    let gramAnswer := inverseResponse r gram
    let block := pivotAnswer.2.1*F
    let K : Matrix (Fin d) (Fin free.length) ℚ := fun i j =>
      (if free.get j = i then 1 else 0) -
        Finset.sum Finset.univ (fun l : Fin r =>
          if pivots[l.val]? = some i then block l j else 0)
    let P : Matrix (Fin d) (Fin d) ℚ := 1-A.transpose*gramAnswer.2.1*A
    let transaction : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        (Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) → List Bool × List Bool × ℕ :=
      fun m M answer =>
        (Conway.Shared.convexBinaryCodec [m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map (M i))),
         Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i))),
         answer.2.2)
    ⟨free.length,K,P,rows,pivots,free,rowResult.2 ++ columnResult.2 ++
      [transaction r C pivotAnswer,transaction r gram gramAnswer]⟩

/-- Computed rational recursion stage with tagged backend transactions Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexComputedRecursiveStageData : (N d S p : ℕ) → (Fin N → Fin d → ℚ) → (Fin N → ℚ) →
    ((m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
      ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ) →
    (Finset (Fin N) × (Fin d → ℚ)) →
    Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ) ×
      List (List Bool) × List (Fin 3 × (List Bool × List Bool × ℕ)) :=
  fun (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
      (objectiveResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
      (evaluationResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
        ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ)
      (state : Finset (Fin N) × (Fin d → ℚ)) =>
    let J := state.1
    let x := state.2
    let current := Conway.Shared.convexComputedNormalChartData N d v J inverseResponse
    let q := current.1
    let K := current.2.1
    let P := current.2.2.1
    let chartTransactions := current.2.2.2.2.2.2.map (fun t => ((0 : Fin 3),t))
    if q = 0 then (Sum.inr x,[],chartTransactions) else
      let B : ℕ := 1000*(S+1)^4
      let pOBJ : ℕ := 2*(p+S+3)+8*B+4*S+32
      let pEVAL : ℕ := 2*B+S+8
      let F : ℕ := 2*(p+S+3)+16*B+16*S+64
      let projected : Fin N → Fin q → ℚ := fun i k =>
        Finset.sum Finset.univ (fun l => v i l*K l k)
      let activeList := (List.finRange N).filter (fun i => decide (projected i ≠ 0))
      let n := activeList.length
      let active : Fin n → Fin N := activeList.get
      let h : Fin n → Fin q → ℚ := fun i => projected (active i)
      let weights : Fin n → ℚ := fun i => lambda (active i)
      let shift : Fin n → ℚ := fun i =>
        Finset.sum Finset.univ (fun l => v (active i) l*x l)
      let rawAnswer := objectiveResponse n q pOBJ h weights shift
      let raw := rawAnswer.1
      let numerator : Fin q → ℤ := fun k => Int.floor (raw k*(2 : ℚ)^F)
      let rounded : Fin q → ℚ := fun k => (numerator k : ℚ)/(2 : ℚ)^F
      let evaluationAnswer := evaluationResponse n q pEVAL h weights shift rounded
      let approximate := evaluationAnswer.2.2.1
      let tau : ℚ := 1/(64*(n : ℚ)*(2 : ℚ)^(2*B))
      let H : Finset (Fin n) := Finset.univ.filter (fun i => 3*tau/2 ≤ approximate i)
      let augmented : Fin n → Fin (q+1) → ℚ := fun i =>
        Fin.cases (1 : ℚ) (fun k => h i k)
      let heavySource := (List.finRange n).filter (fun i => decide (i ∈ H))
      let rankData := Conway.Shared.convexGreedyInverseBasisData n (q+1)
        augmented heavySource inverseResponse
      let objectiveInput := Conway.Shared.convexBinaryCodec [n,q,pOBJ] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift)
      let evaluationInput := Conway.Shared.convexBinaryCodec [n,q,pEVAL] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift ++ List.ofFn rounded)
      let objectiveOutput := Conway.Shared.convexBinaryCodec [q] [] (List.ofFn raw)
      let evaluationOutput := Conway.Shared.convexBinaryCodec [q+1,n] []
        (evaluationAnswer.1 :: (List.ofFn evaluationAnswer.2.1 ++ List.ofFn approximate))
      let transactions := chartTransactions ++
        [((1 : Fin 3),(objectiveInput,objectiveOutput,rawAnswer.2)),
         ((2 : Fin 3),(evaluationInput,evaluationOutput,evaluationAnswer.2.2.2))] ++
        rankData.2.map (fun t => ((0 : Fin 3),t))
      let u : Fin d → ℚ := fun i => Finset.sum Finset.univ (fun k => K i k*rounded k)
      if rankData.1.length = q+1 then
        (Sum.inr (fun i => x i+u i),[objectiveInput,evaluationInput],transactions)
      else
        let nextJ := J ∪ H.image active
        let child := Conway.Shared.convexComputedNormalChartData N d v nextJ inverseResponse
        let childP := child.2.2.1
        (Sum.inl (nextJ,fun i => x i+
          Finset.sum Finset.univ (fun l => (P i l-childP i l)*u l)),
         [objectiveInput,evaluationInput],transactions ++ child.2.2.2.2.2.2.map (fun t => ((0 : Fin 3),t)))

/-- Auxiliary matrix inputs and rational partial-sum heights Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexAuxiliaryMatrixInputBounds : Prop :=
  ((∀ (S m t D : ℕ) (a : Fin m → Fin t → ℤ) (v : Fin m → Fin t → ℚ),
    2 ≤ S → m ≤ S+2 → t ≤ S+1 → 0 < D → D ≤ 2^(6*S^2) →
    (∀ i j, (a i j).natAbs ≤ 2^(6*S^2)) →
    (∀ i j, v i j = (a i j : ℚ)/(D : ℚ)) →
    let gram : Matrix (Fin m) (Fin m) ℚ :=
      fun i j => Finset.sum Finset.univ (fun k => v i k*v j k)
    (∃ E : ℕ, 0 < E ∧ E ≤ 2^(12*S^2) ∧
      ∀ i j, ∃ b : ℤ, b.natAbs ≤ 2^(14*(S+1)^2) ∧
        gram i j = (b : ℚ)/(E : ℚ)) ∧
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (gram i)))).length ≤
        10^6*(S+3)^4) ∧
  (∀ (S m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    2 ≤ S → m ≤ S+2 →
    (∀ i j, (A i j).num.natAbs ≤ 2^(20*(S+1)^2) ∧
      (A i j).den ≤ 2^(20*(S+1)^2)) →
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))).length ≤
        10^6*(S+3)^4)) ∧
  (∀ (S m t H : ℕ) (v : Fin m → Fin t → ℚ),
    2 ≤ S → m ≤ S+2 → t ≤ S+1 →
    (∀ i j, (v i j).num.natAbs ≤ 2^H ∧ (v i j).den ≤ 2^H) →
    let gram : Matrix (Fin m) (Fin m) ℚ :=
      fun i j => Finset.sum Finset.univ (fun l => v i l*v j l)
    (Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (gram i)))).length ≤
        10^6*(S+3)^8*(H+1)) ∧
  (∀ (m H : ℕ) (u v : Fin m → ℚ),
    (∀ i, (u i).num.natAbs ≤ 2^H ∧ (u i).den ≤ 2^H) →
    (∀ i, (v i).num.natAbs ≤ 2^H ∧ (v i).den ≤ 2^H) →
    ∀ t : ℕ, t ≤ m →
      let prefixSum : ℚ := (((List.finRange m).map (fun i => u i*v i)).take t).sum
      prefixSum.num.natAbs ≤ 2^((2*H+2)*(m+1)) ∧
        prefixSum.den ≤ 2^((2*H+2)*(m+1)))

/-- Computed chart correctness and complete inverse-call bounds Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexComputedNormalChartAndCalls : Prop :=
  ∀ (R C k : ℕ)
      (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕
        (Fin (R+1) × ℕ × ℕ × ℕ))))
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ),
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      let answer := inverseResponse m A
      let input := Conway.Shared.convexBinaryCodec [m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
      let output := Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i)))
      (answer.1 = true ↔ A.det ≠ 0) ∧ answer.2.1 = A⁻¹ ∧
      Conway.Shared.convexBitRuns R program input output answer.2.2 ∧
      answer.2.2 ≤ C*(input.length+1)^k) →
    ∀ (N d S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
        (J : Finset (Fin N)),
      2 ≤ S → N ≤ S → d ≤ S → 0 < Q → Q ≤ 2^S →
      (∀ i j, (a i j).natAbs ≤ 2^(3*S)) →
      (∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) →
      let result := Conway.Shared.convexComputedNormalChartData N d v J inverseResponse
      let transactions := result.2.2.2.2.2.2
      let L : ℕ := 10^6*(S+3)^4
      Conway.Shared.convexCanonicalNormalChart N d result.1 v J result.2.1 result.2.2.1 ∧
      transactions.length ≤ N+d+2 ∧
      (∀ transaction ∈ transactions,
        Conway.Shared.convexBitRuns R program transaction.1 transaction.2.1 transaction.2.2 ∧
        transaction.1.length ≤ L ∧
        transaction.2.2 ≤ C*(L+1)^k ∧
        transaction.2.1.length ≤ L+C*(L+1)^k) ∧
      (transactions.map (fun transaction => transaction.2.2)).sum ≤
        (N+d+2)*C*(L+1)^k

/-- Computed recursive stage correspondence and complete transaction counts Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexComputedStageRealizationAndCallCount : Prop :=
  ∀ (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
      (objectiveResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
      (evaluationResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
        ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ),
    2 ≤ S → 0 < N → N ≤ S → d ≤ S →
    (∀ i, 0 < lambda i) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      ((inverseResponse m A).1 = true ↔ A.det ≠ 0) ∧
        (inverseResponse m A).2.1 = A⁻¹) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => ((objectiveResponse n q precision h weights shift).1 j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z + 1/(2 : ℝ)^precision) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let terms : Fin n → ℝ := fun i => (weights i : ℝ)*Real.exp
        ((shift i : ℝ)+Finset.sum Finset.univ (fun j => (h i j : ℝ)*(z j : ℝ)))
      ∀ i, abs (((evaluationResponse n q precision h weights shift z).2.2.1 i : ℝ)-
        terms i/Finset.sum Finset.univ terms) ≤ 1/(2 : ℝ)^precision) →
    ∀ state : Finset (Fin N) × (Fin d → ℚ),
      let result := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda
        inverseResponse objectiveResponse evaluationResponse state
      Conway.Shared.convexRecursiveStage N d S p v lambda
        (fun n q precision h weights shift => (objectiveResponse n q precision h weights shift).1)
        (fun n q precision h weights shift z =>
          (evaluationResponse n q precision h weights shift z).2.2.1)
        state result.2.1 result.1 ∧
      result.2.2.length ≤ 3*N+2*d+6 ∧
      (result.2.2.filter (fun transaction => decide (transaction.1 = 0))).length ≤ 3*N+2*d+4 ∧
      (result.2.2.filter (fun transaction => decide (transaction.1 = 1))).length ≤ 1 ∧
      (result.2.2.filter (fun transaction => decide (transaction.1 = 2))).length ≤ 1

/-- Concrete full backend reply decoders Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexBackendReplyDecoders : (List Bool → Option (List ℕ × List ℤ × List ℚ)) ×
    ((m : ℕ) → List Bool → Option (Bool × Matrix (Fin m) (Fin m) ℚ)) ×
    ((q : ℕ) → List Bool → Option (Fin q → ℚ)) ×
    ((n q : ℕ) → List Bool → Option (ℚ × (Fin q → ℚ) × (Fin n → ℚ))) :=
  let readNatural : List Bool → Option (ℕ × List Bool) := fun word =>
    let width := (word.takeWhile (fun bit => bit)).length
    match word.drop width with
    | false :: rest =>
      if width ≤ rest.length then
        some ((rest.take width).foldr
          (fun bit value => (if bit then 1 else 0)+2*value) 0,rest.drop width)
      else none
    | _ => none
  let readInteger : List Bool → Option (ℤ × List Bool) := fun word =>
    match word with
    | sign :: rest =>
      match readNatural rest with
      | some (magnitude,tail) =>
        some ((if sign then -(magnitude : ℤ) else (magnitude : ℤ)),tail)
      | none => none
    | [] => none
  let readRational : List Bool → Option (ℚ × List Bool) := fun word =>
    match readInteger word with
    | some (numerator,rest) =>
      match readNatural rest with
      | some (denominator,tail) =>
        if denominator = 0 then none
        else some ((numerator : ℚ)/(denominator : ℚ),tail)
      | none => none
    | none => none
  let readMany : {α : Type} → (List Bool → Option (α × List Bool)) →
      ℕ → List Bool → Option (List α × List Bool) := fun {α} reader count word =>
    if count ≤ word.length then
      Nat.rec (motive := fun _ => List Bool → Option (List α × List Bool))
        (fun rest => some ([],rest))
        (fun _ previous rest =>
          match reader rest with
          | none => none
          | some (value,next) =>
            match previous next with
            | none => none
            | some (values,tail) => some (value :: values,tail)) count word
    else none
  let readPacket : List Bool → Option (List ℕ × List ℤ × List ℚ) := fun word => do
    let (headerCount,afterHeaderCount) ← readNatural word
    let (header,afterHeader) ← readMany readNatural headerCount afterHeaderCount
    let (integerCount,afterIntegerCount) ← readNatural afterHeader
    let (integers,afterIntegers) ← readMany readInteger integerCount afterIntegerCount
    let (rationalCount,afterRationalCount) ← readNatural afterIntegers
    let (rationals,tail) ← readMany readRational rationalCount afterRationalCount
    if tail = [] then some (header,integers,rationals) else none
  let inverseReply : (m : ℕ) → List Bool → Option (Bool × Matrix (Fin m) (Fin m) ℚ) :=
    fun m word => do
      let (header,integers,rationals) ← readPacket word
      if integers = [] ∧ rationals.length = m*m then
        let matrix : Matrix (Fin m) (Fin m) ℚ := fun i j => rationals.getD (i.val*m+j.val) 0
        if header = [0,m] then some (false,matrix)
        else if header = [1,m] then some (true,matrix)
        else none
      else none
  let objectiveReply : (q : ℕ) → List Bool → Option (Fin q → ℚ) := fun q word => do
    let (header,integers,rationals) ← readPacket word
    if header = [q] ∧ integers = [] ∧ rationals.length = q then
      some (fun j => rationals.getD j.val 0)
    else none
  let evaluationReply : (n q : ℕ) → List Bool →
      Option (ℚ × (Fin q → ℚ) × (Fin n → ℚ)) := fun n q word => do
    let (header,integers,rationals) ← readPacket word
    if header = [q+1,n] ∧ integers = [] ∧ rationals.length = 1+q+n then
      some (rationals.getD 0 0,(fun j => rationals.getD (j.val+1) 0),
        (fun i => rationals.getD (q+1+i.val) 0))
    else none
  (readPacket,inverseReply,objectiveReply,evaluationReply)

/-- Exact full-packet and backend-payload decoding Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexBackendReplyRoundTrips : Prop :=
  (∀ (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
    Conway.Shared.convexBackendReplyDecoders.1
      (Conway.Shared.convexBinaryCodec header integers rationals) =
        some (header,integers,rationals)) ∧
  (∀ (m : ℕ) (flag : Bool) (matrix : Matrix (Fin m) (Fin m) ℚ),
    Conway.Shared.convexBackendReplyDecoders.2.1 m
      (Conway.Shared.convexBinaryCodec [if flag then 1 else 0,m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (matrix i)))) =
          some (flag,matrix)) ∧
  (∀ (q : ℕ) (z : Fin q → ℚ),
    Conway.Shared.convexBackendReplyDecoders.2.2.1 q
      (Conway.Shared.convexBinaryCodec [q] [] (List.ofFn z)) = some z) ∧
  (∀ (n q : ℕ) (value : ℚ) (gradient : Fin q → ℚ) (probability : Fin n → ℚ),
    Conway.Shared.convexBackendReplyDecoders.2.2.2 n q
      (Conway.Shared.convexBinaryCodec [q+1,n] []
        (value :: (List.ofFn gradient ++ List.ofFn probability))) =
          some (value,gradient,probability))

/-- Chosen fuelled convex recursion and complete transaction transcript Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexComputedRecursionData : (N d S p : ℕ) → (Fin N → Fin d → ℚ) → (Fin N → ℚ) →
    ((m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ) →
    ((n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
      ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ) →
    ℕ → (Finset (Fin N) × (Fin d → ℚ)) →
    Option ((Fin d → ℚ) × List (Finset (Fin N) × (Fin d → ℚ)) ×
      List (List (List Bool)) × List (Fin 3 × (List Bool × List Bool × ℕ))) :=
  fun (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
      (objectiveResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
      (evaluationResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
        ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ)
      (fuel : ℕ) (initial : Finset (Fin N) × (Fin d → ℚ)) =>
    let State := Finset (Fin N) × (Fin d → ℚ)
    let Result := (Fin d → ℚ) × List State × List (List (List Bool)) ×
      List (Fin 3 × (List Bool × List Bool × ℕ))
    Nat.rec (motive := fun _ => State → Option Result)
      (fun _ => none)
      (fun _ previous state =>
        let stage := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda
          inverseResponse objectiveResponse evaluationResponse state
        match stage.1 with
        | Sum.inr terminal => some (terminal,[state],[stage.2.1],stage.2.2)
        | Sum.inl next =>
          match previous next with
          | none => none
          | some result => some (result.1,state :: result.2.1,
              stage.2.1 :: result.2.2.1,stage.2.2 ++ result.2.2.2))
      fuel initial

/-- Chosen convex recursion succeeds and yields its actual indexed trace Proposed by Lemma I in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexComputedRecursionTerminationAndTrace : Prop :=
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (inverseResponse : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
        Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
      (objectiveResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
      (evaluationResponse : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
        ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ),
    2 ≤ S → 0 < N → N ≤ S → d ≤ S →
    0 < Q → Q ≤ 2^S →
    (∀ i j, (a i j).natAbs ≤ 2^(3*S)) →
    (∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) →
    (∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S) →
    (∀ i, 0 < lambda i) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      ((inverseResponse m A).1 = true ↔ A.det ≠ 0) ∧
        (inverseResponse m A).2.1 = A⁻¹) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => ((objectiveResponse n q precision h weights shift).1 j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z + 1/(2 : ℝ)^precision) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let terms : Fin n → ℝ := fun i => (weights i : ℝ)*Real.exp
        ((shift i : ℝ)+Finset.sum Finset.univ (fun j => (h i j : ℝ)*(z j : ℝ)))
      ∀ i, abs (((evaluationResponse n q precision h weights shift z).2.2.1 i : ℝ)-
        terms i/Finset.sum Finset.univ terms) ≤ 1/(2 : ℝ)^precision) →
    ∃ (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
        (queries : Fin (T+1) → List (List Bool)) (terminal : Fin d → ℚ)
        (transactions : List (Fin 3 × (List Bool × List Bool × ℕ))),
      Conway.Shared.convexComputedRecursionData N d S p v lambda
        inverseResponse objectiveResponse evaluationResponse (d+1) (∅,0) =
          some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
      T ≤ d ∧ states 0 = (∅,0) ∧
      (∀ i : Fin T,
        Conway.Shared.convexRecursiveStage N d S p v lambda
          (fun n q precision h weights shift => (objectiveResponse n q precision h weights shift).1)
          (fun n q precision h weights shift z =>
            (evaluationResponse n q precision h weights shift z).2.2.1)
          (states i.castSucc) (queries i.castSucc) (Sum.inl (states i.succ))) ∧
      Conway.Shared.convexRecursiveStage N d S p v lambda
        (fun n q precision h weights shift => (objectiveResponse n q precision h weights shift).1)
        (fun n q precision h weights shift z =>
          (evaluationResponse n q precision h weights shift z).2.2.1)
        (states (Fin.last T)) (queries (Fin.last T)) (Sum.inr terminal) ∧
      transactions.length ≤ (d+1)*(3*N+2*d+6)

/-- Existing original-packet solver with computed-clock decoded backends Proposed by Lemma II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Shared.convexOriginalPacketSolver : (Ri Ci ki Ro Co ko Re Ce ke : ℕ) →
    List (Option ((Fin (Ri + 1) × Bool × ℕ) ⊕ (Fin (Ri + 1) × ℕ × ℕ × ℕ))) →
    List (Option ((Fin (Ro + 1) × Bool × ℕ) ⊕ (Fin (Ro + 1) × ℕ × ℕ × ℕ))) →
    List (Option ((Fin (Re + 1) × Bool × ℕ) ⊕ (Fin (Re + 1) × ℕ × ℕ × ℕ))) →
    List Bool → Option (List Bool × List (Fin 3 × (List Bool × List Bool × ℕ))) :=
  let Program : ℕ → Type := fun R => List (Option ((Fin (R + 1) × Bool × ℕ) ⊕ (Fin (R + 1) × ℕ × ℕ × ℕ)))
  let Input : Type := Σ N d : ℕ, ℕ × (Fin N → Fin d → ℚ) × (Fin d → ℚ) × (Fin N → ℚ)
  let InvResponse : Type := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
  let ObjResponse : Type := (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
  let EvalResponse : Type := (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ
  let outputAt : (R : ℕ) → Program R → List Bool → ℕ → Option (List Bool) :=
    fun R program input clock =>
      match (Conway.Shared.convexBitTransition R program)^[clock]
        (Sum.inl (0,fun i => if i = 0 then input else [])) with
      | Sum.inl _ => none
      | Sum.inr word => some word
  let decodeAt : {α : Type} → (List Bool → Option α) → (R : ℕ) → Program R → List Bool → ℕ → Option α :=
    fun {α} decode R program input clock => (outputAt R program input clock).bind decode
  let decodedInverse : (R C k : ℕ) → Program R → InvResponse := fun R C k program =>
    fun m A =>
    let input := Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
    let clock := C*(input.length+1)^k
    let decoded := (decodeAt (Conway.Shared.convexBackendReplyDecoders.2.1 m)
      R program input clock).getD (false,0)
    (decoded.1,decoded.2,clock)
  let decodedObjective : (R C k : ℕ) → Program R → ObjResponse := fun R C k program =>
    fun n q precision h weights shift =>
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    let clock := C*(input.length+precision+1)^k
    let decoded := (decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.1 q)
      R program input clock).getD 0
    (decoded,clock)
  let decodedEvaluation : (R C k : ℕ) → Program R → EvalResponse := fun R C k program =>
    fun n q precision h weights shift z =>
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
    let clock := C*(input.length+precision+1)^k
    let decoded := (decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.2 n q)
      R program input clock).getD (0,0,0)
    (decoded.1,decoded.2.1,decoded.2.2,clock)
  let payload : (N d : ℕ) → (Fin N → Fin d → ℚ) → (Fin d → ℚ) → (Fin N → ℚ) → List ℚ :=
    fun N d C b lambda => (List.finRange N).flatMap (fun i => (List.finRange d).map (C i)) ++ List.ofFn b ++ List.ofFn lambda
  let decodeOriginal : List Bool → Option Input := fun word =>
    do
    let (header,integers,rs) ← Conway.Shared.convexBackendReplyDecoders.1 word
    match header with
    | [N,d,p] =>
      if integers = [] ∧ N ≤ rs.length ∧ d ≤ rs.length ∧ rs.length = N*d+d+N then
        some ⟨N,d,p,(fun i j => rs.getD (i.val*d+j.val) 0),
          (fun j => rs.getD (N*d+j.val) 0),(fun i => rs.getD (N*d+d+i.val) 0)⟩
      else none
    | _ => none
  fun (Ri Ci ki Ro Co ko Re Ce ke : ℕ) (pi : Program Ri) (po : Program Ro) (pe : Program Re) (word : List Bool) =>
    (decodeOriginal word).bind (fun packet =>
      let N := packet.1
      let d := packet.2.1
      let p := packet.2.2.1
      let C := packet.2.2.2.1
      let b := packet.2.2.2.2.1
      let lambda := packet.2.2.2.2.2
      let dataLength := (Conway.Shared.convexBinaryCodec [N,d] [] (payload N d C b lambda)).length
      let S := max 2 (2*dataLength)
      let v := fun i j => C i j-b j
      (Conway.Shared.convexComputedRecursionData N d S p v lambda
        (decodedInverse Ri Ci ki pi)
        (decodedObjective Ro Co ko po)
        (decodedEvaluation Re Ce ke pe) (d+1) (∅,0)).map
          (fun result => (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn result.1),result.2.2.2)))

/-- Original encoded input to chosen output, parameter accuracy and actual backend runs Proposed by Lemma II in run 2026-11-13T01-09-21-489Z-1b272386. -/
def Conway.Targets.convexOriginalPacketAccuracyAndBackends : Prop :=
  ∃ (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
      (pi : List (Option ((Fin (Ri + 1) × Bool × ℕ) ⊕ (Fin (Ri + 1) × ℕ × ℕ × ℕ))))
      (po : List (Option ((Fin (Ro + 1) × Bool × ℕ) ⊕ (Fin (Ro + 1) × ℕ × ℕ × ℕ))))
      (pe : List (Option ((Fin (Re + 1) × Bool × ℕ) ⊕ (Fin (Re + 1) × ℕ × ℕ × ℕ))))
      (Ct kt : ℕ), 0 < Ct ∧
  ∀ (N d p : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ),
    0 < N → (∀ i, 0 < lambda i) →
    WithLp.toLp 2 (fun k => (b k : ℝ)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (C i k : ℝ))))) →
    let rs := (List.finRange N).flatMap (fun i => (List.finRange d).map (C i)) ++ List.ofFn b ++ List.ofFn lambda
    let raw := Conway.Shared.convexBinaryCodec [N,d,p] [] rs
    let S := max 2 (2*(Conway.Shared.convexBinaryCodec [N,d] [] rs).length)
    let L := Ct*(S+p+2)^kt
    let A := 10^6*(S+3)^4
    let P := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
    let cap := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
    ∃ (terminal : Fin d → ℚ) (transactions : List (Fin 3 × (List Bool × List Bool × ℕ))),
      Conway.Shared.convexOriginalPacketSolver Ri Ci ki Ro Co ko Re Ce ke pi po pe raw =
        some (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal),transactions) ∧
      (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ Ct*(2*raw.length+p+4)^kt ∧
      (transactions.map (fun t => t.2.2.2)).sum ≤ (d+1)*(3*N+2*d+6)*cap ∧
      (transactions.map (fun t => t.2.2.1.length)).sum ≤ (d+1)*(3*N+2*d+6)*(A+L+cap) ∧
      (∀ t ∈ transactions,
        (t.1 = 0 → Conway.Shared.convexBitRuns Ri pi t.2.1 t.2.2.1 t.2.2.2) ∧
        (t.1 = 1 → Conway.Shared.convexBitRuns Ro po t.2.1 t.2.2.1 t.2.2.2) ∧
        (t.1 = 2 → Conway.Shared.convexBitRuns Re pe t.2.1 t.2.2.1 t.2.2.2)) ∧
      ∀ root : EuclideanSpace ℝ (Fin d),
        (∀ k, Finset.sum Finset.univ (fun i : Fin N =>
          ((C i k : ℝ)-(b k : ℝ))*(lambda i : ℝ)*
          Real.exp (Finset.sum Finset.univ (fun l => (C i l : ℝ)*root l))) = 0) →
        ‖WithLp.toLp 2 (fun j => (terminal j : ℝ))-root‖ ≤ 1/(4*(2 : ℝ)^p)
