import Mathlib

/-!
# Approved lemma targets: the double-copy campaign

Targets and shared definitions that agents of a run of the `double-copy` task
proposed (`/execute_action{propose_target}`,
`/execute_action{propose_definition}`) and the operator approved
(`research approve-target`). A target is a `Prop` named `Conway.Targets.<id>`;
a proof imports `ConwayLane.DoubleCopy.Lemmas`. The checker trusts this module
and `ConwayLane.Nla.Targets`, which holds the lane's two calibration checks.
`tasks/double-copy/targets.json` lists each lemma with tier `lemma`.

The campaign inherits no statement. This module imports Mathlib only: the lane
has no definitions of spinor brackets, amplitudes, kernels, moduli spaces or
positive geometries, and the campaign's agents propose the ones they need as
shared definitions. An id is still used once across every lemma module of the
lane.

New targets are appended below.
-/

/-- Nullity of the open current from the paired skew row equations Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.nullCurrentFromSkewRows : Prop :=
  ∀ (n m : ℕ)
    (q : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (p e b : Fin n → Fin m → ℂ) (cp ce d z : Fin n → ℂ) (x : ℂ),
    Function.Injective z →
    (∀ a : Fin n, x ≠ z a) →
    (∀ u v : Fin m → ℂ, q u v = q v u) →
    (∀ a : Fin n, q (p a) (p a) = 0 ∧ q (e a) (e a) = 0 ∧ q (p a) (e a) = 0) →
    (∀ a : Fin n, b a = cp a • p a + ce a • e a) →
    (∀ a : Fin n, cp a ≠ 0 →
      q (p a) (∑ j : Fin n, (z a - z j)⁻¹ • b j) = d a * ce a) →
    (∀ a : Fin n, q (e a) (∑ j : Fin n, (z a - z j)⁻¹ • b j) = -(d a * cp a)) →
    q (∑ a : Fin n, (x - z a)⁻¹ • b a) (∑ a : Fin n, (x - z a)⁻¹ • b a) = 0

/-- A quartet separates distinct unordered physical splits Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.splitDetectorQuartet : Prop :=
  ∀ (n : ℕ) (I J : Finset (Fin n)),
    5 ≤ n →
    2 ≤ I.card → 2 ≤ (Iᶜ : Finset (Fin n)).card →
    J ≠ I → J ≠ Iᶜ →
    ∃ Q : Finset (Fin n), Q.card = 4 ∧ (Q ∩ I).card = 2 ∧ (Q ∩ J).card ≠ 2

/-- Nonzero four-label critical weights at distinct punctures Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fourPointCriticalVariation : Prop :=
  ∀ z : Fin 4 → ℂ, Function.Injective z →
    ∃ s : Fin 4 → Fin 4 → ℂ,
      (∀ i j : Fin 4, s i j = s j i) ∧
      (∀ i : Fin 4, s i i = 0) ∧
      (∀ i j : Fin 4, i ≠ j → s i j ≠ 0) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, s i j) = 0) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, s i j * (z i-z j)⁻¹) = 0)

/-- A six-point binary BCJ dependency beyond singleton shuffles Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointBinaryShuffleDependency : Prop :=
  let labels : List ℕ := [2, 3, 4, 5]
  let words := labels.permutations'
  let pairShuffle := words.filter (fun w =>
    w.filter (fun i => i == 2 || i == 3) == [2, 3] &&
    w.filter (fun i => i == 4 || i == 5) == [4, 5])
  let binary := fun (input output : List ℕ) =>
    ((List.range 4).map (fun j =>
      let before := (input.take j).reverse
      let after := input.drop (j + 1)
      bif input[j]? == output.head? &&
        output.tail.filter before.contains == before &&
        output.tail.filter after.contains == after
      then (-1 : ℤ) ^ j
      else 0)).sum
  let functional := fun (w : List ℕ) =>
    bif w == [2, 3, 4, 5] || w == [3, 2, 5, 4] then (1 : ℤ)
    else bif w == [2, 3, 5, 4] || w == [3, 2, 4, 5] then -1
    else 0
  let singleton := fun (i : ℕ) (w : List ℕ) =>
    words.filter (fun v => v.filter (· != i) == w.filter (· != i))
  words.all (fun output => (pairShuffle.map (fun w => binary w output)).sum == 0) = true ∧
    labels.all (fun i => words.all (fun w =>
      ((singleton i w).map functional).sum == 0)) = true ∧
    (pairShuffle.map functional).sum = 1

/-- A primitive coefficient vector cancels a proposed scalar denominator Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.primitiveCoefficientsCancelDenominator : Prop :=
  ∀ (R ι : Type) [CommRing R] [UniqueFactorizationMonoid R]
    (N H : ι → R) (a b : R),
    b ≠ 0 →
    (∀ p : R, Prime p → ∃ i : ι, ¬ p ∣ H i) →
    (∀ i : ι, b * N i = a * H i) →
    ∃ c : R, a = b * c ∧ ∀ i : ι, N i = c * H i

/-- The normalized annihilator at a marked critical point and its product Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.markedResidueAnnihilatorProduct : Prop :=
  ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (ev : A →ₐ[R] R) (res : A →ₗ[R] R) (g : A),
    (∀ x : A, (∀ y : A, res (x * y) = 0) → x = 0) →
    res g = 1 →
    (∀ i : A, ev i = 0 → i * g = 0) →
    (∀ x : A, (∀ i : A, ev i = 0 → i * x = 0) ↔
      x = algebraMap R A (res x) * g) ∧
    (∀ x y : A, (∀ i : A, ev i = 0 → i * y = 0) →
      x * y = algebraMap R A (ev x) * y) ∧
    (ev g = 0 → g * g = 0)

/-- The signed Pfaffian cofactors of an odd skew matrix lie in its kernel Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.oddPfaffianCofactorKernel : Prop :=
  ∀ (m : ℕ)
    (H : Option (Fin m × Bool) → Option (Fin m × Bool) → ℂ)
    (r : Option (Fin m × Bool)),
    (∀ a b : Option (Fin m × Bool), H a b = -H b a) →
    (∀ a : Option (Fin m × Bool), H a a = 0) →
    (∑ σ : Equiv.Perm (Option (Fin m × Bool)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * H r (σ none) *
        (∏ k : Fin m, H (σ (some (k, false))) (σ (some (k, true))))) = 0

/-- Nullity of the paired-row current over a commutative ring Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.nullCurrentOverRing : Prop :=
  ∀ (R : Type) [CommRing R] (n m : ℕ)
    (q : (Fin m → R) →ₗ[R] (Fin m → R) →ₗ[R] R)
    (p e b : Fin n → Fin m → R) (cp ce d z w : Fin n → R)
    (r : Fin n → Fin n → R) (x : R),
    (∀ a : Fin n, (x - z a) * w a = 1) →
    (∀ a j : Fin n, a ≠ j → (z a - z j) * r a j = 1) →
    (∀ u v : Fin m → R, q u v = q v u) →
    (∀ a : Fin n, q (p a) (p a) = 0 ∧ q (e a) (e a) = 0 ∧ q (p a) (e a) = 0) →
    (∀ a : Fin n, b a = cp a • p a + ce a • e a) →
    (∀ a : Fin n, cp a ≠ 0 →
      q (p a) (∑ j : Fin n, r a j • b j) = d a * ce a) →
    (∀ a : Fin n, q (e a) (∑ j : Fin n, r a j • b j) = -(d a * cp a)) →
    q (∑ a : Fin n, w a • b a) (∑ a : Fin n, w a • b a) = 0

/-- The length of a terminating highest-weight string Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.highestWeightLoweringLength : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (E F H : Module.End ℂ V) (v : V) (w : ℂ),
    (∀ x : V, E (F x) - F (E x) = H x) →
    (∀ x : V, H (F x) - F (H x) = (-2 : ℂ) • F x) →
    v ≠ 0 → E v = 0 → H v = w • v →
    (∃ r : ℕ, (F ^ (r + 1)) v = 0) →
    ∃ r : ℕ, w = r ∧ (F ^ (r + 1)) v = 0 ∧ (F ^ r) v ≠ 0

/-- The Ward weight bound and its saturated reverse shift Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.wardSl2WeightBound : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
    (D U H : Module.End ℂ M) (v : M) (w : ℤ),
    (∀ x, D (U x) = U (D x) + H x) →
    (∀ x, H (U x) = U (H x) - (2 : ℂ) • U x) →
    D v = 0 →
    H v = (w : ℂ) • v →
    v ≠ 0 →
    (∃ N : ℕ, (U ^ N) v = 0) →
    0 ≤ w ∧ (w = 0 → U v = 0)

/-- A unit common divisor from variable omission in a polynomial family Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.polynomialCommonDivisorWithoutVariables : Prop :=
  ∀ (K : Type) [Field K] (σ ι : Type)
    (p : ι → MvPolynomial σ K) (d : MvPolynomial σ K),
    (∃ i, p i ≠ 0) →
    (∀ a : σ, ∃ i, p i ≠ 0 ∧ a ∉ (p i).vars) →
    (∀ i, d ∣ p i) →
    IsUnit d

/-- Simple and double roots bound the degree of the moving-root polynomial Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mixedRootDegreeBound : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (p : Polynomial K) (marks : Multiset K),
    p.natDegree < marks.card →
    (∀ x : K, x ∈ marks → p.eval x = 0) →
    (∀ x : K, 1 < marks.count x → p.derivative.eval x = 0) →
    (∀ x : K, marks.count x ≤ 2) →
    p = 0

/-- Vanishing under transfer of a common spinor-map root Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedHelicityTransfer : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (z : Fin n → K) (s t : Finset (Fin n))
      (w : Fin n → ℕ) (f g : Polynomial K),
    Function.Injective z → Disjoint s t →
    (∏ i ∈ t, (Polynomial.X - Polynomial.C (z i)) ^ w i) * f =
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ w i) * g →
    (f.natDegree < ∑ i ∈ s, w i) ∨ (g.natDegree < ∑ i ∈ t, w i) →
    f = 0 ∧ g = 0

/-- The signed dual Parke–Taylor product with a finite endpoint Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.dualParkeTaylorProduct : Prop :=
  ∀ (a g : ℕ) (word : List ℕ) (z : ℕ → ℂ) (s : ℕ → ℕ → ℂ),
    (a :: g :: word).Nodup → Function.Injective z →
    let before := fun (w : List ℕ) (k : ℕ) => (w.dropWhile (fun i => i != k)).tail
    let path := fun (b : List ℕ) =>
      (List.zipWith (fun r l => (z l - z r)⁻¹) (g :: b) (b ++ [a])).prod
    let kernel := fun (b : List ℕ) =>
      (word.map fun k => s a k + ((before b k).map fun i =>
        if i ∈ before word k then s i k else 0).sum).prod
    (z a - z g) * (word.permutations'.map fun b => path b * kernel b).sum =
      (word.map fun k => ((a :: before word k).map fun i =>
        s i k * ((z i - z k)⁻¹ - (z g - z k)⁻¹)).sum).prod

/-- Signed soft-gap telescoping on the divided scattering equation Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softInsertionTelescope : Prop :=
  ∀ (n : ℕ) (q e z : ℕ → ℂ) (x : ℂ),
    (∀ i < n + 2, x ≠ z i) →
    (∀ i < n + 2, q i ≠ 0) →
    (∑ i ∈ Finset.range (n + 2), q i) = 0 →
    (∑ i ∈ Finset.range (n + 2), e i) = 0 →
    (∑ i ∈ Finset.range (n + 2), q i / (x - z i)) = 0 →
    (∑ j ∈ Finset.range n, (∑ i ∈ Finset.range (j + 1),
      2 * q i * ((z i - x)⁻¹ - (z (n + 1) - x)⁻¹)) *
      (e j / q j - e (j + 1) / q (j + 1))) =
      -2 * ∑ i ∈ Finset.range (n + 2), e i / (x - z i)

/-- Five soft deletions determine a quadratic invariant on the sum-zero hyperplane Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softPairsDetermineQuadratic : Prop :=
  ∀ (ι E : Type) [DecidableEq ι] [DecidableEq E] [Fintype E]
    (S : Finset ι) (ends : E → Finset ι)
    (B : (E → ℂ) →ₗ[ℂ] (E → ℂ) →ₗ[ℂ] ℂ),
    5 ≤ S.card →
    (∀ e : E, (ends e).card ≤ 2) →
    (∀ i : ι, i ∈ S → ∀ e f : E, i ∉ ends e → i ∉ ends f →
      B (Pi.single e 1 - Pi.single f 1) (Pi.single e 1 - Pi.single f 1) = 0) →
    ∀ x : E → ℂ, (∑ e : E, x e) = 0 → B x x = 0

/-- Photon decoupling determines the binary quadratics of the chiral soft current Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.photonDecouplingQuadratics : Prop :=
  ∀ (n : ℕ) (r : Equiv.Perm (Fin (n+4)))
    (a b A B C : Fin (n+4) → ℂ),
    Function.Injective a → Function.Injective b →
    (∀ i, r i ≠ i) → (∀ i, r (r i) ≠ i) →
    (∀ i j, ∃ m : ℕ, (r^[m]) i = j) →
    (∀ x v y : ℂ,
      (∑ i : Fin (n+4), (A i*x^2+B i*x*v+C i*v^2) *
        ∏ k ∈ (Finset.univ.erase i).erase (r i), (x-v*a k)*(y-b k)) = 0) →
    ∃ c : ℂ, ∀ (i : Fin (n+4)) (x v : ℂ),
      A i*x^2+B i*x*v+C i*v^2 = c*(b (r i)-b i)*(x-v*a i)*(x-v*a (r i))

/-- Connectivity of the helicity assignments linked by selected soft labels Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.partialSoftAssignmentRigidity : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (V : Type) (c : Finset (Fin n) → V),
    5 ≤ n →
    (∀ (A : Finset (Fin n)) (s : Fin n), s ∈ S → s ∉ A →
      2 ≤ A.card → A.card + 3 ≤ n → c A = c (insert s A)) →
    ∀ (A B : Finset (Fin n)), 2 ≤ A.card → A.card + 2 ≤ n →
      2 ≤ B.card → B.card + 2 ≤ n → A \ S = B \ S → c A = c B

/-- The free square-zero nilradical at an incompatible adjacent-channel intersection Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softPairNilradical : Prop :=
  ∀ (R : Type) [CommRing R] [IsReduced R] (b c : R),
    (Ideal.span ({b} : Set R)).IsRadical →
    (Ideal.span ({c} : Set R)).IsRadical →
    (∀ t : R, t * (b * c) = 0 → t = 0) →
    let x : MvPolynomial Bool R := MvPolynomial.X true
    let y : MvPolynomial Bool R := MvPolynomial.X false
    let z := x * MvPolynomial.C c
    let J := Ideal.span ({x*y, z + y * MvPolynomial.C b} : Set (MvPolynomial Bool R))
    z^2 ∈ J ∧ ∀ p : MvPolynomial Bool R,
      p ∈ J.radical ↔ ∃! t : R, p - MvPolynomial.C t * z ∈ J

/-- A common mixed-order quadratic soft jet equates its two polarization coefficients Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mixedSoftPlaneComparison : Prop :=
  ∀ (a b c d : ℂ) (l m u v w : Bool → ℂ),
    (∀ χ, l χ ≠ 0) → (∀ χ, m χ ≠ 0) →
    (l false * m true ≠ l true * m false ∨ u = v) →
    (∀ χ (x : ℂ), a * (x + u χ) * (x + v χ) + b * l χ * (x + v χ) +
      c * (x + u χ) * m χ + d * l χ * m χ = w χ * l χ * m χ) →
    w false = w true

/-- Cancellation of chiral soft obstructions in a product of adjacent-channel ideals Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mixedSoftProductIdeal : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (I J K : Ideal R)
    (x v w : R) (p q a b : ι → R),
    x ∈ J → v * w = x * w →
    (∀ r ∈ I, r * v ∈ J) → (∀ r ∈ I, r * w ∈ K) →
    (∀ i, p i ∈ I * J) → (∀ i, q i ∈ I * K) →
    (∑ i, a i * b i) ∈ I →
    (∑ i, (p i + a i * v) * (q i + b i * w)) ∈ J * K

/-- Simultaneous helicity flips determine one coefficient per disagreement set Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.simultaneousToggleRigidity : Prop :=
  ∀ (a b : ℕ) (f : Finset (Fin a) → Finset (Fin b) → ℂ),
    6 ≤ a + b →
    let ok := fun (i j : ℕ) =>
      2 ≤ i+j ∧ i+j+2 ≤ a+b ∧ 2 ≤ i+(b-j) ∧ i+(b-j)+2 ≤ a+b
    (∀ (s : Finset (Fin a)) (t : Finset (Fin b)) (u : Fin a),
      u ∉ s → ok s.card t.card → ok (s.card+1) t.card →
      f s t = f (insert u s) t) →
    (∀ (s : Finset (Fin a)) (t : Finset (Fin b)) (u : Fin b),
      u ∉ t → ok s.card t.card → ok s.card (t.card+1) →
      f s t = f s (insert u t)) →
    ∃ c : ℂ, ∀ (s : Finset (Fin a)) (t : Finset (Fin b)), ok s.card t.card → f s t = c

/-- Blind BCJ reconstruction removes arbitrary higher powers of planar poles Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindBasisSimpleClearing : Prop :=
  ∀ (R K I W : Type) [CommRing R] [CommRing K] [Fintype W]
    (f : R →+* K) (s : I → R) (V : W → Finset I)
    (m : W → W → K) (A : W → K),
    let D : W → R := fun w => ∏ j ∈ V w, s j
    Function.Injective f →
    (∀ i : I, IsUnit (f (s i))) →
    (∀ i j : I, i ≠ j → ∀ a : R, s i ∣ s j * a → s i ∣ a) →
    (∀ w c : W, f (D w) * m w c ∈ f.range) →
    (∀ i : I, ∃ U : W → W → R,
      (∀ c b : W, i ∈ V b → U c b = 0) ∧
      ∀ w : W, A w = ∑ c : W, ∑ b : W, m w c * f (U c b) * A b) →
    (∀ w : W, ∃ k : ℕ, f ((D w) ^ k) * A w ∈ f.range) →
    ∀ w : W, f (D w) * A w ∈ f.range

/-- Nonnegative logarithmic boundary order of every selected path Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pathNodalOrder : Prop :=
  ∀ (p : List Bool) (a b l : ℤ),
    let m : ℤ := p.length
    let k : ℤ := p.count true
    let v : ℤ := (p.tail.count true : ℤ) + (p.dropLast.count true : ℤ)
    let edges : ℤ := (p.zip p.tail).count (true,true)
    let other : ℤ := (p.zip p.tail).count (false,false)
    let j := a-k+1
    let bound := 2*(a^2+b^2+k*(k-1)+l*(l-1)-2*a*k-2*b*l+k+l-1)
        + a*v-a^2-(k-1)*(v-k)-edges
    3 ≤ m → 0 ≤ a → a ≤ m-1 → 0 ≤ b → 0 ≤ l → 2 ≤ k+l → a+b = k+l-1 →
    0 ≤ bound ∧
    (bound = 0 ↔ (j=0 ∧ k-edges=1) ∨ (j=1 ∧ m-k-other=1))

/-- A full-rank specialization for interpolation on both trivalent chiralities Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pairedChiralInterpolation : Prop :=
  ∀ (K : Type) [Field K] (t a b : ℕ) (z : Fin t → K),
    Function.Injective z → a < t → b < t → 2*(a+b)+3 ≤ 3*t →
    ∃ r s : ℕ, r ≤ a ∧ s ≤ b ∧
    ∀ (w : Fin t → K) (P Q R S : Polynomial K),
      P.natDegree ≤ a → Q.natDegree ≤ a → R.natDegree ≤ b → S.natDegree ≤ b →
      (∀ i, P.eval (z i) = w i ∧ Q.eval (z i) = w i * z i ^ r ∧
        R.eval (z i) = w i * z i ^ s ∧ S.eval (z i) = w i * z i ^ b) →
      ∃ c : K, (∀ i, w i = c) ∧ P = Polynomial.C c ∧
        Q = Polynomial.C c * Polynomial.X ^ r ∧
        R = Polynomial.C c * Polynomial.X ^ s ∧
        S = Polynomial.C c * Polynomial.X ^ b

/-- The fixed-momentum tangent, cubic and polynomial variation at a common spinor-map root Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.commonRootVerticalCubic : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (r : ℂ)
    (p : Fin 2 → Fin 2 → Fin n → ℂ) (A B : Fin 2 → Polynomial ℂ),
    let I := (Finset.univ : Finset (Fin n))
    let l := fun i : Fin n => Polynomial.X - Polynomial.C (z i)
    let H := ∏ i ∈ I, l i
    let w := fun i : Fin n => (r - z i)⁻¹
    let s := fun i j : Fin n =>
      p 0 0 i * p 1 1 j + p 1 1 i * p 0 0 j - p 0 1 i * p 1 0 j - p 1 0 i * p 0 1 j
    let W := fun F : Fin 2 → Polynomial ℂ =>
      (F 0).eval r * (F 1).derivative.eval r - (F 1).eval r * (F 0).derivative.eval r
    Function.Injective z →
    (∀ i : Fin n, r ≠ z i) →
    (∀ a b : Fin 2,
      ∑ i ∈ I, Polynomial.C (p a b i) * ∏ j ∈ I.erase i, l j =
        (Polynomial.X - Polynomial.C r) * (A a * B b)) →
    (∀ i : Fin n, s i i = 0 ∧ ∑ j ∈ I, s i j / (z i - z j) = 0) ∧
    (∀ i : Fin n, ∑ j ∈ I, s i j * (w j - w i) / (z i - z j)^2 = 0) ∧
    (H.eval r)^2 * (∑ i ∈ I, ∑ j ∈ I, s i j * ((w i - w j) / (z i - z j))^3) =
      -2 * W A * W B ∧
    (∀ a b : Fin 2,
      (∑ i ∈ I, Polynomial.C (p a b i) *
        ∑ k ∈ I.erase i, Polynomial.C (-w k) * ∏ j ∈ (I.erase i).erase k, l j) =
      (A a * B b).derivative - Polynomial.C (∑ k ∈ I, w k) * (A a * B b))

/-- Projective invariance of the scattering cubic and obstruction to a second-order lift Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.projectiveCubicObstruction : Prop :=
  ∀ (n : ℕ) (z w : Fin n → ℂ) (s : Fin n → Fin n → ℂ),
    let I := (Finset.univ : Finset (Fin n))
    let tangent := fun v : Fin n → ℂ =>
      ∀ i : Fin n, ∑ j ∈ I, s i j * (v j - v i) / (z i - z j)^2 = 0
    let cubic := fun v : Fin n → ℂ =>
      ∑ i ∈ I, ∑ j ∈ I, s i j * ((v i - v j) / (z i - z j))^3
    Function.Injective z →
    (∀ i j : Fin n, s i j = s j i) →
    (∀ i : Fin n, s i i = 0 ∧ ∑ j ∈ I, s i j = 0) →
    (∀ i : Fin n, ∑ j ∈ I, s i j / (z i - z j) = 0) →
    tangent w →
    ∀ a b c : ℂ,
      let v := fun i : Fin n => w i + (a + b * z i + c * z i ^ 2)
      tangent v ∧ cubic v = cubic w ∧
      (cubic w ≠ 0 → ∀ y : Fin n → ℂ, ∃ i : Fin n,
        ∑ j ∈ I, s i j * ((v i - v j)^2 / (z i - z j)^3 +
           (y j - y i) / (z i - z j)^2) ≠ 0)

/-- Two normalized resultant orders from a common-root first-derivative identity Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.commonRootSectorOrders : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (z : Fin n → K) (s t : Finset (Fin n))
      (w : Fin n → ℕ) (R S ι κ : Type) [Field R] [Field S]
      (a : MvPolynomial ι R →+* Polynomial K) (da : MvPolynomial ι R →+ Polynomial K)
      (b : MvPolynomial κ S →+* Polynomial K) (db : MvPolynomial κ S →+ Polynomial K)
      (u f : MvPolynomial ι R) (v g : MvPolynomial κ S),
    let ok := fun (E σ : Type) [Field E] (p : MvPolynomial σ E →+* Polynomial K)
        (d : MvPolynomial σ E →+ Polynomial K) (r : MvPolynomial σ E) =>
      (∀ c, (p (MvPolynomial.C c)).natDegree = 0 ∧ d (MvPolynomial.C c) = 0) ∧
      (∀ i, (p (MvPolynomial.X i)).natDegree ≤ 1 ∧ (d (MvPolynomial.X i)).natDegree = 0) ∧
      (∀ x y, d (x * y) = d x * p y + p x * d y) ∧
      (∀ x, p x = 0 ↔ r ∣ x) ∧ d r ≠ 0
    let W := fun U : Finset (Fin n) => ∏ i ∈ U, (Polynomial.X - Polynomial.C (z i)) ^ w i
    Function.Injective z → Disjoint s t →
    ok R ι a da u → ok S κ b db v →
    (f.totalDegree < ∑ i ∈ s, w i) ∨ (g.totalDegree < ∑ i ∈ t, w i) →
    W t * a f = W s * b g →
    u ∣ f ∧ v ∣ g ∧ (W t * da f + W s * db g = 0 ↔ u ^ 2 ∣ f ∧ v ^ 2 ∣ g)

/-- The signed resultant derivative at a moving common linear factor Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.transferResultantDerivative : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ) (r t : R)
      (A B U V : Polynomial R),
    t * t = 0 → A.natDegree ≤ k → B.natDegree ≤ k →
    U.natDegree ≤ k+1 → V.natDegree ≤ k+1 →
    Polynomial.resultant
      ((Polynomial.X - Polynomial.C r) * A + Polynomial.C t * U)
      ((Polynomial.X - Polynomial.C r) * B + Polynomial.C t * V) (k+1) (k+1)
    = (-1 : R)^k * t * Polynomial.resultant A B k k *
      (A.eval r * V.eval r - B.eval r * U.eval r)

/-- Blind channel presentations force polynomial map dependence and the moving-root degree bound Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindChannelPolynomialBound : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n d e : ℕ)
      (z w : Fin n → K) (T : Finset (Finset (Fin n))),
    let σ := Sum (Bool × ℕ) (Bool × ℕ)
    let S : Finset σ := ((Finset.univ : Finset Bool) ×ˢ Finset.range (d+1)).image Sum.inl
    let L := fun (r : Bool) (i : Fin n) =>
      ∑ k ∈ Finset.range (d+1), (MvPolynomial.X (Sum.inl (r,k)) : MvPolynomial σ K) *
        MvPolynomial.C (z i ^ k)
    let M := fun (r : Bool) (i : Fin n) =>
      ∑ k ∈ Finset.range (e+1), (MvPolynomial.X (Sum.inr (r,k)) : MvPolynomial σ K) *
        MvPolynomial.C (z i ^ k)
    let B := fun (I : Finset (Fin n)) (r s : Bool) =>
      ∑ i ∈ I, L r i * M s i * MvPolynomial.C (w i)
    let H := fun I => B I false false * B I true true - B I false true * B I true false
    let b := fun (I : Finset (Fin n)) (f g : Polynomial K) =>
      ∑ i ∈ I, f.eval (z i) * g.eval (z i) * w i
    let h := fun I a c p q => b I a p * b I c q - b I a q * b I c p
    let scale := fun t : K => MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
      (fun a => if a ∈ S then MvPolynomial.C t * MvPolynomial.X a else MvPolynomial.X a)
    2 ≤ T.card →
    (∀ I ∈ T, ∀ J ∈ T, I ≠ J → ∃ a a' c p q : Polynomial K,
      a.natDegree ≤ d ∧ a'.natDegree ≤ d ∧ c.natDegree ≤ d ∧
      p.natDegree ≤ e ∧ q.natDegree ≤ e ∧
      h I a c p q * h J a' c p q ≠ h I a' c p q * h J a c p q) →
    ∀ N D : MvPolynomial σ K, D ≠ 0 →
    (∀ I ∈ T, ∀ a ∈ S, ∃ (k : ℕ) (R : MvPolynomial σ K),
      R ≠ 0 ∧ a ∉ R.vars ∧ D ∣ N * (R * (∏ J ∈ T.erase I, H J)^k)) →
    ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ IsRelPrime Q P ∧ N * Q = D * P ∧ Disjoint Q.vars S ∧
      ∀ u v : ℕ,
        (∀ t : K, MvPolynomial.C (t^v) * scale t N * D =
          MvPolynomial.C (t^u) * N * scale t D) →
        (u < v → P = 0) ∧
        ∀ (E : Type) [Field E] (φ : MvPolynomial σ K →+* Polynomial E),
          (∀ c : K, (φ (MvPolynomial.C c)).natDegree = 0) →
          (∀ a : σ, (φ (MvPolynomial.X a)).natDegree ≤ if a ∈ S then 1 else 0) →
          (φ Q).natDegree = 0 ∧ (φ P).natDegree ≤ u-v ∧
          (φ Q ≠ 0 → ∃ f : Polynomial E, φ P = f * φ Q ∧ f.natDegree ≤ u-v)

/-- Two adjacent quartets separate physical channels on an actual spinor-map pencil Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoQuartetChannelPencil : Prop :=
  ∀ (n d e : ℕ) (z : Fin n → ℂ) (I J : Finset (Fin n)),
    5 ≤ n → d + e + 2 = n → 2 ≤ d → 1 ≤ e →
    Function.Injective z →
    2 ≤ I.card → 2 ≤ (Iᶜ : Finset (Fin n)).card →
    2 ≤ J.card → 2 ≤ (Jᶜ : Finset (Fin n)).card →
    J ≠ I → J ≠ Iᶜ →
    let entry := fun (S : Finset (Fin n)) (L M : Polynomial ℂ) =>
      ∑ i ∈ S, L.eval (z i) * M.eval (z i) /
        (∏ j ∈ (Finset.univ.erase i), (z i - z j))
    ∃ (A B U V : Polynomial ℂ) (a b : Fin n),
      A.natDegree + 2 ≤ d ∧ B.natDegree + 1 ≤ d ∧
      U.natDegree ≤ e ∧ V.natDegree ≤ e ∧ a ≠ b ∧
      let L := fun (r : ℂ) => (Polynomial.X - Polynomial.C r) * A
      let R := (Polynomial.X - Polynomial.C (z a)) * B
      let s := fun (S : Finset (Fin n)) (r : ℂ) =>
        entry S (L r) U * entry S R V - entry S (L r) V * entry S R U
      let top := fun (S : Finset (Fin n)) =>
        entry S A U * entry S B V - entry S A V * entry S B U
      top I ≠ 0 ∧ top J ≠ 0 ∧ s I (z a) ≠ 0 ∧ s J (z a) = 0 ∧ s J (z b) ≠ 0 ∧
      s I (z a) * s J (z b) - s I (z b) * s J (z a) ≠ 0

/-- Generic spinor coefficient pencils have nonzero slopes and separated channel roots Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.genericChannelPencilDeterminant : Prop :=
  ∀ (n d e : ℕ) (z : Fin n → ℂ) (I J : Finset (Fin n)),
    5 ≤ n → d + e + 2 = n → 2 ≤ d → 1 ≤ e →
    Function.Injective z →
    2 ≤ I.card → 2 ≤ (Iᶜ : Finset (Fin n)).card →
    2 ≤ J.card → 2 ≤ (Jᶜ : Finset (Fin n)).card →
    J ≠ I → J ≠ Iᶜ →
    let R := MvPolynomial (ℕ × ℕ) ℂ
    let row := fun (t m : ℕ) (i : Fin n) =>
      ∑ k ∈ Finset.range m, (MvPolynomial.X (t,k) : R) * MvPolynomial.C (z i ^ k)
    let B := fun (i : Fin n) =>
      (MvPolynomial.C (z i) - (MvPolynomial.X (4,0) : R)) * row 1 d i
    let entry := fun (S : Finset (Fin n)) (L M : Fin n → R) =>
      ∑ i ∈ S, L i * M i * MvPolynomial.C ((∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹)
    let chan := fun (S : Finset (Fin n)) (L : Fin n → R) =>
      entry S L (row 2 (e+1)) * entry S B (row 3 (e+1)) -
      entry S L (row 3 (e+1)) * entry S B (row 2 (e+1))
    let c := fun (S : Finset (Fin n)) => chan S (fun i => MvPolynomial.C (z i) * row 0 d i)
    let m := fun (S : Finset (Fin n)) => chan S (fun i => -row 0 d i)
    let top := fun (S : Finset (Fin n)) =>
      entry S (row 0 d) (row 2 (e+1)) * entry S (row 1 d) (row 3 (e+1)) -
      entry S (row 0 d) (row 3 (e+1)) * entry S (row 1 d) (row 2 (e+1))
    ∀ (K : Type) [Field K] (φ : R →+* K), Function.Injective φ →
      φ (top I) ≠ 0 ∧ φ (top J) ≠ 0 ∧
      φ (m I) ≠ 0 ∧ φ (m J) ≠ 0 ∧ φ (c I) * φ (m J) - φ (c J) * φ (m I) ≠ 0

/-- Two disjoint proportionality tests determine a quadratic in four vector columns Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoMatchingQuadratic : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (B : (Fin 4 → V) →ₗ[ℂ] (Fin 4 → V) →ₗ[ℂ] ℂ),
    (∀ (u : Fin 4 → V) (a : Fin 4 → ℂ),
       ((u 0 = u 1 ∧ u 2 = u 3) ∨ (u 0 = u 2 ∧ u 1 = u 3)) →
       (∀ i, a i ≠ 0) → B (fun i => a i • u i) (fun i => a i • u i) = 0) →
    ∀ x, B x x = 0

/-- The cokernel of the polynomial determinant differential is the common-factor remainder space Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.determinantTangentRemainder : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n : ℕ) (a b c d : Polynomial K),
    a ≠ 0 → a.natDegree = n → b.natDegree ≤ n → c.natDegree ≤ n → d.natDegree ≤ n →
    let g := EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c d))
    ∀ y : Polynomial K, y.natDegree ≤ 2*n →
      ∃! r : Polynomial K, r.degree < g.degree ∧
        ∃ x w v u : Polynomial K,
          x.natDegree ≤ n ∧ w.natDegree ≤ n ∧ v.natDegree ≤ n ∧ u.natDegree ≤ n ∧
          y - r = a*x + b*w + c*v + d*u

/-- Regular reconstruction and the product pairing from local ordering frames Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.finiteOrderingReconstruction : Prop :=
  ∀ (K B I W : Type) [CommRing K] [CommRing B] [Algebra K B] [Nonempty I] [Fintype W]
      (R : Subring K) (L : I → Subring K) (V : W → Finset I) (D : W → K)
      (p : W → B) (T : B →ₗ[K] K) (A : W → K),
    let m := fun w c => T (p w * p c)
    let col := ∃ v : W → K, ∀ w, A w = ∑ c, m w c * v c
    let weak := col ∧ ∀ w, ∃ k : ℕ, D w ^ k * A w ∈ R
    let reg := fun x : B => ∀ i, ∃ a : W → K, (∀ c, a c ∈ L i) ∧ x = ∑ c, a c • p c
    let eval := fun x : B => ∀ w, T (p w * x) = A w
    let inv := fun U : W → W → K =>
      ∀ w j, ∑ c, m w c * (∑ b, U c b * m b j) = m w j
    let build := fun U : W → W → K => ∑ c, (∑ b, U c b * A b) • p c
    (∀ z, z ∈ R ↔ ∀ i, z ∈ L i) →
    (∀ i w, i ∉ V w → ∃ u : K, u ∈ L i ∧ u * D w = 1) →
    (∀ w c, D w * m w c ∈ R) →
    (∀ x : B, (∀ w, T (p w * x) = 0) → x = 0) →
    (∀ i, ∃ U, inv U ∧ (∀ c b, U c b ∈ L i) ∧ (∀ c b, i ∈ V b → U c b = 0)) →
    (weak ↔ ∃ x, reg x ∧ eval x) ∧
    (weak → (∀ w, D w * A w ∈ R) ∧ ∃! x, eval x) ∧
    (∀ U, inv U → col → ∀ x, eval x →
      build U = x ∧ ∀ y : B, T (x * y) = ∑ c, (∑ b, U c b * A b) * T (p c * y))

/-- Blind presentations on spinor maps give the determinant exception and vanishing at common-root transfers Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindSpinorTransfer : Prop :=
  ∀ (n a b : ℕ) (z : Fin n → ℂ) (T : Finset (Finset (Fin n)))
      (S : Finset (Fin n)) (h v k : ℕ)
      (ι : Type) [Fintype ι] (c : Finset (Fin n) → ι → ℂ)
      (p q : ι → Bool → Fin n → ℕ),
    let σ := Sum (Bool × ℕ) (Bool × ℕ)
    let R := MvPolynomial σ ℂ
    let w := fun i : Fin n => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹
    let L := fun (d : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (d+1), (MvPolynomial.X (Sum.inl (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let M := fun (e : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (e+1), (MvPolynomial.X (Sum.inr (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let B := fun (d e : ℕ) (I : Finset (Fin n)) (r s : Bool) =>
      ∑ i ∈ I, L d r i * M e s i * MvPolynomial.C (w i)
    let H := fun (d e : ℕ) (I : Finset (Fin n)) =>
      B d e I false false * B d e I true true - B d e I false true * B d e I true false
    let D := fun (d e : ℕ) (I : Finset (Fin n)) => (∏ J ∈ T.erase I, H d e J)^k
    let row := fun (u : Bool → Fin n → R) (m : Bool → Fin n → ℕ) =>
      ∏ i : Fin n, u false i ^ m false i * u true i ^ m true i
    let N := fun (d e : ℕ) (x y : ι → Bool → Fin n → ℕ) (I : Finset (Fin n)) =>
      ∑ j : ι, MvPolynomial.C (c I j) * (row (L d) (x j) * row (M e) (y j))
    let compatible := fun (d e : ℕ) (x y : ι → Bool → Fin n → ℕ) =>
      ∀ I ∈ T, ∀ J ∈ T, N d e x y I * D d e J = N d e x y J * D d e I
    let weight := fun (m : Bool → Fin n → ℕ) (i : Fin n) => m false i + m true i
    let line := fun (m : Bool → Fin n → ℕ) =>
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.C (z i) : R)) ^ weight m i
    let piece := fun (I : Finset (Fin n)) (j : ι) =>
      Polynomial.C (MvPolynomial.C (c I j) * (row (L a) (p j) * row (M b) (q j)))
    let Δ : R := MvPolynomial.X (Sum.inr (false,0)) * MvPolynomial.X (Sum.inr (true,1)) -
      MvPolynomial.X (Sum.inr (false,1)) * MvPolynomial.X (Sum.inr (true,0))
    a + b + 3 = n → 1 ≤ a → 1 ≤ b → Function.Injective z → 2 ≤ T.card →
    (∀ I ∈ T, 2 ≤ I.card ∧ 2 ≤ (Iᶜ : Finset (Fin n)).card) →
    (∀ I ∈ T, ∀ J ∈ T, J ≠ Iᶜ) →
    (∀ F : Finset (Fin n) → R,
      (∀ I ∈ T, ∀ J ∈ T, F I * D (a+1) b J = F J * D (a+1) b I) →
      ∀ I ∈ T, D (a+1) b I ≠ 0 ∧ D (a+1) b I ∣ F I * (if b = 1 then Δ ^ ((T.card-1)*k) else 1)) ∧
    (0 < h → 0 < v →
    (∀ j : ι, ∀ i : Fin n,
      weight (p j) i + (if i ∈ S then 0 else h) =
        weight (q j) i + (if i ∈ S then h else 0)) →
    (∀ j : ι, (∑ i : Fin n, weight (p j) i) + v = h * S.card + 2 * (T.card-1) * k) →
    (∀ j : ι, (∑ i : Fin n, weight (q j) i) + v = h * (Sᶜ : Finset (Fin n)).card + 2 * (T.card-1) * k) →
    compatible (a+1) b p q → compatible (b+1) a q p →
    ∀ I ∈ T,
      (∑ j : ι, piece I j * line (p j)) = 0 ∧
      (∑ j : ι, piece I j * line (q j)) = 0)

/-- Reconstruction, product readout and the marked annihilator from one mixed inverse Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.finiteOrderedMarkedReconstruction : Prop :=
  ∀ (R A I W : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Fintype I] [DecidableEq I] [Fintype W]
    (_ : A ≃ₗ[R] (I → R)) (res : A →ₗ[R] R) (p : W → A)
    (b c : I → W) (U : I → I → R),
    (∀ i j, (∑ k, res (p (b i) * p (c k)) * U k j) =
      if i = j then 1 else 0) →
    let readout : A → W → R := fun x w => res (p w * x)
    let lift : (W → R) → A := fun v =>
      ∑ i, (∑ j, U i j * v (b j)) • p (c i)
    let col : (W → R) → Prop := fun v =>
      ∃ z : W → R, ∀ w, v w = ∑ a, res (p w * p a) * z a
    (∀ x, lift (readout x) = x) ∧
    (∀ v, col v ↔ readout (lift v) = v) ∧
    (∀ v, col v → ∀ x, readout x = v ↔ x = lift v) ∧
    (∀ v w, col v → col w →
      res (lift v * lift w) = ∑ i, (∑ j, U i j * v (b j)) * w (c i)) ∧
    (∀ ev : A →ₐ[R] R,
      let z := fun w => ev (p w)
      let E := lift z
      col z ∧ res E = 1 ∧
      (∀ x, res (x * E) = ev x) ∧
      (∀ x, x * E = algebraMap R A (ev x) * E) ∧
      (∀ x, (∀ i : A, ev i = 0 → i * x = 0) ↔
        x = algebraMap R A (res x) * E) ∧
      (ev E = 0 → E * E = 0))

/-- Ordered reconstruction, residue duality and blind-frame regularity over finite critical algebras Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedFiberReconstruction : Prop :=
  ∀ (R K A W I : Type) [CommRing R] [CommRing K] [CommRing A] [Algebra K A]
    [Fintype W] [Fintype I] [DecidableEq I]
    (f : R →+* K) (cap : A →ₗ[K] (I → K)) (ρ : A →ₗ[K] K) (p : W → A),
    Function.Injective cap →
    let m : W → W → K := fun w t => ρ (p w * p t)
    let ord : A → W → K := fun x w => ρ (p w * x)
    let col : (W → K) → Prop := fun v => ∃ c : W → K, ∀ w, v w = ∑ t : W, m w t * c t
    let frame : (I → W) → (I → W) → (I → I → R) → Prop := fun B C U =>
      ∀ i k, (∑ j : I, m (B i) (C j) * f (U j k)) = if i = k then 1 else 0
    (∀ B C U, frame B C U →
      let G : (W → K) → A := fun v => ∑ j : I, (∑ i : I, f (U j i) * v (B i)) • p (C j)
      (∀ v i, ord (G v) (B i) = v (B i)) ∧
      (∀ x, G (ord x) = x) ∧
      (∀ v, col v ↔ ord (G v) = v) ∧
      (∀ v, col v ↔ ∃! x, ord x = v) ∧
      (∀ x y, ρ (x * y) = ∑ j : I, ∑ i : I, ord x (B i) * f (U j i) * ord y (C j)) ∧
      (∀ h : A →ₗ[K] K, ∃! y : A, ∀ x, h x = ρ (x * y))) ∧
    (∀ (S : Type) (s : S → R) (V : W → Finset S) (v : W → K),
      let D : W → R := fun w => ∏ a ∈ V w, s a
      Function.Injective f →
      (∀ a, IsUnit (f (s a))) →
      (∀ a b, a ≠ b → ∀ z : R, s a ∣ s b * z → s a ∣ z) →
      (∀ w c, f (D w) * m w c ∈ f.range) →
      (∀ a, ∃ B C U, frame B C U ∧ ∀ i, a ∉ V (B i)) →
      col v →
      (∀ w, ∃ k : ℕ, f ((D w) ^ k) * v w ∈ f.range) →
      (∀ w, f (D w) * v w ∈ f.range) ∧
      (∀ (x : A), ord x = v → ∀ B C U, frame B C U →
        ∃ c : I → R, f (∏ i : I, D (B i)) • x = ∑ j : I, f (c j) • p (C j)))

/-- Regularized perfect traces detect exactly the scheme restriction to a finite face Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.finiteFaceTraceDetection : Prop :=
  ∀ (K R : Type) [Field K] [CommRing R] [Algebra K R]
    (n m : ℕ) (J : Ideal R) (q h : Fin n → R) (τ : R →ₗ[K] K)
    (p : Fin m → R) (T : Finset (Fin n)),
    let E := fun S : Finset (Fin n) =>
      J ⊔ Ideal.span ((fun i => q i * h i) '' (S : Set (Fin n)))
    let I := E Finset.univ
    let D := I ⊔ Ideal.span (q '' (T : Set (Fin n)))
    let H := ∏ i ∈ T, h i
    (∀ (S : Finset (Fin n)) i, i ∉ S →
      ∀ x : R, q i * h i * x ∈ E S → x ∈ E S) →
    (∀ x : R, (∀ y : R, τ (x * y) = 0) ↔ x ∈ I) →
    (∀ y : R, ∃ c : Fin m → K, y - ∑ a, c a • p a ∈ D) →
    (∀ x : R, (∀ a, τ (H * x * p a) = 0) ↔ x ∈ D) ∧
    (∀ x : R, (∀ i ∈ T, q i * x ∈ I) ↔ ∃ y : R, x - H * y ∈ I)

/-- Simultaneous bases for all products of normal equations in a finite critical algebra Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.simultaneousFaceBases : Prop :=
  ∀ (R A : Type) [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (n m : ℕ)
    (s : Fin n → R) (q h : Fin n → A) (L : Fin m → Finset (Fin n)) (b : Fin m → A),
    (∀ i, s i ∈ Ideal.jacobson (⊥ : Ideal R)) →
    (∀ i, q i * h i = algebraMap R A (s i)) →
    m = Module.finrank R A →
    (∀ (T : Finset (Fin n)) (x : A), ∃ (c : Fin m → R) (d : Fin n → A),
      (∀ j, L j ≠ T → c j = 0) ∧
      x = (∑ j, c j • b j) + ∑ i, (if i ∈ T then q i else h i) * d i) →
    let v := fun (S : Finset (Fin n)) j =>
      (∏ i, if i ∈ S then (if i ∈ L j then h i else 1)
        else (if i ∈ L j then 1 else q i)) * b j
    ∀ S : Finset (Fin n), (∃ B : Module.Basis (Fin m) R A, ⇑B = v S) ∧
      ∀ j, (∏ i ∈ S, q i) * v S j = (∏ i ∈ S ∩ L j, s i) • v ∅ j

/-- The ordered planar-pole module is the double dual of its Parke–Taylor presentation Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedDoubleDual : Prop :=
  ∀ (R K M I W : Type) [CommRing R] [CommRing K] [AddCommGroup M] [Module R M]
      [Fintype I] [Nonempty I] [Fintype W] (f : R →+* K) (s : I → R) (V : W → Finset I)
      (p : W → M) (C : W → M →ₗ[R] R) (m : W → W → K),
    let D := fun w => ∏ i ∈ V w, s i
    let col := fun A : W → K => ∃ v : W → K, ∀ w, A w = ∑ j, m w j * v j
    let pole := fun A : W → K => ∀ w, ∃ k : ℕ, f (D w ^ k) * A w ∈ f.range
    let lift := fun (A : W → K) (x : (M →ₗ[R] R) →ₗ[R] R) =>
      ∀ w, f (x (C w)) = f (D w) * A w
    Function.Injective f →
    (∀ i, IsUnit (f (s i))) →
    (∀ i j, i ≠ j → ∀ a : R, s i ∣ s j * a → s i ∣ a) →
    Submodule.span R (Set.range p) = ⊤ →
    (∀ x : M, (∀ w, C w x = 0) → ∀ t : M →ₗ[R] R, t x = 0) →
    (∀ w j, f (C w (p j)) = f (D w) * m w j) →
    (∀ i, ∃ U : W → W → R,
      (∀ c b, i ∈ V b → U c b = 0) ∧
      ∀ w j, m w j = ∑ c, ∑ b, m w c * f (U c b) * m b j) →
    (∀ A : W → K, (col A ∧ pole A) ↔ ∃! x, lift A x) ∧
    (∀ x, ∃! A, (col A ∧ pole A) ∧ lift A x) ∧
    (∀ (A : W → K) x, lift A x → ∀ (v : W → K), (∀ w, A w = ∑ j, m w j * v j) →
      ∀ t : M →ₗ[R] R, f (x t) = ∑ j, f (t (p j)) * v j)

/-- The common-root substitution and its transverse jet have kernels generated by the resultant and its square Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.spinorResultantKernel : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ),
    let σ := Bool × ℕ
    let R := MvPolynomial σ K
    let row := fun (m : ℕ) (r : Bool) =>
      ∑ j ∈ Finset.range (m+1), Polynomial.C (MvPolynomial.X (r,j) : R) * Polynomial.X ^ j
    let D := Polynomial.resultant (row (d+1) false) (row (d+1) true) (d+1) (d+1)
    let move := fun (r : Bool) =>
      (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial R)) *
        (row d r).map Polynomial.C
    let ψ := MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : K →+* R))
      (fun i : σ => if i.2 ≤ d+1 then (move i.1).coeff i.2
        else Polynomial.C (MvPolynomial.X i : R))
    let ι := TrivSqZeroExt.inlHom (Polynomial R) (Polynomial R)
    let J := fun (s γ : Polynomial R) =>
      MvPolynomial.eval₂Hom (ι.comp (Polynomial.C.comp (MvPolynomial.C : K →+* R)))
        (fun i : σ => ι (ψ (MvPolynomial.X i)) + (DualNumber.eps : DualNumber (Polynomial R)) *
          ι (s * Polynomial.C ((Polynomial.derivative (row d i.1)).coeff i.2) -
            γ * Polynomial.C ((row d i.1).coeff i.2)))
    let W := row d false * Polynomial.derivative (row d true) -
      row d true * Polynomial.derivative (row d false)
    let D₀ := Polynomial.resultant (row d false) (row d true) d d
    Prime D ∧ D.totalDegree = 2*(d+1) ∧
    (∀ P : R, ψ P = 0 ↔ D ∣ P) ∧
    (∀ (m : ℕ) (P : R), D^m ∣ P → P.totalDegree ≤ m*(2*(d+1)) →
      (P.totalDegree < m*(2*(d+1)) → P = 0) ∧ ∃ c : K, P = MvPolynomial.C c * D^m) ∧
    (∀ i : σ, (ψ (MvPolynomial.X i)).natDegree ≤ 1 ∧
      (TrivSqZeroExt.snd (J 1 0 (MvPolynomial.X i))).natDegree = 0) ∧
    (∀ s γ : Polynomial R, (∀ P : R, TrivSqZeroExt.fst (J s γ P) = ψ P) ∧
      J s γ D = (DualNumber.eps : DualNumber (Polynomial R)) * ι ((-1)^d * Polynomial.C D₀ * s * W) ∧
      (∀ P : R, ψ P = 0 → TrivSqZeroExt.snd (J s γ P) = s * TrivSqZeroExt.snd (J 1 0 P)) ∧
      (0 < d → s ≠ 0 → ∀ P : R, J s γ P = 0 ↔ D^2 ∣ P))

/-- Blind spinor-channel presentations separate both branch derivatives at a moving common root Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.physicalChannelFirstJet : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (T : Finset (Finset (Fin n))) (d e : Bool → ℕ),
  5 ≤ n → Function.Injective z → 2 ≤ T.card →
  (∀ I ∈ T, 2 ≤ I.card ∧ 2 ≤ (Iᶜ : Finset (Fin n)).card) →
  (∀ I ∈ T, Iᶜ ∉ T) →
  (∀ s, 2 ≤ d s ∧ 1 ≤ e s ∧ d s + e s + 2 = n) →
  let σ := Sum (Bool × ℕ) (Bool × ℕ)
  let R := MvPolynomial σ ℂ
  let S := fun s => ((Finset.univ : Finset Bool) ×ˢ Finset.range (d s+1)).image
    (Sum.inl : Bool × ℕ → σ)
  let W := fun i => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹
  let L := fun s (r : Bool) (i : Fin n) =>
    ∑ k ∈ Finset.range (d s+1), (MvPolynomial.X (Sum.inl (r,k)) : R) *
      MvPolynomial.C (z i ^ k)
  let M := fun s (r : Bool) (i : Fin n) =>
    ∑ k ∈ Finset.range (e s+1), (MvPolynomial.X (Sum.inr (r,k)) : R) *
      MvPolynomial.C (z i ^ k)
  let B := fun s (I : Finset (Fin n)) (r t : Bool) =>
    ∑ i ∈ I, L s r i * M s t i * MvPolynomial.C (W i)
  let H := fun s I => B s I false false * B s I true true - B s I false true * B s I true false
  let scale := fun s (t : ℂ) => MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* R)
    (fun a => if a ∈ S s then MvPolynomial.C t * MvPolynomial.X a else MvPolynomial.X a)
  ∀ (N : Bool → R) (k v : Bool → ℕ) (A : Finset (Fin n)) (w : Fin n → ℕ),
  let D := fun s => (∏ I ∈ T, H s I) ^ k s
  let U := fun (s : Bool) => if s then Aᶜ else A
  let u := fun s => ∑ i ∈ U s, w i
  (∀ s, 0 < v s) →
  (∀ s, ∀ I ∈ T, ∀ a ∈ S s, ∃ (l : ℕ) (P : R),
    P ≠ 0 ∧ a ∉ P.vars ∧ D s ∣ N s * (P * (∏ J ∈ T.erase I, H s J)^l)) →
  (∀ s (t : ℂ), MvPolynomial.C (t ^ v s) * scale s t (N s) * D s =
    MvPolynomial.C (t ^ u s) * N s * scale s t (D s)) →
  ∀ (E : Type) [Field E] (ρ : Bool → MvPolynomial (ℕ × ℕ) ℂ →+* E),
  (∀ s, Function.Injective (ρ s)) →
  let ι := fun s => (ρ s).comp MvPolynomial.C
  let a := fun s (r : Bool) (j : ℕ) => ρ s (MvPolynomial.X (if r then 1 else 0,j))
  let φ : Bool → R →+* Polynomial E := fun s => MvPolynomial.eval₂Hom (Polynomial.C.comp (ι s))
    (Sum.elim
      (fun p : Bool × ℕ => Polynomial.C (if p.2 = 0 then 0 else a s p.1 (p.2-1)) -
        (Polynomial.X : Polynomial E) * Polynomial.C (if p.2 < d s then a s p.1 p.2 else 0))
      (fun p : Bool × ℕ => Polynomial.C (ρ s (MvPolynomial.X (if p.1 then 3 else 2,p.2)))))
  let Z := fun s => ∏ i ∈ U s, ((Polynomial.X : Polynomial E) - Polynomial.C (ι false (z i))) ^ w i
  (∀ s, φ s (D s) ≠ 0) ∧
  (∃ f : Bool → Polynomial E, ∀ s,
    φ s (N s) = f s * φ s (D s) ∧ (f s).natDegree ≤ u s - v s ∧
      (u s < v s → f s = 0)) ∧
  (Z true * φ false (N false) * φ true (D true) =
   Z false * φ true (N true) * φ false (D false) →
   (∀ s, φ s (N s) = 0) ∧
   ∀ ξ : Bool → σ → E,
     let J := fun s => ∑ a ∈ S s, Polynomial.C (ξ s a) * φ s (MvPolynomial.pderiv a (N s))
     (∃ g : Bool → Polynomial E, ∀ s, J s = g s * φ s (D s) ∧
       (g s).natDegree ≤ u s - (v s + 1) ∧ (u s < v s + 1 → g s = 0)) ∧
     (Z true * J false * φ true (D true) + Z false * J true * φ false (D false) = 0 ↔
       ∀ s, J s = 0))

/-- Ordered gauge inputs give one simply cleared gravity readout and compatible face restrictions Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedGravityCut : Prop :=
  ∀ (R K A W I C : Type) [CommRing R] [CommRing K] [CommRing A] [Algebra K A]
    [Fintype W] [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C]
    (f : R →+* K) (s : C → R) (V : W → Finset C)
    (cap : A →ₗ[K] (I → K)) (res : A →ₗ[K] K) (p : W → A)
    (b c : C → I → W) (U : C → I → I → R),
    let D := fun w => ∏ i ∈ V w, s i
    let G := ∏ i, s i
    let m := fun w z => res (p w * p z)
    let ord := fun x w => res (p w * x)
    let weak := fun v : W → K =>
      (∃ t : W → K, ∀ w, v w = ∑ z, m w z * t z) ∧
      (∀ w, ∃ k : ℕ, f ((D w) ^ k) * v w ∈ f.range)
    let lift := fun a (v : W → K) =>
      ∑ j, (∑ i, f (U a j i) * v (b a i)) • p (c a j)
    Function.Injective cap → Function.Injective f →
    (∀ i, IsUnit (f (s i))) →
    (∀ i j, i ≠ j → ∀ z : R, s i ∣ s j * z → s i ∣ z) →
    (∀ w z, f (D w) * m w z ∈ f.range) →
    (∀ a j, a ∉ V (b a j)) →
    (∀ a i j, (∑ k, m (b a i) (c a k) * f (U a k j)) =
      if i = j then 1 else 0) →
    ∀ v w : W → K, weak v → weak w →
    ∃ (x y : A) (n : R),
      ord x = v ∧ ord y = w ∧
      (∀ a, lift a v = x ∧ lift a w = y) ∧
      f n = f G * res (x * y) ∧
      (∀ a, f n = f G * (∑ j, ∑ i, v (b a i) * f (U a j i) * w (c a j))) ∧
      ∀ (S B : Type) [CommRing S] [CommRing B] [Algebra S B]
        (g : R →+* S) (ρ : B →ₗ[S] S) (q : W → B),
        let spec := fun u t => ∃ r, f r = f G * u ∧ g r = t
        let face := fun (u : W → K) (z : B) => ∀ i, spec (u i) (ρ (q i * z))
        let available := fun h : A => ∃ (d : R) (a : W → R),
          IsUnit (g d) ∧ f d • h = ∑ i, f (a i) • p i
        (∀ i j, spec (m i j) (ρ (q i * q j))) →
        (∀ z, (∀ i, ρ (q i * z) = 0) → z = 0) →
        ((∃ a, IsUnit (g (∏ i, D (b a i)))) ∨ (available x ∧ available y)) →
        (∃! X, face v X) ∧ (∃! Y, face w Y) ∧
        (∀ u Z, face (ord u) Z → ∀ (d : R) (a : W → R),
          f d • u = ∑ i, f (a i) • p i → g d • Z = ∑ i, g (a i) • q i) ∧
        (∀ X Y, face v X → face w Y → g n = ρ (X * Y))

/-- The complete fixed-momentum formal fiber at a simple spinor-map transfer Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.simpleTransferFormalFiber : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (r : ℂ)
    (p : Fin 2 → Fin 2 → Fin n → ℂ) (A B : Fin 2 → Polynomial ℂ)
    (F : Finset (Fin n)) (K : Fin n → Polynomial ℂ),
    let I := (Finset.univ : Finset (Fin n))
    let l := fun i : Fin n => Polynomial.X - Polynomial.C (z i)
    let s := fun i j : Fin n =>
      p 0 0 i * p 1 1 j + p 1 1 i * p 0 0 j - p 0 1 i * p 1 0 j - p 1 0 i * p 0 1 j
    let W := fun T : Fin 2 → Polynomial ℂ =>
      (T 0).eval r * (T 1).derivative.eval r - (T 1).eval r * (T 0).derivative.eval r
    let det := fun (T : Fin 2 → Polynomial ℂ) (i : Fin n) (u : ℂ) =>
      (T 0).eval (z i) * (T 1).eval u - (T 1).eval (z i) * (T 0).eval u
    let v := fun i : Fin n =>
      (∏ j ∈ F, (z i - z j)) / ((r - z i) * ∏ j ∈ F, (r - z j))
    5 ≤ n → F.card = 3 → Function.Injective z →
    (∀ i, r ≠ z i) →
    (∀ d e : Fin 2, ∑ i ∈ I, p d e i = 0) →
    (∀ d e : Fin 2, ∑ i ∈ I, Polynomial.C (p d e i) * ∏ j ∈ I.erase i, l j =
      (Polynomial.X - Polynomial.C r) * (A d * B e)) →
    W A * W B ≠ 0 →
    (∀ i, (K i).natDegree ≤ n - 5 ∧
      ∀ u : ℂ, (u - z i)^2 * (K i).eval u = det A i u * det B i u) →
    (∀ Q : Polynomial ℂ, Q.natDegree ≤ n - 5 →
      ∃ μ : Fin n → ℂ, ∀ j, Q.eval (z j) = ∑ i ∈ I, μ i * (K i).eval (z j)) →
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] (J : Ideal R),
      (∃ N : ℕ, J ^ N = ⊥) →
      ∀ x : Fin n → R, (∀ i, x i ∈ J) →
      (((∀ i ∈ F, x i = 0) ∧
        ∃ u : Fin n → Fin n → R,
          (∀ i j, i ≠ j → (algebraMap ℂ R (z i - z j) + (x i - x j)) * u i j = 1) ∧
          (∀ i, ∑ j ∈ I, s i j • u i j = 0)) ↔
      (∃! t : R, t ∈ J ∧ t^2 = 0 ∧ ∀ i, x i = v i • t))

/-- Signed permutation expansion of the reduced Pfaffian at an open polarization Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Shared.openPfaffianSum : ∀ (R : Type) [CommRing R] (m D : ℕ),
    ((Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R) →
    (Option (Fin m) → Fin D → R) → (Option (Fin m) → Fin D → R) →
    (Option (Fin m) → R) → (Option (Fin m) → Option (Fin m) → R) →
    (Fin m → R) → (Fin D → R) → R :=
  fun R _ m D q p e w r d =>
    let I := Option (Fin m × Bool)
    let L : I → Option (Fin m) := Option.map Prod.fst
    let U : I → Fin D → R := fun a => match a with
      | none => e none
      | some (k,t) => if t then e (some k) else p (some k)
    let B : I → I → R := fun a b => match a with
      | none => 0
      | some (k,t) => if b = some (k,!t) then (if t then d k else -d k) else 0
    let H := fun a b : I => r (L a) (L b) * q (U a) (U b) + B a b
    fun (u : Fin D → R) => ∑ σ : Equiv.Perm I,
      ((Equiv.Perm.sign σ : ℤ) : R) * (w (L (σ none)) * q u (U (σ none))) *
        ∏ k : Fin m, H (σ (some (k,false))) (σ (some (k,true)))

/-- Recovering a rank-two moving face algebra and its first-order product from ordered measurements Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingFaceJetRecovery : Prop :=
  ∀ (R A I : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
      [Fintype I] [DecidableEq I] (P Q : A →ₐ[R] R) (r : R)
      (p : I → A) (d : I → R) (l h : I) (M U : I → I → R) (τ : A →ₗ[R] R),
    let G := fun c : I → R => ∑ i, c i • p i
    let B := fun c : I → R => fun i => ∑ j, M i j * c j
    let N := fun x : I → R => fun i => ∑ j, U i j * x j
    let val := fun x : I → R => ∑ i, N x i * P (p i)
    let jet := fun x : I → R => ∑ i, N x i * d i
    let pair := fun x y : I → R => ∑ i, ∑ j, N x i * N y j * τ (p i * p j)
    r ≠ 0 →
    (∃ a b : A, ∀ z : A, ∃ f g : R, z = f • a + g • b) →
    (∀ z : A, r ∣ Q z - P z) →
    (∀ i, Q (p i) = P (p i) + r * d i) →
    IsUnit (P (p l) * d h - P (p h) * d l) →
    (∀ i j, ∑ k, U i k * M k j = if i = j then 1 else 0) →
    ∃ η : A, P η = 0 ∧ Q η = r ∧ η * η = r • η ∧
      (∀ z : A, ∃! v : R, z = algebraMap R A (P z) + v • η) ∧
      (∀ c, N (B c) = c ∧
        G c = algebraMap R A (val (B c)) + jet (B c) • η) ∧
      (∀ c e, pair (B c) (B e) = τ (G c * G e)) ∧
      (∀ c e, Q (G c) = 0 → Q (G e) = 0 →
        let w := jet (B c) * jet (B e)
        G c * G e = (-r * w) • (η - algebraMap R A r) ∧
        pair (B c) (B e) = -r * w * (τ η - r * τ 1) ∧
        r ^ 2 ∣ pair (B c) (B e) + r * w * τ η)

/-- Regular spinor charts give a common graded lift compatible with both map assignments Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.wardSpinorMonomialLift : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
      (T : Finset (Finset (Fin n))) (x y : Bool → Fin n → A)
      (b : Finset (Fin n) → A),
    let U := Set.range (fun t : Bool × Fin n => x t.1 t.2) ∪
      Set.range (fun t : Bool × Fin n => y t.1 t.2)
    let chart := fun I => Algebra.adjoin ℂ (insert (b I) U)
    let br := fun (X : Bool → Fin n → A) (i j : Fin n) =>
      X false i * X true j - X true i * X false j
    let B := fun (J : Finset (Fin n)) (r t : Bool) => ∑ i ∈ J, x r i * y t i
    let H := fun J => B J false false * B J true true - B J false true * B J true false
    let D := fun I => ∏ J ∈ T.erase I, H J
    5 ≤ n → (∀ i j : Fin n, i ≠ j → {i,j} ∈ T) →
    (∀ I ∈ T, D I * b I = 1) →
    (∀ I ∈ T, ∀ i : Fin n, ∃ j : Fin n, i ≠ j ∧ {i,j} ∈ T.erase I ∧
      ∃ a c : A, a ∈ chart I ∧ c ∈ chart I ∧ br x i j * a = 1 ∧ br y i j * c = 1) ∧
    ∀ (S : Finset (Fin n)) (h v : ℕ) (f : A)
      (L M : A →ₐ[ℂ] A) (G : Fin n → A →ₐ[ℂ] A),
    let V := Bool → Fin n → ℕ
    let wt := fun (p : V) (i : Fin n) => p false i + p true i
    let row := fun (X : Bool → Fin n → A) (p : V) =>
      ∏ i : Fin n, X false i ^ p false i * X true i ^ p true i
    (∀ I ∈ T, f ∈ chart I) →
    (∀ (r : Bool) (i : Fin n),
      L (x r i) = (2:ℂ) • x r i ∧ L (y r i) = y r i ∧
      M (x r i) = x r i ∧ M (y r i) = (2:ℂ) • y r i) →
    (∀ (j : Fin n) (r : Bool) (i : Fin n),
      G j (x r i) = (if i = j then (2:ℂ) else 1) • x r i ∧
      G j (y r i) = (if i = j then (2:ℂ)⁻¹ else 1) • y r i) →
    (2:ℂ)^v • L f = (2:ℂ)^(h*S.card) • f →
    (2:ℂ)^v • M f = (2:ℂ)^(h*(Sᶜ : Finset (Fin n)).card) • f →
    (∀ j : Fin n, (2:ℂ)^(if j ∈ S then 0 else h) • G j f =
      (2:ℂ)^(if j ∈ S then h else 0) • f) →
    ∃ (k : ℕ) (E : Finset (V × V)) (c : Finset (Fin n) → V × V → ℂ),
      (∀ m ∈ E, (∀ i : Fin n, wt m.1 i + (if i ∈ S then 0 else h) =
          wt m.2 i + (if i ∈ S then h else 0)) ∧
        (∑ i, wt m.1 i) + v = h * S.card + 2 * (T.card - 1) * k ∧
        (∑ i, wt m.2 i) + v = h * (Sᶜ : Finset (Fin n)).card + 2 * (T.card - 1) * k) ∧
      (∀ I ∈ T, (∑ m ∈ E, c I m • (row x m.1 * row y m.2)) = D I ^ k * f) ∧
      ∀ (w : Fin n → ℂ),
      let c' := fun I (m : V × V) => c I m * ∏ i, w i ^ wt m.2 i
      ∀ (R F : Type) [CommRing R] [Algebra ℂ R] [CommRing F] [Algebra ℂ F]
        (u t : Bool → Fin n → R) (s : Bool) (ρ : R →ₐ[ℂ] F) (φ : A →ₐ[ℂ] F),
      let C := algebraMap ℂ R
      let p := fun m : V × V => if s then m.2 else m.1
      let q := fun m : V × V => if s then m.1 else m.2
      let r := fun (X : Bool → Fin n → R) (m : V) =>
        ∏ i : Fin n, X false i ^ m false i * X true i ^ m true i
      let N := fun I => ∑ m ∈ E, C (c' I m) * (r u (p m) * r t (q m))
      let P := fun (J : Finset (Fin n)) (a d : Bool) => ∑ i ∈ J, u a i * t d i * C (w i)
      let H' := fun J => P J false false * P J true true - P J false true * P J true false
      let D' := fun I => (∏ J ∈ T.erase I, H' J)^k
      Function.Injective ρ →
      (∀ a i, φ (x a i) = ρ (if s then t a i else u a i) ∧
        φ (y a i) = ρ ((if s then u a i else t a i) * C (w i))) →
      (∀ I ∈ T, ρ (N I) = ρ (D' I) * φ f) ∧
        ∀ I ∈ T, ∀ J ∈ T, N I * D' J = N J * D' I

/-- Generic marked soft vanishing excludes an extreme Ward coefficient at physical degree Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.extremeMarkedWardBound : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n h k : ℕ) (N : Finset (Fin n)),
  let P := (Nᶜ : Finset (Fin n))
  let σ := Fin n × Bool
  let R := MvPolynomial σ K
  let arc := fun i : Fin n => MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C : K →+* R))
    (fun a : σ => Polynomial.C (MvPolynomial.X a : R) *
      (Polynomial.X : Polynomial R) ^ (if a.1 = i then 1 else 0))
  ∀ (F D : R), 5 ≤ n → (h = 1 ∨ h = 2) →
  (F ≠ 0 → h * P.card ≤ k + h * N.card ∧
    F.totalDegree + h * N.card ≤ k + h * P.card) →
  D.totalDegree = 2 * (n-2) → D ∣ F →
  (N.Nonempty → ∀ i ∈ P,
    ¬ (Polynomial.X : Polynomial R)^2 ∣ arc i D) →
  (N.Nonempty → ∀ i ∈ P, ∃ U : R, U ≠ 0 ∧
    ∀ y : σ → K, MvPolynomial.eval y U ≠ 0 →
    ∃ q : Polynomial K, q.eval 0 = 0 ∧
      (arc i F).map (MvPolynomial.eval y) = (Polynomial.X : Polynomial K) ^ h * q) →
  (F ≠ 0 → N.Nonempty → 2 * (n-2) + h * N.card ≤ k) ∧
  (k < min (h*n) (2*(n-2)+h) → F = 0)

/-- Opening an actual even Pfaffian with permutation and metric normalization Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pfaffianOpenRowNormalization : Prop :=
  ∀ (R : Type) [CommRing R] (m : ℕ),
    let I := Option (Fin m × Bool)
    let E := Option I
    let row : Option (Fin m) → Bool → E := fun k b =>
      match k with
      | none => if b then some none else none
      | some i => some (some (i,b))
    ∀ H : E → E → R, (∀ a b, H a b = -H b a) →
      let full := ∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ k : Option (Fin m), H (σ (row k false)) (σ (row k true))
      let scaled := fun (π : Equiv.Perm E) (c : R) =>
        ∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ k : Option (Fin m), c * H (π (σ (row k false))) (π (σ (row k true)))
      let opened := ∑ τ : Equiv.Perm I, ((Equiv.Perm.sign τ : ℤ) : R) *
        H none (some (τ none)) *
        ∏ k : Fin m, H (some (τ (some (k,false)))) (some (τ (some (k,true))))
      full = 2 * ((m : R) + 1) * opened ∧
      (∀ (π : Equiv.Perm E) (c : R), scaled π c =
        ((Equiv.Perm.sign π : ℤ) : R) * c^(m+1) * (2 * ((m : R)+1) * opened)) ∧
      (∀ P : R, IsUnit (2 * ((m : R) + 1)) →
        (full = 2^(m+1) * ((m+1).factorial : R) * P ↔
         opened = 2^m * (m.factorial : R) * P))

/-- The deformed E55 scattering equations, relative residue density and physical square Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.deformedHardCriticalChart : Prop :=
  ∀ (R : Type) [CommRing R] (t x y : R),
    let D := 7*t^2 + 196*t + 1440
    let T := D + 4*t
    let W := t*(t+12)
    let P := fun z : R => (z-2)*(z-3)*(z-4)
    let A := -8*P x + (x-y)*((2*t+72)*(x-3)*(x-4) -
      (6*t+144)*(x-2)*(x-4) + (4*t+80)*(x-2)*(x-3))
    let B := -8*P y + (y-x)*(-(8*t+144)*(y-3)*(y-4) +
      (32*t+512)*(y-2)*(y-4) - (24*t+360)*(y-2)*(y-3))
    let L := D*x - 8*T*(y-1)
    let Q := 8*(y-1)*(T*(y-1)-W)
    let b := fun z : R => (z-2)*(7*t+104)-(z-3)*(7*t+108)
    let a := fun z : R => (z-2)*(2*t+48)-(z-3)*(t+36)+(y-1)*b z
    let η := -20*(y-1)
    let G := -(20*W+T*η)
    let H := 5*(x-y)*P x*P y
    D*A = 2*(a x*L + b x*Q) ∧ D*B = 2*(a y*L + b y*Q) ∧
    a x*b y - b x*a y = D*(x-y) ∧
    (IsUnit (2:R) → IsUnit (5:R) → IsUnit (x-y) → IsUnit D → IsUnit T →
      ((A = 0 ∧ B = 0) ↔ (L = 0 ∧ η*(T*η+20*W) = 0)) ∧
      (A = 0 → B = 0 →
        G*η = 0 ∧ G^2 = -(20*W)*G ∧
        (∀ u v : R, H*G*(u+v*η) = -720*G*u) ∧
        H*G^2 = 14400*W*G ∧
        (t^2 = 0 → 900*x = -(360+t)*η ∧ 6*η^2 = -(t*η) ∧
          G = -(240*t+(1440+200*t)*η) ∧ G^2 = 345600*t*η)))

/-- Exact Laurent precision and sharp recovery thresholds from two scaled ordering matrices Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedLaurentPrecision : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] (f : R →+* K)
    (t : R) (n : ℕ) (a b : Fin n → ℕ)
    (P Q G : Matrix (Fin n) (Fin n) K) (S T : Matrix (Fin n) (Fin n) R),
    Function.Injective f → t ≠ 0 → ¬IsUnit t →
    let Y := P.transpose * G
    let Z := Q.transpose * G
    (∀ i j, f (S i j) = Y i j * (f t) ^ a j) →
    (∀ i j, f (T i j) = Z i j * (f t) ^ b j) →
    (∃ u : R, IsUnit u ∧
      (Y * Q).det * G.det * (f t) ^ ((∑ j, a j) + ∑ j, b j) = f u) →
    IsUnit S.det ∧ IsUnit T.det ∧
    ∀ k : ℕ,
      let silent := fun x : Fin n → R => ∀ i : Fin n, ∃ y : R,
        (f t) ^ k * (∑ j, Y i j * f (x j)) = f (t * y)
      (∀ x, silent x ↔ ∀ j, t ^ (a j + 1 - k) ∣ x j) ∧
      (∀ (J : Finset (Fin n)) (l : ℕ),
        (∀ x, silent x → ∀ j ∈ J, t ^ l ∣ x j) ↔
          ∀ j ∈ J, l ≤ a j + 1 - k)

/-- Scalar and section determination for products with independent or identical face uncertainties Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.finiteFaceProductRecovery : Prop :=
  ∀ (K R : Type) [Field K] [CommRing R] [Algebra K R]
    (n m : ℕ) (J : Ideal R) (q h : Fin n → R) (τ : R →ₗ[K] K)
    (p : Fin (m+1) → R) (T : Finset (Fin n)),
    let E := fun S : Finset (Fin n) =>
      J ⊔ Ideal.span ((fun i => q i * h i) '' (S : Set (Fin n)))
    let I := E Finset.univ
    let D := I ⊔ Ideal.span (q '' (T : Set (Fin n)))
    let H := ∏ i ∈ T, h i
    (∀ (S : Finset (Fin n)) i, i ∉ S →
      ∀ x : R, q i * h i * x ∈ E S → x ∈ E S) →
    (∀ x : R, (∀ y : R, τ (x * y) = 0) ↔ x ∈ I) →
    p 0 = 1 →
    (∀ y : R, ∃ c : Fin (m+1) → K, y - ∑ a, c a • p a ∈ D) →
    ∀ (U V : Ideal R) (x y : R),
      let value := fun a b : R => τ (H * ((x+a) * (y+b)))
      let fixed := ∀ a ∈ U, ∀ b ∈ V, (x+a) * (y+b) - x*y ∈ D
      (fixed ↔ ((∀ a ∈ U, a*y ∈ D) ∧ (∀ b ∈ V, x*b ∈ D) ∧
        (∀ a ∈ U, ∀ b ∈ V, a*b ∈ D))) ∧
      (fixed ↔ ∀ a ∈ U, ∀ b ∈ V, value a b = value 0 0) ∧
      (¬fixed → ∀ z : K, ∃ a ∈ U, ∃ b ∈ V, value a b = z) ∧
      (x = y → U = V → (2 : K) ≠ 0 →
        (fixed ↔ ∀ a ∈ U, value a a = value 0 0))

/-- Allowed ordered poles determine the boundary twist and regularized product trace Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedTwistedTrace : Prop :=
  ∀ (R K A I W : Type) [CommRing R] [CommRing K] [CommRing A] [Algebra R A]
      [Fintype I] [Nonempty I] [DecidableEq I] [Fintype W]
      (f : R →+* K) (s : I → R) (q h : I → A) (V : W → Finset I)
      (p p' : W → A) (τ : A →ₗ[R] R) (m : W → W → K),
    let d := fun S : Finset I => ∏ i ∈ S, s i
    let Q := fun S : Finset I => ∏ i ∈ S, q i
    let H := fun S : Finset I => ∏ i ∈ S, h i
    let presents := fun (X v : W → K) => ∀ w, X w = ∑ j, m w j * v j
    let weak := fun (S : Finset I) (X : W → K) => (∃ v, presents X v) ∧
      ∀ w, ∃ k : ℕ, f (d (S ∩ V w) ^ k) * X w ∈ f.range
    let reads := fun (S : Finset I) (X : W → K) (z : A) =>
      ∀ w, f (d S) * X w = f (τ (H S * z * p w))
    Function.Injective f →
    (∀ i, IsUnit (f (s i))) →
    (∀ i j, i ≠ j → ∀ a : R, s i ∣ s j * a → s i ∣ a) →
    (∀ i, h i * q i = algebraMap R A (s i)) →
    (∀ w, p w = Q (V w)ᶜ * p' w) →
    Submodule.span R (Set.range p) = ⊤ →
    (∀ x : A, (∀ y, τ (x * y) = 0) → x = 0) →
    (∀ t : A →ₗ[R] R, ∃ x : A, ∀ y, τ (x * y) = t y) →
    (∀ w j, f (d Finset.univ) * m w j = f (τ (H Finset.univ * p w * p j))) →
    (∀ i, ∃ U : W → W → R,
      (∀ c b, i ∈ V b → U c b = 0) ∧
      ∀ w j, m w j = ∑ c, ∑ b, m w c * f (U c b) * m b j) →
    (∀ S X, weak S X ↔ ∃! z, reads S X z) ∧
    (∀ S z, ∃! X, weak S X ∧ reads S X z) ∧
    (∀ S X z, reads S X z → reads Finset.univ X (Q Sᶜ * z) ∧
      ∀ w, f (d (S ∩ V w)) * X w ∈ f.range) ∧
    (∀ S T : Finset I, T ⊆ S → ∀ X Y x y v, reads S X x → reads (T ∪ Sᶜ) Y y →
      presents X v → f (d T) * (∑ j, v j * Y j) = f (τ (H T * x * y)))

/-- Blind spinor charts determine polynomial coefficients, resultant orders and adjacent helicity support Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindSpinorSectorOrders : Prop :=
  ∀ (n a b : ℕ) (z : Fin n → ℂ) (T : Finset (Finset (Fin n)))
      (S : Finset (Fin n)) (h k : ℕ)
      (ι : Type) [Fintype ι] (c : Finset (Fin n) → ι → ℂ)
      (p q : ι → Bool → Fin n → ℕ),
    let σ := Sum (Bool × ℕ) (Bool × ℕ)
    let R := MvPolynomial σ ℂ
    let w := fun i : Fin n => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹
    let L := fun (d : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (d+1), (MvPolynomial.X (Sum.inl (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let M := fun (e : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (e+1), (MvPolynomial.X (Sum.inr (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let B := fun (d e : ℕ) (I : Finset (Fin n)) (r s : Bool) =>
      ∑ i ∈ I, L d r i * M e s i * MvPolynomial.C (w i)
    let H := fun (d e : ℕ) (I : Finset (Fin n)) =>
      B d e I false false * B d e I true true - B d e I false true * B d e I true false
    let D := fun (d e : ℕ) (I : Finset (Fin n)) => (∏ J ∈ T.erase I, H d e J)^k
    let row := fun (u : Bool → Fin n → R) (m : Bool → Fin n → ℕ) =>
      ∏ i : Fin n, u false i ^ m false i * u true i ^ m true i
    let N := fun (d e : ℕ) (x y : ι → Bool → Fin n → ℕ) (I : Finset (Fin n)) =>
      ∑ j : ι, MvPolynomial.C (c I j) * (row (L d) (x j) * row (M e) (y j))
    let compatible := fun (d e : ℕ) (x y : ι → Bool → Fin n → ℕ) =>
      ∀ I ∈ T, ∀ J ∈ T, N d e x y I * D d e J = N d e x y J * D d e I
    let weight := fun (m : Bool → Fin n → ℕ) (i : Fin n) => m false i + m true i
    let V := Bool × ℕ
    let F := FractionRing (MvPolynomial V ℂ)
    letI : Field F := inferInstanceAs (Field (FractionRing (MvPolynomial V ℂ)))
    let P := MvPolynomial V F
    letI : CommRing P := inferInstanceAs (CommRing (MvPolynomial V F))
    let freeze : R →+* P := (MvPolynomial.map (algebraMap (MvPolynomial V ℂ) F)).comp
      (MvPolynomial.sumAlgEquiv ℂ V V).toRingEquiv.toRingHom
    let A := fun (m : ℕ) (r : Bool) =>
      ∑ j ∈ Finset.range (m+1), Polynomial.C (MvPolynomial.X (r,j) : P) * Polynomial.X ^ j
    let res := fun d : ℕ => Polynomial.resultant (A (d+1) false) (A (d+1) true) (d+1) (d+1)
    let move : ℕ → Bool → Polynomial (Polynomial P) := fun d r =>
      ((Polynomial.X : Polynomial (Polynomial P)) - Polynomial.C (Polynomial.X : Polynomial P)) *
        (A d r).map (Polynomial.C : P →+* Polynomial P)
    let ψ := fun d : ℕ => MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : F →+* P))
      (fun i : V => if i.2 ≤ d+1 then (move d i.1).coeff i.2 else Polynomial.C (MvPolynomial.X i : P))
    let inc := TrivSqZeroExt.inlHom (Polynomial P) (Polynomial P)
    let jet := fun d : ℕ => MvPolynomial.eval₂Hom
      (inc.comp (Polynomial.C.comp (MvPolynomial.C : F →+* P)))
      (fun i : V => inc (ψ d (MvPolynomial.X i)) + (DualNumber.eps : DualNumber (Polynomial P)) *
        inc (Polynomial.C ((Polynomial.derivative (A d i.1)).coeff i.2)))
    let shape := fun (d m : ℕ) (f : P) =>
      res d ^ h ∣ f ∧ (m < d+2 → f = 0) ∧ (m = d+2 → ∃ r : F, f = MvPolynomial.C r * res d ^ h)
    a + b + 3 = n → 1 ≤ a → 1 ≤ b → Function.Injective z → 2 ≤ T.card →
    (∀ I ∈ T, 2 ≤ I.card ∧ 2 ≤ (Iᶜ : Finset (Fin n)).card) →
    (∀ I ∈ T, ∀ J ∈ T, J ≠ Iᶜ) → (h = 1 ∨ h = 2) →
    (∀ j : ι, ∀ i : Fin n, weight (p j) i + (if i ∈ S then 0 else 2*h) =
        weight (q j) i + (if i ∈ S then 2*h else 0)) →
    (∀ j : ι, (∑ i, weight (p j) i) + 2*h = 2*h*S.card + 2*(T.card-1)*k) →
    (∀ j : ι, (∑ i, weight (q j) i) + 2*h = 2*h*Sᶜ.card + 2*(T.card-1)*k) →
    compatible (a+1) b p q → compatible (b+1) a q p →
    ∃ f g : P,
      (∀ I ∈ T, freeze (N (a+1) b p q I) = freeze (D (a+1) b I) * f ∧
        freeze (N (b+1) a q p I) = freeze (D (b+1) a I) * g ∧
        ψ a (freeze (D (a+1) b I)) ≠ 0 ∧ ψ b (freeze (D (b+1) a I)) ≠ 0) ∧
      res a ∣ f ∧ res b ∣ g ∧
      ∀ (K : Type) [Field K] (ρ τ : P →+* K) (y : Fin n → K),
      let W := fun U : Finset (Fin n) => ∏ i ∈ U, ((Polynomial.X : Polynomial K) - Polynomial.C (y i))^(2*h)
      let t := W Sᶜ * (TrivSqZeroExt.snd (jet a f)).map ρ +
        W S * (TrivSqZeroExt.snd (jet b g)).map τ
      Function.Injective ρ → Function.Injective τ → Function.Injective y →
      (t = 0 ↔ res a ^ 2 ∣ f ∧ res b ^ 2 ∣ g) ∧
      ((h = 2 → t = 0) → shape a S.card f ∧ shape b Sᶜ.card g ∧ (f = 0 ∨ g = 0))

/-- Raw polarized map evaluations force extreme-component Ward injectivity Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.rawExtremeWardInjectivity : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n h k : ℕ) (N : Finset (Fin n))
    (j : Fin n) (z : Fin n → K),
  let P := (Nᶜ : Finset (Fin n))
  let σ := Fin n × Bool
  let τ := Fin n × Bool × Bool × Bool
  let l := fun b : Bool => if b then (0 : K) else 1
  let w := fun b : Bool => if b then (1 : K) else 0
  let sample := fun (L M : Fin n → Bool → K) (E : Fin n → Bool → Bool → K) (a : τ) =>
    if a.2.1 then E a.1 a.2.2.1 a.2.2.2 else L a.1 a.2.2.1 * M a.1 a.2.2.2
  ∀ (F : MvPolynomial σ K) (R : MvPolynomial τ K),
  5 ≤ n → (h = 1 ∨ h = 2) → j ∈ N → Function.Injective z →
  (F ≠ 0 → h * P.card ≤ k + h * N.card ∧
    F.totalDegree + h * N.card ≤ k + h * P.card) →
  (∀ (A : Bool → Polynomial K), (∀ b, (A b).natDegree ≤ n-2) → ∀ v : Bool → K,
    let M := fun (i : Fin n) (b : Bool) => (A b).eval (z i)
    let y := fun a : σ => if a.1 = j then v a.2 else M a.1 a.2
    let E := fun (i : Fin n) (u b : Bool) =>
      if i ∈ N then l u * w b else w u * M i b
    MvPolynomial.eval y F * (∏ i ∈ N, (M i false)^h) =
      MvPolynomial.eval (sample (fun _ => l) M E) R) →
  (∀ i ∈ P, ∀ (x : τ → K) (t : K),
    MvPolynomial.eval (fun a : τ => if a.1 = i ∧ a.2.1 then t * x a else x a) R =
      t^h * MvPolynomial.eval x R) →
  (∀ (r t : K) (B : Bool → Polynomial K), (∀ b, (B b).natDegree ≤ n-3) →
    let L := fun (i : Fin n) (u : Bool) => (z i-r)*l u + t*w u
    let M := fun (i : Fin n) (b : Bool) => (B b).eval (z i)
    ∀ E : Fin n → Bool → Bool → K, (∀ i,
      (∃ a : Bool → K, ∀ u b, E i u b = L i u * a b) ∨
      (∃ a : Bool → K, ∀ u b, E i u b = a u * M i b)) →
    MvPolynomial.eval (sample L M E) R = 0) →
  (F ≠ 0 → 2 * (n-2) + h * N.card ≤ k) ∧
  (k ≤ h * (n-2) → F = 0)

/-- The physical skew entries give a null transverse current in both nodal charts Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pfaffianCurrentFromEntries : Prop :=
  ∀ (R : Type) [CommRing R] (half : R) (m D : ℕ)
    (q : (Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R)
    (p e : Option (Fin m) → Fin D → R) (z w : Option (Fin m) → R)
    (r : Option (Fin m) → Option (Fin m) → R) (x ρ : R) (d : Fin m → R),
    (ρ = 1 ∨ (ρ = 0 ∧ x = 1)) →
    half * 2 = 1 →
    (∀ u v : Fin D → R, q u v = q v u) →
    (∀ a, q (p a) (p a) = 0 ∧ q (p a) (e a) = 0) →
    (∀ a, (x - ρ * z a) * w a = 1) →
    (∀ a, r a a = 0) →
    (∀ a b, a ≠ b → (z a - z b) * r a b = 1) →
    let F := Conway.Shared.openPfaffianSum R m D q p e w r d
    ∃ J : Fin D → R, (∀ u : Fin D → R, F u = q u J) ∧ (((∀ a, q (e a) (e a) = 0) → q J J = 0) ∧
      ∀ P : Fin D → R, (∑ a, p a) = -P →
        (∀ a, (∑ s, r a s * q (p a) (p s)) = ρ * w a * q (p a) P) →
        (∀ k, d k = ρ * w (some k) * q (e (some k)) P -
          ∑ s, r (some k) s * q (e (some k)) (p s)) →
        q P J = 0) ∧
      let I := Option (Fin m × Bool)
      let L : I → Option (Fin m) := Option.map Prod.fst
      let U : I → Fin D → R := fun a => match a with
        | none => e none
        | some (k,t) => if t then e (some k) else p (some k)
      let B : I → I → R := fun a b => match a with
        | none => 0
        | some (k,t) => if b = some (k,!t) then (if t then d k else -d k) else 0
      let row : Option (Fin m) → Bool → Option I := fun k t => match k with
        | none => if t then some none else none
        | some j => some (some (j,t))
      ∀ (u : Fin D → R) (π : Equiv.Perm (Option I)) (s : R),
        let M : Option I → Option I → R := fun a b => match a,b with
          | none, none => 0
          | none, some j => w (L j) * q u (U j)
          | some i, none => -(w (L i) * q u (U i))
          | some i, some j => r (L i) (L j) * q (U i) (U j) + B i j
        (∑ σ : Equiv.Perm (Option I), ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ k : Option (Fin m), s * M (π (σ (row k false))) (π (σ (row k true)))) =
          ((Equiv.Perm.sign π : ℤ) : R) * s^(m+1) * (2 * ((m : R)+1) * q u J)

/-- Physical spectator vectors and the odd CHY block after a momentum deletion Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Shared.chyOddBlock : ∀ (R : Type) [CommRing R] (m D : ℕ),
    ((Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R) →
    (Option (Fin m) → Fin D → R) → (Option (Fin m) → Fin D → R) →
    (Option (Fin m) → Option (Fin m) → R) → (Fin m → R) →
    (Option (Fin m × Bool) → Fin D → R) ×
    (Option (Fin m × Bool) → Option (Fin m × Bool) → R) :=
  fun R _ m D q p e r d =>
    let I := Option (Fin m × Bool)
    let L : I → Option (Fin m) := Option.map Prod.fst
    let U : I → Fin D → R := fun a => match a with
      | none => e none
      | some (k,t) => if t then e (some k) else p (some k)
    let B : I → I → R := fun a b => match a with
      | none => 0
      | some (k,t) => if b = some (k,!t) then (if t then d k else -d k) else 0
    (U,fun a b => r (L a) (L b) * q (U a) (U b) + B a b)

/-- From six seven-gluon coefficients to the moving two-cut gauge section and gravity square Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedHardGaugePair : Prop :=
  ∀ (R B A : Type) [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
      (cap : B →ₗ[R] (Fin 6 → R)) (ρ : B →ₗ[R] R) (b c : Fin 6 → B)
      (U : Fin 6 → Fin 6 → R) (a : Fin 6 → R) (cut : B →ₐ[R] A)
      (t : R) (x y : A) (π τ : A →ₗ[R] R),
    let D := 7*t^2 + 196*t + 1440
    let T := D + 4*t
    let W := t*(t+12)
    let s := algebraMap R A t
    let η := -20*(y-1)
    let G := -(20*algebraMap R A W + algebraMap R A T * η)
    let P := fun z : A => (z-2)*(z-3)*(z-4)
    let H := 5*(x-y)*P x*P y
    let p := fun i => cut (c i)
    let n := fun j => ∑ i, U j i * a i
    let g := ∑ j, n j • c j
    let M := fun i j => τ (p i * p j)
    let dual := fun i => ∑ j, M i j * n j
    let d := 214830*(t+15)^2*(t+16)*(t+18)*(t+20)*(t+24)*(5*t+127)*(11*t+186)*(12*t+173)*(16*t+303)*(27*t+394)
    let l := 8*(13*t+180)
    let r := 16*(5*t+72)
    let N : Fin 6 → R := ![-210*(t+15)*(t+16)*(t+20)*(11*t+186)*(12*t+173)*(27*t+394)*(250563*t^5+27368182*t^4+1186391996*t^3+25482855648*t^2+270829239232*t+1137624967680),
        465*(t+15)^2*(t+24)*(12*t+173)*(16*t+303)*(27*t+394)*(83521*t^5+8755780*t^4+363433776*t^3+7466340096*t^2+75926341888*t+305821839360),
        -21*(t+15)*(5*t+127)*(11*t+186)*(12*t+173)*(31212243*t^6+3275375140*t^5+142495871472*t^4+3288989045120*t^3+42472570013440*t^2+290936785254400*t+825919107072000),
        651*(t+15)*(t+24)*(5*t+127)*(11*t+186)*(12*t+173)*(16*t+303)*(8019*t^5+1118124*t^4+50849040*t^3+1047082240*t^2+10158918400*t+37888512000),
        -155*(t+15)*(5*t+127)*(16*t+303)*(27*t+394)*(1241991*t^6+127530228*t^5+5429354160*t^4+122641473408*t^3+1550080731904*t^2+10393439754240*t+28883673907200),
        -310*(t+16)*(t+20)*(5*t+127)*(11*t+186)*(16*t+303)*(27*t+394)*(8019*t^5+1029366*t^4+46206588*t^3+953187040*t^2+9284952000*t+34726464000)]
    let L : Fin 6 → R := ![-124*(t+15)*(2*t+39),
        -21*(t+16)*(11*t+185),
        -1395*(t+15)*(t+16),
        -45*(t+16)*(27*t+385),
        -147*(t+15)*(t+16),
        -126*(t+15)*(9*t+130)]
    let K : Fin 6 → R := ![248*(t+15)*(t+19),
        21*(t+16)*(11*t+177),
        155*(t+15)*(t+16),
        135*(t+16)*(9*t+131),
        1323*(t+15)*(t+16),
        378*(t+15)*(3*t+44)]
    Function.Injective cap →
    (∀ i k, (∑ j, ρ (b i * c j) * U j k) = if i=k then 1 else 0) →
    IsUnit (2:R) → IsUnit (3:R) → IsUnit (5:R) → IsUnit D → IsUnit T →
    IsUnit (x-y) → IsUnit H → Algebra.adjoin R ({x,y} : Set A) = ⊤ →
    -8*P x + (x-y)*((2*s+72)*(x-3)*(x-4) -
      (6*s+144)*(x-2)*(x-4) + (4*s+80)*(x-2)*(x-3)) = 0 →
    -8*P y + (y-x)*(-(8*s+144)*(y-3)*(y-4) +
      (32*s+512)*(y-2)*(y-4) - (24*s+360)*(y-2)*(y-3)) = 0 →
    π 1 = 0 → π η = 1 → (∀ z, 8*T*τ z = π (H*z)) →
    (y-x)*(2-y)*(x-3)*p 0 = -1 →
    (y-x)*(2-y)*(x-4)*p 1 = 2 →
    IsUnit d → IsUnit l → IsUnit r →
    (∀ i, d*a i = N i) →
    (∀ i, l*(∑ j, M 0 j * U j i) = L i) →
    (∀ i, r*(∑ j, M 1 j * U j i) = K i) →
    3*dual 0 = -128 ∧ dual 1 = 64 ∧
    (∀ z : B, (∀ i, ρ (b i * z) = a i) ↔ z=g) ∧
    (∀ z : A, ∃! fd : R × R, z = algebraMap R A fd.1 + algebraMap R A fd.2 * η) ∧
    45 * cut g = -64 * G ∧
    cut g * η = 0 ∧
    τ (cut g) = -128 ∧
    (∑ i, n i * dual i) = τ (cut g ^ 2) ∧
    9 * τ (cut g ^ 2) = -32768 * W ∧
    (t^2 = 0 → 3 * cut g ^ 2 = 2097152 * s * η ∧ 3 * τ (cut g ^ 2) = -131072 * t)

/-- The fixed-column vertical derivative in the two common-root frames Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.verticalTransferFrame : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (z : Fin n → K) (r : K)
      (A B : Bool → Polynomial K) (S : Finset (Fin n)) (h : ℕ)
      (ι : Type) [Fintype ι] (c : ι → DualNumber K)
      (p q : ι → Bool → Fin n → ℕ),
    let inc := TrivSqZeroExt.inlHom K K
    let jet := fun a b : K => inc a + (DualNumber.eps : DualNumber K) * inc b
    let w := fun i => (r - z i)⁻¹
    let s := ∑ i, w i
    let ℓ := fun i => z i - r
    let V := fun i => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹
    let Z := fun i => jet (z i) (w i)
    let R := jet r s
    let T := fun i => jet (V i) (-(w i * (s - w i)) * V i)
    let eval := fun (C : ι → DualNumber K) (x y : Bool → Fin n → DualNumber K) =>
      TrivSqZeroExt.snd (∑ m, C m * ∏ i, ((x false i ^ p m false i * x true i ^ p m true i) *
        (y false i ^ q m false i * y true i ^ q m true i)))
    let C₀ := fun m => inc (TrivSqZeroExt.fst (c m))
    let X := fun a i => inc ((A a).eval (z i))
    let Y := fun a i => inc (ℓ i * V i * (B a).eval (z i))
    let vertical := eval c X Y
    let moving := eval c (fun a i => (A a).eval₂ inc (Z i))
      (fun a i => (Z i - R) * T i * (B a).eval₂ inc (Z i))
    let left := eval C₀ (fun a i => jet (ℓ i * (A a).eval (z i)) ((A a).derivative.eval (z i)))
      (fun a i => inc (V i * (B a).eval (z i)))
    let right := eval C₀ X (fun a i => jet (ℓ i * V i * (B a).eval (z i))
      (V i * (B a).derivative.eval (z i)))
    let W := fun U : Finset (Fin n) => ∏ i ∈ U, ℓ i ^ h
    Function.Injective z → (∀ i, r ≠ z i) →
    (∀ m i, p m false i + p m true i + (if i ∈ S then 0 else h) =
      q m false i + q m true i + (if i ∈ S then h else 0)) →
    (∀ i, (∏ j ∈ Finset.univ.erase i, (Z i - Z j)) * T i = 1 ∧
      (Z i - R) * T i = inc (ℓ i * V i)) ∧
    W S * (vertical - moving) = W Sᶜ * left + W S * right

/-- Channel-free restriction detects Ward polynomials on every smooth four-dimensional scattering fiber Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.rawWardRestrictionInjective : Prop :=
  ∀ (n h k : ℕ) (z : Fin n → ℂ),
  let τ := Fin n × Bool × Bool × Bool
  let Mat := Bool → Bool → ℂ
  let det := fun M : Mat => M false false * M true true - M false true * M true false
  let raw := fun p : Fin n → Mat =>
    (∀ u b, ∑ i, p i u b = 0) ∧ (∀ i, det (p i) = 0) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, det (p i + p j) / (z i-z j) = 0
  let fits := fun p G : Fin n → Mat => ∀ i, det (G i) = 0 ∧ det (p i + G i) = 0
  let sample := fun (p G : Fin n → Mat) (a : τ) =>
    if a.2.1 then G a.1 a.2.2.1 a.2.2.2 else p a.1 a.2.2.1 a.2.2.2
  let free := fun p : Fin n → Mat =>
    ∀ I : Finset (Fin n), 2 ≤ I.card → 2 ≤ (Iᶜ : Finset (Fin n)).card →
      det (fun u b => ∑ i ∈ I, p i u b) ≠ 0
  ∀ R : MvPolynomial τ ℂ, 5 ≤ n → (h = 1 ∨ h = 2) → k ≤ h * (n-2) + 1 →
  Function.Injective z →
  (∀ p G, raw p → fits p G → ∀ (t : ℂ) (c : Fin n → ℂ),
    MvPolynomial.eval (sample (fun i u b => t * p i u b) (fun i u b => c i * G i u b)) R =
      t^k * (∏ i, c i ^ h) * MvPolynomial.eval (sample p G) R) →
  (∀ p G, raw p → fits p G → ∀ c : Fin n → ℂ,
    MvPolynomial.eval (sample p (fun i u b => G i u b + c i * p i u b)) R =
      MvPolynomial.eval (sample p G) R) →
  (∀ p G, raw p → free p → fits p G → MvPolynomial.eval (sample p G) R = 0) →
  ∀ p G, raw p → fits p G → MvPolynomial.eval (sample p G) R = 0

/-- Regularized Pfaffian of two odd blocks with moving entries Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pfaffianPolarizedCut : Prop :=
  ∀ (R : Type) [CommRing R] (m n D : ℕ)
    (q : (Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R)
    (JL JR : Fin D → R),
    (∀ u v : Fin D → R, q u v = q v u) →
    let A := Option (Fin m × Bool)
    let B := Option (Fin n × Bool)
    let E := A ⊕ B
    let K := Option (Fin m ⊕ Fin n)
    ∀ (L : A → A → R) (U : A → Fin D → R)
      (H : B → B → R) (V : B → Fin D → R),
    (∀ u, (∑ σ : Equiv.Perm A, ((Equiv.Perm.sign σ : ℤ) : R) * q u (U (σ none)) *
        ∏ k : Fin m, L (σ (some (k,false))) (σ (some (k,true)))) = q u JL) →
    (∀ u, (∑ σ : Equiv.Perm B, ((Equiv.Perm.sign σ : ℤ) : R) * q u (V (σ none)) *
        ∏ k : Fin n, H (σ (some (k,false))) (σ (some (k,true)))) = q u JR) →
    let row : K → Bool → E := fun k t => match k with
      | none => if t then Sum.inr none else Sum.inl none
      | some (Sum.inl i) => Sum.inl (some (i,t))
      | some (Sum.inr i) => Sum.inr (some (i,t))
    ∀ (S : Type) [CommRing S] (t : S) (p : S →+* R)
      (M : E → E → S) (d : E → R) (l h c : R),
      p t = 0 →
      (∀ a b, p (M a b) = (d a * d b) * (match a,b with
        | Sum.inl i, Sum.inl j => l * L i j
        | Sum.inr i, Sum.inr j => h * H i j
        | Sum.inl i, Sum.inr j => c * q (U i) (V j)
        | Sum.inr i, Sum.inl j => -(c * q (U j) (V i)))) →
      ∃ G : S,
        (m.factorial : R) * (n.factorial : R) * p G =
          ((m+n+1).factorial : R) * (c * l^m * h^n * (∏ i : E, d i) * (2 * q JL JR)) ∧
        ∀ (T : Type) [CommRing T] (f : S →+* T) (u : T), f t * u = 1 →
          let N : E → E → T := fun a b => match a,b with
            | Sum.inl i, Sum.inl j => u * f (M (Sum.inl i) (Sum.inl j))
            | _,_ => f (M a b)
          f G = (f t)^m * (∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : T) *
            ∏ k : K, N (σ (row k false)) (σ (row k true)))

/-- The signed E55 probe recovery from the gradient diagonal and the reduced hard determinant Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.hardGradientResidue : Prop :=
  ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (t q : R) (x y : A) (π : A →ₗ[R] R),
  let ι := algebraMap R A
  let D := 7*t^2 + 196*t + 1440
  let T := D + 4*t
  let W := t*(t+12)
  let P := fun z : A => (z-2)*(z-3)*(z-4)
  let η := -20*(y-1)
  let H := 5*(x-y)*P x*P y
  let G := -(20*ι W + ι T*η)
  let a := -8*(5*ι t+72)
  let b := 13*ι t+180
  let c := -4*(3*ι t+40)
  let m := -16*(ι t+18)*(x-2)+2*(ι t+36)*(y-2)+(27*ι t+396)*(x-2)*(y-2)
  let n := 32*(ι t+16)*(x-3)-4*(ι t+24)*(y-3)+(52*ι t+736)*(x-3)*(y-3)
  let o := -16*(ι t+15)*(x-4)+2*(ι t+20)*(y-4)-(ι t+20)*(x-4)*(y-4)
  let J := fun i j k l r s : A => 10*(i*r-j*l)+32*(i*s-k*l)+36*(j*s-k*r)
  let Δ := 18*J (a*(x-2)*(y-3)) n (c*(x-4)*(y-3)) (b*(x-2)*(y-4)) (c*(x-3)*(y-4)) o +
    16*J m (a*(x-3)*(y-2)) (b*(x-4)*(y-2)) (b*(x-2)*(y-4)) (c*(x-3)*(y-4)) o +
    5*J m (a*(x-3)*(y-2)) (b*(x-4)*(y-2)) (a*(x-2)*(y-3)) n (c*(x-4)*(y-3))
  IsUnit (2:R) → IsUnit (5:R) → IsUnit D → IsUnit T →
  T*q = -(20*W) → IsUnit H →
  -8*P x + (x-y)*((2*ι t+72)*(x-3)*(x-4) -
    (6*ι t+144)*(x-2)*(x-4) + (4*ι t+80)*(x-2)*(x-3)) = 0 →
  -8*P y + (y-x)*(-(8*ι t+144)*(y-3)*(y-4) +
    (32*ι t+512)*(y-2)*(y-4) - (24*ι t+360)*(y-2)*(y-3)) = 0 →
  π 1 = 0 → π η = 1 → (∀ f : A, ∃ u v : R, f = ι u + v • η) →
  η^2 = q • η ∧ 5*Δ = 128*G ∧
  ∃ (σ : A) (τ : A →ₗ[R] R), H*σ = ι (8*T) ∧
    (∀ (S : Type) [CommRing S] [Algebra R S] (l r : A →ₐ[R] S),
      let a := algebraMap R S t
      let X := l x
      let Y := l y
      let U := r x
      let V := r y
      let ax := (2*a-8*Y+32)*(X+U) - 2*a*Y + 40*Y - 16
      let ay := -2*a*U - 8*U^2 + 40*U - 192
      let bx := 16*a*Y - 16*a - 8*Y^2 + 264*Y - 208
      let byy := (16*a+264)*U + 16*a - (16*a+8*U+192)*(Y+V)
      ax*byy-ay*bx = (X-Y)*l (P x)*(Y-X)*l (P y)*
        (l σ*(l η + r η - algebraMap R S q))) ∧
    (∀ f : A, 8*T*τ f = π (H*f)) ∧
    (∀ ρ : A →ₗ[R] R,
      (∀ f : A, ι (ρ (σ*(η-ι q)*f)) + ρ (σ*f) • η = f) ↔ ρ = τ) ∧
    (∀ z : A, (τ z = 90 ∧ τ (z*η) = 0) ↔ z = G) ∧
    (∀ u v : R, τ (G*(ι u+v • η)) = 90*u) ∧
    τ (G^2) = -1800*W ∧
    (IsUnit (3:R) → ∀ p s z : A,
      (x-y)*(x-3)*(2-y)*p = 1 → (y-x)*(x-4)*(2-y)*s = 2 →
      ((3*τ (z*p) = -128 ∧ τ (z*s) = 64) ↔ H*z = 40*Δ) ∧
      ((3*τ (z*p) = -128 ∧ τ (z*s) = 64) →
        9*τ (z^2) = -32768*W ∧
        (t^2 = 0 → 9*z = 3072*ι t+(18432+2560*ι t)*η ∧
          3*z^2 = 2097152*ι t*η)))

/-- The cleared mixed determinant gives integral trace coordinates and the exact ordered ambiguity ideal Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.dividedOrderingTrace : Prop :=
  ∀ (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (n m : ℕ)
    (s : Fin n → R) (q h : Fin n → A) (L : Fin m → Finset (Fin n)) (b : Fin m → A)
    (τ : A →ₗ[R] R) (p r : Fin m → A) (J : Finset (Fin n)),
    let D := fun S : Finset (Fin n) => ∏ i ∈ S, s i
    let Q := fun S : Finset (Fin n) => ∏ i ∈ S, q i
    let H := fun S : Finset (Fin n) => ∏ i ∈ S, h i
    let M : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => τ (p i * (H J * r j))
    (∀ i, s i ∈ Ideal.jacobson (⊥ : Ideal R)) →
    (∀ i, s i ≠ 0) →
    (∀ i, q i * h i = algebraMap R A (s i)) →
    m = Module.finrank R A →
    (∀ (T : Finset (Fin n)) (x : A), ∃ (c : Fin m → R) (d : Fin n → A),
      (∀ j, L j ≠ T → c j = 0) ∧
      x = (∑ j, c j • b j) + ∑ i, (if i ∈ T then q i else h i) * d i) →
    (∃ u : R, IsUnit u ∧ M.det = u * ∏ j, D (J \ L j)) →
    Function.Bijective (fun x : A => fun i => τ (p i * x)) ∧
    ∀ (V : Finset (Fin n)) (a c : R) (x : A),
      (∀ i, c * D V ∣ a * τ (p i * (H V * x))) ↔ ∃ y : A, a • x = c • (Q V * y)

/-- Ordered Laurent observations determine the weighted intersection of actual face ideals Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.weightedFaceIntersection : Prop :=
  ∀ (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (n m : ℕ)
    (s : Fin n → R) (q h : Fin n → A) (L : Fin m → Finset (Fin n)) (b : Fin m → A)
    (τ : A →ₗ[R] R) (p r : Fin m → A) (J V : Finset (Fin n)) (t : R) (w : Fin n → ℕ),
    let D := fun S : Finset (Fin n) => ∏ i ∈ S, s i
    let H := fun S : Finset (Fin n) => ∏ i ∈ S, h i
    let M : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => τ (p i * (H J * r j))
    let I := fun (T : Finset (Fin n)) (l : ℕ) =>
      Ideal.span (insert (algebraMap R A (t ^ l)) (q '' (T : Set (Fin n))))
    let silent := fun (k : ℕ) (x : A) => ∀ i, t * D V ∣ t^k * τ (p i * (H V * x))
    let prec := fun (k : ℕ) (j : Fin m) => (∑ i ∈ V ∩ L j, w i) + 1 - k
    t ≠ 0 → ¬IsUnit t → (∀ i, 0 < w i) → (∀ i, Associated (s i) (t ^ w i)) →
    (∀ i, s i ∈ Ideal.jacobson (⊥ : Ideal R)) →
    (∀ i, q i * h i = algebraMap R A (s i)) →
    m = Module.finrank R A →
    (∀ (T : Finset (Fin n)) (x : A), ∃ (c : Fin m → R) (d : Fin n → A),
      (∀ j, L j ≠ T → c j = 0) ∧
      x = (∑ j, c j • b j) + ∑ i, (if i ∈ T then q i else h i) * d i) →
    (∃ u : R, IsUnit u ∧ M.det = u * ∏ j, D (J \ L j)) →
    ∃ B : Module.Basis (Fin m) R A,
      (∀ k x, silent k x ↔ ∀ j, t ^ prec k j ∣ B.equivFun x j) ∧
      (∀ T l, (∀ i ∈ T, l ≤ w i) → ∀ x,
        x ∈ I T l ↔ ∀ j, T ⊆ L j → t ^ l ∣ B.equivFun x j) ∧
      (∀ k T l, (∀ i ∈ T, l ≤ w i) →
        ((∀ x, silent k x → x ∈ I T l) ↔ ∀ j, T ⊆ L j → l ≤ prec k j)) ∧
      (∀ k x, (∃ y, silent k y ∧ x-y ∈ I ∅ 1) ↔
        ∀ T ⊆ V, k ≤ ∑ i ∈ T, w i → x ∈ I T 1) ∧
      ∀ k, ∃ φ : A →ₗ[R] ({j : Fin m // k ≤ ∑ i ∈ V ∩ L j, w i} →
        R ⧸ Ideal.span ({t} : Set R)),
        Function.Surjective φ ∧
        ∀ x, φ x = 0 ↔ ∃ y, silent k y ∧ x-y ∈ I ∅ 1

/-- The algebra of balanced word operators and its finite multiplication frames Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.balancedWordFrame : Prop :=
  ∀ (R M N I : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (A : I → Type) [∀ i, CommRing (A i)]
      [∀ i, Algebra R (A i)] (p : ∀ i, M →ₗ[R] A i) (q : ∀ i, N → A i) (μ : M →ₗ[R] M →ₗ[R] N),
    let frame := fun e : M => Function.Surjective (μ e)
    let law := fun (e : M) (m : M →ₗ[R] M →ₗ[R] M) =>
      frame e ∧ ∀ x y, μ e (m x y) = μ x y
    let balanced := fun T : M →ₗ[R] M => ∀ x y, μ (T x) y = μ x (T y)
    (∀ i x y, q i (μ x y) = p i x * p i y) →
    (∀ i, ∃ x, IsUnit (p i x)) →
    (∀ x y, (∀ i, p i x = p i y) → x = y) →
    (∀ x y, (∀ i, q i x = q i y) → x = y) →
    (∀ (B : I → I → Type) [∀ i j, CommRing (B i j)]
       (l : ∀ i j, A i →+* B i j) (r : ∀ i j, A j →+* B i j) (u : ∀ i j, B i j),
      let glue := fun a : ∀ i, A i => ∀ i j, l i j (a i) = r i j (a j)
      let acts := fun (T : M →ₗ[R] M) (a : ∀ i, A i) => ∀ i x, p i (T x) = a i * p i x
      (∀ y : ∀ i, A i, (∀ i j, u i j * l i j (y i) = r i j (y j)) ↔
         ∃ x, ∀ i, p i x = y i) →
      (∀ T, balanced T ↔ ∃! a, glue a ∧ acts T a) ∧
      (∀ a, glue a ↔ ∃! T, balanced T ∧ acts T a) ∧
      (∀ T U a b, acts T a → acts U b → acts (T.comp U) (a * b) ∧ T.comp U = U.comp T)) ∧
    (∀ e, frame e → (∀ i, IsUnit (p i e)) ∧ Function.Bijective (μ e) ∧ ∃! m, law e m) ∧
    (∀ e m, law e m →
      (∀ x, m e x = x) ∧ (∀ x y, m x y = m y x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ i x y, p i e * p i (m x y) = p i x * p i y) ∧
      (∀ T, balanced T ↔ ∃! x, T = m x) ∧
      (∀ x y, m (m x y) = (m x).comp (m y))) ∧
    (∀ e h m n, law e m → law h n →
      let φ := m h
      let ψ := n e
      φ e = h ∧ (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧
      (∀ x y, φ (m x y) = n (φ x) (φ y)) ∧
      (∀ i x, p i e * p i (φ x) = p i h * p i x))

/-- First-word pole locations and both BCJ slots force the bilinear pairing Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.oneSidedBCJRigidity : Prop :=
  ∀ (n : ℕ) (R K I W : Type) [CommRing R] [Field K] [Algebra ℂ K] [Fintype W] [Nonempty I]
      (f : R →+* K) (s : I → R) (V : W → Finset I)
      (ε : R →+* ℂ) (tag : R →+* Polynomial K)
      (scale : K →+* FractionRing (Polynomial K)) (weight : FractionRing (Polynomial K)),
    let L := Fin (n+1)
    let O := Equiv.Perm L
    let D := fun w => ∏ i ∈ V w, s i
    let e := algebraMap ℂ K
    let ψ := algebraMap (Polynomial K) (FractionRing (Polynomial K))
    ∀ (ι : O → W) (m : W → W → K) (c : W → O → K) (a : Option L → L → K) (B₀ : Set (W → K)),
    let col := fun A : W → K => ∃ x : W → K, ∀ w, A w = ∑ j, m w j * x j
    let ins := fun (i : L) (b u : O) =>
      if (∀ x y : L, x ≠ i → y ≠ i → (b x < b y ↔ u x < u y)) then
        a none i + ∑ j : L, if u j < u i then a (some j) i else 0
      else 0
    Function.Injective f →
    (∀ i, IsUnit (f (s i))) →
    (∀ i j, i ≠ j → ∀ x, s i ∣ s j * x → s i ∣ x) →
    (∀ w j, f (D w) * m w j ∈ f.range) →
    (∀ i, ∃ U : W → W → R, (∀ j w, i ∈ V w → U j w = 0) ∧
      ∀ w j, m w j = ∑ x, ∑ y, m w x * f (U x y) * m y j) →
    (∀ A, col A → (∀ w, f (D w) * A w ∈ f.range) →
      ∃ x : O → R, ∀ w, A w = ∑ u, m w (ι u) * f (x u)) →
    (∀ x, scale (f x) = ψ (tag x) ∧ (tag x).eval 0 = e (ε x)) →
    weight ≠ 0 →
    (∀ w b, scale (m w (ι b)) = weight * ψ (Polynomial.C (m w (ι b)))) →
    (∀ w b, scale (c w b) = weight * ψ (Polynomial.C (c w b))) →
    (∀ (i : L) (p : O → Option L → ℂ),
      (∀ w, (∑ b, m w (ι b) * (e (p b none) * a none i +
        ∑ j : L, e (p b (some j)) * a (some j) i)) = 0) →
      ∃ (d : ℕ) (B : Fin d → Finset L) (E : Fin d → L → L → Bool)
        (r : Fin d → O → L) (σ : Fin d → L → ℂ) (A : Fin d → O → ℂ) (l : O → ℂ),
        let J := fun (b : O) (x : L) => l b + ∑ t : Fin d,
          if r t b = x ∧ (∀ u ∈ B t, u ≠ r t b → ∃ v ∈ B t, b v < b u ∧ E t v u = true)
          then A t b * σ t x else 0
        (∀ t (b : O), r t b ∈ B t ∧ ∀ u ∈ B t, b (r t b) ≤ b u) ∧
        (∀ t x y, E t x y = E t y x) ∧
        (∀ t x y, E t x y = true → σ t x = -σ t y) ∧
        (∀ t (b c : O), (∀ x y, x ∉ B t → y ∉ B t → (b x < b y ↔ c x < c y)) → A t b = A t c) ∧
        (∀ b x, (if x = i then p b none else 0) = J b x) ∧
        (∀ (b : O) (x y : L), x ≠ y →
          (if x = i then p b (some y) else if y = i then p b (some x) else 0) =
            J b (if b x < b y then y else x))) →
    (∀ v : W → K, (∀ j, (∑ w, v w * m w j) = 0) → v ∈ Submodule.span K B₀) →
    (∀ b, ∀ v ∈ B₀, (∑ w, v w * c w b) = 0) →
    (∀ w b, ∃ k : ℕ, f (D w ^ k) * c w b ∈ f.range) →
    (∀ (w : W) (i : L) (b : O), (∑ u, c w u * ins i b u) = 0) →
    (∀ (i : L) (p : O → Option L → ℂ),
      (∀ w, (∑ b, m w (ι b) * (e (p b none) * a none i +
        ∑ j : L, e (p b (some j)) * a (some j) i)) = 0) →
      (∀ (b : O) (j : L), j ≠ i → p b (some j) = if b j < b i then p b none else 0) ∧
      (∀ (b : O) (k : Fin n), b i = k.castSucc →
        p b none = p (Equiv.swap k.castSucc k.succ * b) none)) ∧
    ∃ r : ℂ, ∀ w b, c w b = e r * m w (ι b)

/-- The linear resolution determines the alternating BCJ contraction map and its scalar endomorphisms Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.bcjExteriorRigidity : Prop :=
  ∀ (K W : Type) [AddCommGroup K] [Module ℂ K] [AddCommGroup W] [Module ℂ W]
    (r : ℕ) (G : ℕ → Submodule ℂ W) (e : W) (D : K →ₗ[ℂ] Module.End ℂ W),
  let prod := fun l : List K => l.foldr (fun s x => D s x) e
  let B := fun f : K → W => ∃ x ∈ G (r-1), ∀ s, f s = D s x
  let ok := fun P : List K → W =>
    (∀ a b : List K, a.length+b.length+1 = r →
      ∃ f : K →ₗ[ℂ] W, ∀ s, P (a ++ s :: b) = f s) ∧
    (∀ a b : List K, a.length+b.length+2 = r → ∀ s, P (a ++ s :: s :: b) = 0) ∧
    (∀ b : List K, b.length+1 = r → B (fun s => P (s :: b)))
  let image := fun P : List K → W =>
    Submodule.span ℂ {w | ∃ l : List K, l.length = r ∧ P l = w}
  1 ≤ r → e ≠ 0 → G 0 = Submodule.span ℂ {e} →
  (∀ j, j < r → ∀ s x, x ∈ G j → D s x ∈ G (j+1)) →
  (∀ s x, D s (D s x) = 0) →
  (∀ j, j < r → ∀ x ∈ G j, (∀ s, D s x = 0) → x = 0) →
  (∀ j, j+1 < r → ∀ f : K →ₗ[ℂ] W, (∀ s, f s ∈ G (j+1)) →
    (∀ s, D s (f s) = 0) → ∃ x ∈ G j, ∀ s, f s = D s x) →
  (∀ j, j < r → G (j+1) ≤ Submodule.span ℂ {y | ∃ s, ∃ x ∈ G j, D s x = y}) →
  ok prod ∧ image prod = G r ∧
  (∀ P, ok P → (∃! c : ℂ, ∀ l : List K, l.length = r → P l = c • prod l) ∧
    ((∃ l : List K, l.length = r ∧ P l ≠ 0) → image P = G r)) ∧
  (∀ T : Module.End ℂ W, (∀ f, B f → B (T ∘ f)) →
    ∃! c : ℂ, ∀ v ∈ G r, T v = c • v)

/-- Recursive projection of identical Pfaffian copies on every internal edge Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pfaffianTreeProjection : Prop :=
  ∀ (R : Type) [CommRing R] (half : R) (n d : ℕ)
    (C : Fin (n+1) → Finset (Fin (n+1)))
    (T : ∀ i, Fin d → (↥(C i) → Fin d) → R) (H : Fin (n+1) → Fin d → Fin d → R),
    half * 2 = 1 →
    (∀ i j, j ∈ C i → j < i) →
    let V := fun (i : Fin (n+1)) (X : ↥(C i) → Fin d → R) (a : Fin d) =>
      ∑ σ : ↥(C i) → Fin d, T i a σ * ∏ j : ↥(C i), X j (σ j)
    (∀ i, i ≠ Fin.last n →
      ∃ (m D : ℕ) (_ : (Fin D → R) ≃ₗ[R] (Option (Option (Fin d)) → R))
        (q : (Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R)
        (p e : Option (Fin m) → Fin D → R) (z w : Option (Fin m) → R)
        (r : Option (Fin m) → Option (Fin m) → R) (x ρ : R)
        (P N : Fin D → R) (f g : Fin d → Fin D → R)
        (port : Option (Fin m) → Option ↥(C i))
        (h : ↥(C i) → Fin d → Fin D → R)
        (scale s : R) (π : Equiv.Perm (Option (Option (Fin m × Bool)))),
        (∀ u v : Fin D → R, q u v = q v u) ∧
        (∀ a, q (p a) (p a) = 0) ∧
        (ρ = 1 ∨ (ρ = 0 ∧ x = 1)) ∧
        (∀ a, (x - ρ * z a) * w a = 1) ∧
        (∀ a, r a a = 0) ∧
        (∀ a b, a ≠ b → (z a - z b) * r a b = 1) ∧
        (∑ a, p a) = -P ∧
        (∀ a, (∑ b, r a b * q (p a) (p b)) = ρ * w a * q (p a) P) ∧
        q P P = 0 ∧ q P N = 1 ∧ (∀ a, q P (f a) = 0) ∧ (∀ a, q P (g a) = 0) ∧
        (∀ a b, q (g a) (f b) = if a = b then 1 else 0) ∧
        (∀ a b, q (f a) (f b) = H i a b) ∧
        (∀ j, ∃! a, port a = some j) ∧
        (∀ a, port a = none → q (e a) (e a) = 0 ∧ q (p a) (e a) = 0) ∧
        (∀ a j, port a = some j → ∀ k, q (p a) (h j k) = 0) ∧
        (∀ j k l, q (h j k) (h j l) = H j.val k l) ∧
        ∀ (a : Fin d) (σ : ↥(C i) → Fin d),
          let E := fun b => match port b with
            | none => e b
            | some j => h j (σ j)
          let δ := fun k => ρ * w (some k) * q (E (some k)) P -
            ∑ b, r (some k) b * q (E (some k)) (p b)
          let I := Option (Fin m × Bool)
          let L : I → Option (Fin m) := Option.map Prod.fst
          let U : I → Fin D → R := fun b => match b with
            | none => E none
            | some (k,t) => if t then E (some k) else p (some k)
          let B : I → I → R := fun b c => match b with
            | none => 0
            | some (k,t) => if c = some (k,!t) then (if t then δ k else -δ k) else 0
          let row : Option (Fin m) → Bool → Option I := fun k t => match k with
            | none => if t then some none else none
            | some j => some (some (j,t))
          let M : Option I → Option I → R := fun b c => match b,c with
            | none, none => 0
            | none, some j => w (L j) * q (g a) (U j)
            | some l, none => -(w (L l) * q (g a) (U l))
            | some l, some j => r (L l) (L j) * q (U l) (U j) + B l j
          T i a σ = scale * (∑ τ : Equiv.Perm (Option I), ((Equiv.Perm.sign τ : ℤ) : R) *
            ∏ k : Option (Fin m), s * M (π (τ (row k false))) (π (τ (row k true))))) →
    let P := fun (i : Fin (n+1)) (u : R) (v : Fin d → Fin d → R) (M : Fin d → Fin d → R) (a b : Fin d) =>
      M a b + u * (M b a - M a b) - v a b * ∑ k, ∑ l, H i k l * M k l
    let W := fun (i : Fin (n+1)) (Y : ↥(C i) → Fin d → Fin d → R) (a b : Fin d) =>
      ∑ σ : ↥(C i) → Fin d, ∑ τ : ↥(C i) → Fin d,
        T i a σ * T i b τ * ∏ j : ↥(C i), Y j (σ j) (τ j)
    ∃ J : Fin (n+1) → Fin d → R,
      (∀ i, J i = V i (fun j => J j.val)) ∧
      (∀ J' : Fin (n+1) → Fin d → R, (∀ i, J' i = V i (fun j => J' j.val)) → J' = J) ∧
      (∀ i, i ≠ Fin.last n → (∑ a, ∑ b, H i a b * (J i a * J i b)) = 0) ∧
      ∀ (u : Fin (n+1) → R) (v : Fin (n+1) → Fin d → Fin d → R), ∀ D : Fin (n+1) → Fin d → Fin d → R,
        (∀ i, D i = W i (fun j => P j.val (u j.val) (v j.val) (D j.val))) ↔
          D = fun i a b => J i a * J i b

/-- The five-label BCJ and Plücker equations give the unsaturated binary scattering algebra Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fiveWordBinaryChart : Prop :=
  ∀ (R : Type) [CommRing R],
    let F := fun a b c d e p q : R =>
      d*(a+b+d)*p^2 - (a*(a+b+c+d+e)+b*e+c*d+2*d*e)*p*q + e*(a+c+e)*q^2
    (∀ a b c d e p q r h j k : R,
      let L := a+d+e
      let I := a+b+d
      let J := a+c+e
      IsUnit b → IsUnit c → IsUnit L →
      ((a*p+(a+d)*r+L*h = 0 ∧ a*q+(a+e)*j+L*k = 0 ∧
        (b+d)*p-J*q+b*r = 0 ∧ b*h-J*j-(J+d)*k = 0 ∧
        -I*p+(c+e)*q+c*j = 0 ∧ -I*r-(I+e)*h+c*k = 0 ∧
        -h*j-h*q-j*r+k*p-q*r = 0 ∧ -h*q+j*p+j*r+k*p+k*r = 0 ∧
        h*p+h*q+q*r = 0 ∧ -j*p-k*p-k*q = 0 ∧ h*j+j*r+k*r = 0) ↔
       (b*r = -(b+d)*p+J*q ∧ b*L*h = d*I*p-(a+d)*J*q ∧
        c*j = I*p-(c+e)*q ∧ c*L*k = -(a+e)*I*p+e*J*q ∧
        F a b c d e p q = 0))) ∧
    (∀ t u : R, F (-8) (32*(t+16)) (-24*(t+15)) (-6*(t+24)) (4*(t+20))
      2 (2*u-3) = -64*u*((t+20)*(5*t+72)*u-t*(t+12)))

/-- Independent invisible classes from the trace diagonal and nilpotent local restrictions Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.wordSaturationKernel : Prop :=
  ∀ (k A M N C J I T : Type) [Field k] [CommRing A] [Algebra k A]
      [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [AddCommGroup N] [Module A N] [AddCommGroup C] [Module A C] [Module k C]
      [IsScalarTower k A C] [AddCommGroup J] [Module k J] [Fintype T]
      (P : Type) [AddCommGroup P] [Module A P] (B : M →ₗ[A] P)
      (H : I → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
      [∀ i, Module k (H i)] [∀ i, IsScalarTower k A (H i)]
      (τ : A →ₗ[k] k) (F : A ≃ₗ[k] (A →ₗ[k] k))
      (x : T → M) (c : T → C) (W : I → M →ₗ[A] N)
      (π : C →ₗ[k] J) (Q : ∀ i, C →ₗ[A] H i) (σ : ∀ i, H i →ₗ[k] J),
    let test := fun d : M →ₗ[A] A => π (∑ a, (d (x a)) • c a)
    (∀ a b, F a b = τ (b*a)) →
    (∀ i z, σ i (Q i z) = π z) →
    (∀ i, ∃ (n : ℕ) (b : Module.End A (H i)) (v : ℕ → T → N),
        (∀ a, v 0 a = W i (x a)) ∧
        (∀ a, (b ^ n) (Q i (c a)) = 0) ∧
        (∀ r, r < n →
          (∑ a, TensorProduct.tmul A (v r a) (Q i (c a))) =
          ∑ a, TensorProduct.tmul A (v (r+1) a) (b (Q i (c a))))) →
    Function.Surjective (fun d : P →ₗ[A] A => test (d.comp B)) →
    ∃ S : (J →ₗ[k] k) →ₗ[k] M, Function.Injective (fun f => B (S f)) ∧
      (∀ f i, W i (S f) = 0) ∧
      (∀ (f : J →ₗ[k] k) (d : M →ₗ[A] A), τ (d (S f)) = f (test d))

/-- Interior helicity classification from raw Ward evaluation on the scattering quotient Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.criticalSpinorSectorOrders : Prop :=
  ∀ (n a b h : ℕ) (z : Fin n → ℂ) (T : Finset (Finset (Fin n))) (S : Finset (Fin n)),
    let O := MvPolynomial (Option (Bool × Bool × Fin n)) ℂ
    let u := fun (r : Bool) (i : Fin n) => (MvPolynomial.X (some (false,r,i)) : O)
    let v := fun (r : Bool) (i : Fin n) => (MvPolynomial.X (some (true,r,i)) : O)
    let br := fun (x : Bool → Fin n → O) (i j : Fin n) =>
      x false i * x true j - x true i * x false j
    let B := fun (I : Finset (Fin n)) (r s : Bool) => ∑ i ∈ I, u r i * v s i
    let H := fun I => B I false false * B I true true - B I false true * B I true false
    let J := Ideal.span (
      Set.range (fun k : Bool × Bool => B Finset.univ k.1 k.2) ∪
      Set.range (fun i : Fin n => ∑ j ∈ Finset.univ.erase i,
        br u i j * br v i j * MvPolynomial.C ((z i - z j)⁻¹)) ∪
      {(∏ I ∈ T, H I) * MvPolynomial.X none - 1})
    let Q := O ⧸ J
    let π := Ideal.Quotient.mk J
    let x := fun r i => π (u r i)
    let y := fun r i => π (v r i)
    let coords := Set.range (fun k : Bool × Fin n => x k.1 k.2) ∪
      Set.range (fun k : Bool × Fin n => y k.1 k.2)
    let σ := Sum (Bool × ℕ) (Bool × ℕ)
    let R := MvPolynomial σ ℂ
    let w := fun i : Fin n => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹
    let L := fun (d : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (d+1), (MvPolynomial.X (Sum.inl (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let M := fun (e : ℕ) (r : Bool) (i : Fin n) =>
      ∑ l ∈ Finset.range (e+1), (MvPolynomial.X (Sum.inr (r,l)) : R) * MvPolynomial.C (z i ^ l)
    let V := Bool × ℕ
    let F := FractionRing (MvPolynomial V ℂ)
    letI : Field F := inferInstanceAs (Field (FractionRing (MvPolynomial V ℂ)))
    let P := MvPolynomial V F
    letI : CommRing P := inferInstanceAs (CommRing (MvPolynomial V F))
    let freeze : R →+* P := (MvPolynomial.map (algebraMap (MvPolynomial V ℂ) F)).comp
      (MvPolynomial.sumAlgEquiv ℂ V V).toRingEquiv.toRingHom
    let K := FractionRing R
    letI : Field K := inferInstanceAs (Field (FractionRing R))
    let γ := algebraMap R K
    let swap : R →+* R := (MvPolynomial.rename (Equiv.sumComm V V)).toRingHom
    let A := fun (m : ℕ) (r : Bool) =>
      ∑ j ∈ Finset.range (m+1), Polynomial.C (MvPolynomial.X (r,j) : P) * Polynomial.X ^ j
    let res := fun d : ℕ => Polynomial.resultant (A (d+1) false) (A (d+1) true) (d+1) (d+1)
    let move : ℕ → Bool → Polynomial (Polynomial P) := fun d r =>
      ((Polynomial.X : Polynomial (Polynomial P)) - Polynomial.C (Polynomial.X : Polynomial P)) *
        (A d r).map (Polynomial.C : P →+* Polynomial P)
    let ψ := fun d : ℕ => MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : F →+* P))
      (fun i : V => if i.2 ≤ d+1 then (move d i.1).coeff i.2 else Polynomial.C (MvPolynomial.X i : P))
    let inc := TrivSqZeroExt.inlHom (Polynomial P) (Polynomial P)
    let jet := fun d : ℕ => MvPolynomial.eval₂Hom
      (inc.comp (Polynomial.C.comp (MvPolynomial.C : F →+* P)))
      (fun i : V => inc (ψ d (MvPolynomial.X i)) + (DualNumber.eps : DualNumber (Polynomial P)) *
        inc (Polynomial.C ((Polynomial.derivative (A d i.1)).coeff i.2)))
    let shape := fun (d m : ℕ) (f : P) =>
      res d ^ h ∣ f ∧ (m < d+2 → f = 0) ∧ (m = d+2 → ∃ r : F, f = MvPolynomial.C r * res d ^ h)
    a + b + 3 = n → 1 ≤ a → 1 ≤ b → (h = 1 ∨ h = 2) → Function.Injective z →
    2 ≤ T.card → (∀ I ∈ T, 2 ≤ I.card ∧ 2 ≤ Iᶜ.card) →
    (∀ I ∈ T, ∀ J ∈ T, J ≠ Iᶜ) → (∀ i j : Fin n, i ≠ j → {i,j} ∈ T) →
    let V₀ := Bool → Bool → Fin n → Q
    let k := fun r s i => x r i * y s i
    let valid := fun (e : V₀) => ∀ i,
      e false false i * e true true i - e false true i * e true false i = 0 ∧
      (k false false i + e false false i) * (k true true i + e true true i) -
        (k false true i + e false true i) * (k true false i + e true false i) = 0
    let chart := fun I => Algebra.adjoin ℂ (insert (π (H I * MvPolynomial.X none)) coords)
    let ref := fun (v : Bool → Fin n → Q) => ∀ i,
      if i ∈ S then y false i * v true i - y true i * v false i = 1
      else v false i * x true i - v true i * x false i = 1
    let pol := fun (v : Bool → Fin n → Q) (r s : Bool) (i : Fin n) =>
      if i ∈ S then x r i * v s i else v r i * y s i
    ∀ G : V₀ → Q,
    (∀ e, valid e → ∀ I ∈ T, (∀ r s i, e r s i ∈ chart I) → G e ∈ chart I) →
    (∀ e, valid e → ∀ c : Fin n → Q,
      G (fun r s i => e r s i + c i * k r s i) = G e) →
    (∀ e e', valid e → valid e' → ∀ (g : Q →ₐ[ℂ] Q) (t : ℂ) (l : Fin n → ℂ),
      t ≠ 0 → (∀ i, l i ≠ 0) →
      (∀ r s i, g (k r s i) = t • k r s i ∧ g (e r s i) = l i • e' r s i) →
      g (G e) = (t^(h*(n-2)) * ∏ i, l i ^ h) • G e') →
    (∃ v, ref v) ∧
    ∃ f : Q, (∀ v, ref v → G (pol v) = f) ∧
    ∃ p q : P, res a ∣ p ∧ res b ∣ q ∧
    ∃ ρ τ : P →+* K,
      let represents := fun (d e : ℕ) (s : Bool) (η : P →+* K) (j : P) =>
        let coord := fun φ : Q →+* K =>
          (∀ c : ℂ, φ (algebraMap ℂ Q c) = η (freeze (MvPolynomial.C c))) ∧
          (∀ r i, φ (x r i) = η (freeze (if s then M e r i else L d r i)) ∧
            φ (y r i) = η (freeze ((if s then L d r i else M e r i) * MvPolynomial.C (w i))))
        (∃! φ : Q →+* K, coord φ) ∧ ∀ φ : Q →+* K, coord φ → φ f = η j
      let W := fun U : Finset (Fin n) => ∏ i ∈ U,
        ((Polynomial.X : Polynomial K) - Polynomial.C (ρ (freeze (MvPolynomial.C (z i)))))^(2*h)
      let t := W Sᶜ * (TrivSqZeroExt.snd (jet a p)).map ρ +
        W S * (TrivSqZeroExt.snd (jet b q)).map τ
      Function.Injective ρ ∧ Function.Injective τ ∧
      (∀ v : R, ρ (freeze v) = γ v) ∧ (∀ v : R, τ (freeze v) = γ (swap v)) ∧
      represents (a+1) b false ρ p ∧ represents (b+1) a true τ q ∧
      (t = 0 ↔ res a ^ 2 ∣ p ∧ res b ^ 2 ∣ q) ∧
      ((h = 2 → t = 0) → shape a S.card p ∧ shape b Sᶜ.card q ∧ (p = 0 ∨ q = 0)) ∧
      (2 ≤ b → ∃ u v : P,
        let t' := W Sᶜ * (TrivSqZeroExt.snd (jet (a+1) u)).map ρ +
          W S * (TrivSqZeroExt.snd (jet (b-1) v)).map τ
        represents (a+2) (b-1) false ρ u ∧ represents b (a+1) true τ v ∧ ρ p = τ v ∧
        ((h = 2 → t = 0 ∧ t' = 0) →
          (S.card ≠ a+2 → p = 0) ∧
          (S.card = a+2 → ∃ c : ℂ, ρ p = γ (MvPolynomial.C c) *
            ρ (res a ^ h) * τ (res (b-1) ^ h))))

/-- The Arnold and single-row Plücker identities imply every flag Segre exchange Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.bcjFlagSegre : Prop :=
  ∀ (α K R : Type) [AddCommGroup K] [CommRing R] (u v : α)
    (e : α → α → K) (P : List K → R),
  let L := fun a : List (α × α × α) => a.map (fun t => e t.1 t.2.1)
  let M := fun a : List (α × α × α) => a.map (fun t => e t.1 t.2.2)
  let old := fun a : List (α × α × α) => (a.map Prod.fst) ++ [u,v]
  let flag := fun a : List (α × α × α) =>
    ∀ (b c : List (α × α × α)) (x i j : α), a = b ++ (x,i,j) :: c → i ∈ old c ∧ j ∈ old c
  (∀ i j, e i j = e j i) → (∀ i, e i i = 0) → e u v = 0 →
  (∀ (a b : List K) (x y : K), P (a ++ (x-y) :: b) = P (a ++ x :: b) - P (a ++ y :: b)) →
  (∀ (a b : List K) (x y : K), P (a ++ x :: y :: b) = -P (a ++ y :: x :: b)) →
  (∀ (a b c : List K) (x i j : α), P (a ++ (e x i-e i j) :: (b ++ (e x j-e i j) :: c)) = 0) →
  (∀ (a b : List K) (x y : K), P (x::a) * P (y::b) =
    P (y::a) * P (x::b) + ∑ t : Fin b.length,
      P (b.get t :: a) * P (y :: (b.take t.val ++ x :: b.drop (t.val+1)))) →
  (∀ (a b : List K) (x i j : α),
                 let X := e x i-e i j
                 let Y := e x j-e i j
                 P (X::a) * P (Y::b) = P (Y::a) * P (X::b)) ∧
  (∀ f, flag f → ∀ i ∈ old f, ∀ j ∈ old f, ∀ a b : List K,
    P (a ++ e i j :: (L f ++ b)) = 0 ∧ P (a ++ e i j :: (M f ++ b)) = 0) ∧
  (∀ f, flag f → ∀ a b c d : List K, P (a ++ L f ++ b) * P (c ++ M f ++ d) =
    P (a ++ M f ++ b) * P (c ++ L f ++ d))

/-- Signed physical Pfaffian restriction from the moving scattering chart Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.physicalPfaffianRestriction : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] (φ : S →+* R) (m n D : ℕ)
    (Q : (Fin D → S) →ₗ[S] (Fin D → S) →ₗ[S] S)
    (q : (Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R)
    (p e : Option (Fin m) → Fin D → S) (k u : Option (Fin n) → Fin D → S)
    (x : Option (Fin m) → S) (y : Option (Fin n) → S)
    (a : Option (Fin m) → Option (Fin m) → S)
    (b : Option (Fin n) → Option (Fin n) → S)
    (c : Option (Fin m) → Option (Fin n) → S)
    (t V h iL iR iG : S),
    φ t = 0 → h * 2 = 1 → iL * (m.factorial : S) = 1 →
    iR * (n.factorial : S) = 1 → iG * ((m+n+1).factorial : S) = 1 →
    (∀ v w, Q v w = Q w v) → (∀ v w, q v w = q w v) →
    (∀ v w, φ (Q v w) = q (φ ∘ v) (φ ∘ w)) →
    (∀ i, Q (p i) (p i) = 0 ∧ Q (p i) (e i) = 0 ∧ Q (e i) (e i) = 0) →
    (∀ j, Q (k j) (k j) = 0 ∧ Q (k j) (u j) = 0 ∧ Q (u j) (u j) = 0) →
    (∑ i, p i) + ∑ j, k j = 0 →
    (∀ i, a i i = 0) → (∀ j, b j j = 0) →
    (∀ i i', i ≠ i' → (x i - x i') * a i i' = 1) →
    (∀ j j', j ≠ j' → (y j - y j') * b j j' = 1) →
    (∀ i j, (t * x i - y j) * c i j = 1) →
    (∀ i, (∑ v, a i v * Q (p i) (p v)) + t * ∑ j, c i j * Q (p i) (k j) = 0) →
    (∀ j, (∑ v, b j v * Q (k j) (k v)) - ∑ i, c i j * Q (k j) (p i) = 0) →
    let dl := fun i : Fin m => -(∑ v, a (some i) v * Q (e (some i)) (p v)) -
      t * ∑ j, c (some i) j * Q (e (some i)) (k j)
    let dr := fun j : Fin n => -(∑ v, b (some j) v * Q (u (some j)) (k v)) +
      ∑ i, c i (some j) * Q (u (some j)) (p i)
    let L := Conway.Shared.chyOddBlock S m D Q p e a dl
    let H := Conway.Shared.chyOddBlock S n D Q k u b dr
    let A := Option (Fin m × Bool)
    let B := Option (Fin n × Bool)
    let E := A ⊕ B
    let K := Option (Fin m ⊕ Fin n)
    let row : K → Bool → E := fun k t => match k with
      | none => if t then Sum.inr none else Sum.inl none
      | some (Sum.inl i) => Sum.inl (some (i,t))
      | some (Sum.inr i) => Sum.inr (some (i,t))
    let cross := fun (i : A) (j : B) =>
      c (i.map Prod.fst) (j.map Prod.fst) * Q (L.1 i) (H.1 j)
    let P := ∑ i, φ ∘ p i
    let WL := Conway.Shared.openPfaffianSum R m D q (fun i => φ ∘ p i) (fun i => φ ∘ e i)
      (fun _ => 1) (fun i j => φ (a i j)) (φ ∘ dl)
    let WR := Conway.Shared.openPfaffianSum R n D q (fun j => φ ∘ k j) (fun j => φ ∘ u j)
      (fun j => φ (c none j)) (fun i j => φ (b i j)) (φ ∘ dr)
    let sign := fun (r : ℕ) => (-1 : S)^(Nat.choose (r+1) 2)
    let γ := fun (r : ℕ) => sign r * (-2 : S)^r
    let l := γ m * sign m * h^m * iL
    let r := γ n * sign n * (-1 : S)^n * V * h^n * iR
    let g := γ (m+n) * sign m * sign n * (-1 : S)^((m+1)*n + m+2) *
      V * h^(m+n+1) * iG
    let reg := fun F : Polynomial S =>
      ∀ (T : Type) [CommRing T] (a : Polynomial S →+* T) (z : T), a Polynomial.X * z = 1 →
        let f := a.comp Polynomial.C
        let M : E → E → T := fun i j => match i,j with
          | Sum.inl s, Sum.inl v => z * f (L.2 s v)
          | Sum.inr s, Sum.inr v => f (H.2 s v)
          | Sum.inl s, Sum.inr v => f (cross s v)
          | Sum.inr s, Sum.inl v => -f (cross v s)
        a F = (a Polynomial.X)^m * (∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : T) *
          ∏ i : K, M (σ (row i false)) (σ (row i true)))
    ∃ (X Y : Fin D → R) (G : S) (F : Polynomial S),
      reg F ∧ (∀ F', reg F' → F' = F) ∧ G = g * F.eval t ∧
      q P P = 0 ∧ q P X = 0 ∧ q P Y = 0 ∧ q X X = 0 ∧ q Y Y = 0 ∧
      (∀ v, q v X = φ l * WL v) ∧ (∀ v, q v Y = φ r * WR v) ∧
      φ G = (-1 : R)^m * q X Y ∧
      (∀ (i : Fin m), m = 1 → x none = 0 → x (some i) = 1 →
        ∀ v, q v P = 0 →
          let p₁ := φ ∘ p none
          let p₂ := φ ∘ p (some i)
          let e₁ := φ ∘ e none
          let e₂ := φ ∘ e (some i)
          q v X = q e₁ e₂ * (q v p₁ - q v p₂) +
            q e₂ v * (q e₁ p₂ - q e₁ (-P)) + q v e₁ * (q e₂ (-P) - q e₂ p₁)) ∧
      (∀ (T : Type) [CommRing T] (f : S →+* T) (z : T), f t * z = 1 →
        let M : E → E → T := fun i j => match i,j with
          | Sum.inl s, Sum.inl v => z * f (L.2 s v)
          | Sum.inr s, Sum.inr v => f (H.2 s v)
          | Sum.inl s, Sum.inr v => f (cross s v)
          | Sum.inr s, Sum.inl v => -f (cross v s)
        let D0 := fun τ : Equiv.Perm E =>
          ∑ σ : Equiv.Perm E, ((Equiv.Perm.sign σ : ℤ) : T) *
            ∏ i : K, M (τ (σ (row i false))) (τ (σ (row i true)))
        f G = f g * (f t)^m * D0 1 ∧
        ∀ (i : Fin m) (j : Fin n) (C : Matrix (Fin (m-1) ⊕ Fin (n-1)) Unit S),
          i.val = 0 → j.val = 0 → x none = 0 → x (some i) = 1 →
          V = y (some j) * (y (some j) - y none) →
          let Ls := List.ofFn (fun s : Fin m => ((Sum.inl (some (s,false)) : E), (Sum.inl (some (s,true)) : E)))
          let Rs := List.ofFn (fun s : Fin n => ((Sum.inr (some (s,false)) : E), (Sum.inr (some (s,true)) : E)))
          let la := (Sum.inl none : E)
          let rb := (Sum.inr none : E)
          let zip := fun v : List (E × E) => v.flatMap (fun h => [h.1,h.2])
          let lp := Ls.map Prod.fst
          let le := Ls.map Prod.snd
          let rp := Rs.map Prod.fst
          let re := Rs.map Prod.snd
          let Δ := Matrix.fromBlocks (1 : Matrix Unit Unit S) 0 C
            (Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin (m-1) => t)) 0 0
              (1 : Matrix (Fin (n-1)) (Fin (n-1)) S))
          let anchor := fun (i j k : ℕ) (u v : S) => (-1 : S)^(i+j+k) * u * v * (v-u)
          let pref := fun (i j : ℕ) (w : S) => (-1 : S)^(i+j) * (-w)
          let sg := fun τ : Equiv.Perm E => ((Equiv.Perm.sign τ : ℤ) : S)
          let Y := y (some j)
          let byInv := -c none none
          ∃ τ σ ρ : Equiv.Perm E,
            (lp ++ rp ++ [la] ++ le ++ [rb] ++ re).map τ = [la,rb] ++ zip Ls ++ zip Rs ∧
            (lp ++ [la] ++ le ++ [rb]).map σ = [rb,la] ++ zip Ls ∧
            (rp ++ [la,rb] ++ re).map ρ = [la,rb] ++ zip Rs ∧
            (∀ W w : S, W * w = 1 → (1-w) * l =
              γ m * h^m * iL * anchor 1 2 (m+2) 1 W * pref 1 (m+2) w * w * sg σ) ∧
            r = γ n * h^n * iR * anchor 1 2 3 (y none) Y * pref 1 2 byInv * sg ρ ∧
            f G = f (γ (m+n) * h^(m+n+1) * iG * Δ.det * t *
              anchor 1 (m+2) (m+3) (y none) Y * pref 1 (m+2) byInv) * D0 τ.symm) ∧
      ∀ (d : ℕ) (_ : (Fin D → R) ≃ₗ[R] (Option (Option (Fin d)) → R))
        (N : Fin D → R) (f g : Fin d → Fin D → R),
        q P N = 1 → (∀ i, q P (f i) = 0) → (∀ i, q P (g i) = 0) →
        (∀ i j, q (g i) (f j) = if i = j then 1 else 0) →
        let J := fun i => q (g i) X
        let W := fun i => q (f i) Y
        let Z := ∑ i, ∑ j, q (f i) (f j) * (J i * J j)
        φ G = (-1 : R)^m * ∑ i, J i * W i ∧
        ∀ (α β : R), φ G ^ 2 =
          ∑ i, ∑ j, (J i * J j + α * (J j * J i - J i * J j) - β * q (g i) (g j) * Z) *
            (W i * W j)

/-- The moving word equation and gradient chart represent the same algebra with the signed gauge product Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingWordComparison : Prop :=
  ∀ (R : Type) [CommRing R] (t : R),
    let W := t*(t+12)
    let U := (t+20)*(5*t+72)
    let D := 7*t^2+196*t+1440
    let T := D+4*t
    let m := 5*t^3+291*t^2+5460*t+33120
    let n := 8*(t+18)*(t+24)*(3*t+40)*(13*t+180)
    let H := (t+15)*(t+16)*(t+36)
    let a : R := -8
    let b := -6*(t+24)
    let c := -2*(3*t+40)
    let d := 2*(13*t+180)
    let e := -8*(t+18)
    let P := fun z : R => (z-2)*(z-3)*(z-4)
    let crit := fun x y : R => IsUnit (x-y) ∧
      -8*P x+(x-y)*((2*t+72)*(x-3)*(x-4)-(6*t+144)*(x-2)*(x-4)+(4*t+80)*(x-2)*(x-3))=0 ∧
      -8*P y+(y-x)*(-(8*t+144)*(y-3)*(y-4)+(32*t+512)*(y-2)*(y-4)-(24*t+360)*(y-2)*(y-3))=0
    let graph := fun v x y : R => D*x=8*U*v ∧ T*(y-1)=U*v
    let word := fun v : R => v*(U*v-W)=0
    let obs := fun i j : R => 3*(m*i+H*j) = -128*n ∧
      2*H*(U*i+W*j)-3*U*(m*i+H*j) = 128*U*n
    IsUnit (2:R) → IsUnit (3:R) → IsUnit (5:R) → IsUnit U →
    IsUnit D → IsUnit T → IsUnit n → IsUnit H →
    m*(a*b*c*d*e) = n*(b*d*e+c*e*a+d*a*b+e*b*c+a*c*d) ∧
    (2*H-3*m)*(a*c*e) = -2*n*(a+e) ∧
    2*(U*H-W*m)=n ∧
    (∀ v : R, word v ↔ ∃! z : R × R, crit z.1 z.2 ∧ graph v z.1 z.2) ∧
    (∀ x y : R, crit x y ↔ ∃! v : R, word v ∧ graph v x y) ∧
    (∀ i j : R, obs i j ↔ 3*i=256*W ∧ 3*j= -256*U) ∧
    (∀ i j : R, obs i j →
      9*(m*U*i^2+H*(2*U*i*j+W*j^2)) = -32768*n*U*W) ∧
    (∀ v x y : R, word v → graph v x y →
      ∀ p q : R, (x-y)*(x-3)*(2-y)*p=1 → (y-x)*(x-4)*(2-y)*q=2 →
        2*q=(2*v-3)*p ∧
        ∀ i j : R, obs i j →
          let η := -20*(y-1)
          let z := p*(i+j*v)
          45*z=1280*W+64*T*η ∧ 81*z^2=65536*W*(W-U*v) ∧
          (t^2=0 → 9*z=3072*t+(18432+2560*t)*η ∧ 3*z^2=2097152*t*η))

/-- Whole-block exchange from the single-row Plücker shuffles Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pluckerComplementExchange : Prop :=
  ∀ (a : ℕ) (M : Type) [AddCommGroup M] [Module ℚ M]
    (f : Finset (Fin (2*a)) → M),
    (∀ T : Finset (Fin (2*a)), T.card ≠ a → f T = 0) →
    (∀ U : Finset (Fin (2*a)), U.card + 1 = a →
      (∑ T : Finset (Fin (2*a)), if U ⊆ T then f T else 0) = 0) →
    (∀ U V : Finset (Fin (2*a)), Disjoint U V → U.card + V.card = a →
      (∑ T : Finset (Fin (2*a)), if U ⊆ T ∧ Disjoint V T then f T else 0)
        = (-1 : ℚ)^V.card • f (U ∪ V)) ∧
    (∀ S : Finset (Fin (2*a)), S.card = a → f Sᶜ = (-1 : ℚ)^a • f S)

/-- Rank-one triangle constraints isolate the two possible channel normals over a ring Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.channelNormalPencil : Prop :=
  ∀ (R ι : Type) [CommRing R] [DecidableEq ι]
    (a : ι → R) (b : ι → ι → R) (p q t : ι),
    let d := b p q - a q
    let h := a p - a q
    let row := fun (i j k : ι) =>
      (if k = i then b i j - a j else 0) + (if k = j then a i - b i j else 0)
    p ≠ q → t ≠ p → t ≠ q → (∀ i j, b i j = b j i) → IsUnit d →
    ((∀ i j, i ≠ j → ∀ k, d * row i j k = row i j p * row p q k) ↔
      (∀ i, i ≠ p → a i = a q) ∧
      (∀ i j, i ≠ j → i ≠ p → j ≠ p → b i j = a q) ∧
      (∀ i, i ≠ p → i ≠ q → b p i = a p) ∧ h * (h-d) = 0)

/-- Simultaneous extension and the distributive filtration of tree restrictions Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.wordResidueFiltration : Prop :=
  ∀ (R M ι : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [Fintype ι] [DecidableEq ι] (J : ι → Submodule R M),
    let K := fun T : Finset ι => ⨆ i ∈ T, J i
    let H := fun T S : Finset ι => ⨅ i, ⨅ (_ : i ∉ S), K (insert i T)
    let W := fun A : Finset (Finset ι) => ⨅ T, ⨅ (_ : T ∉ A), K T
    let lower := fun A : Finset (Finset ι) => ∀ T ∈ A, ∀ U ⊆ T, U ∈ A
    (∀ T S : Finset ι, T ⊆ S → ∀ i ∈ S, i ∉ T →
      H (insert i T) S ≤ H T S ⊔ K (insert i T)) →
    (∀ T S, T ⊆ S → H T S = H ∅ S ⊔ K T) ∧
    (∀ A, lower A → W A = ⨆ S ∈ A, H ∅ S) ∧
    (∀ A B, lower A → lower B → W (A ∪ B) = W A ⊔ W B) ∧
    (∀ (k : ℕ) (f : Finset ι → M), (∀ T, T.card = k → f T ∈ H T T) →
      ∃ x : M, (∀ T : Finset ι, k < T.card → x ∈ K T) ∧
        ∀ T : Finset ι, T.card = k → x - f T ∈ K T)

/-- Four-dimensional comb momenta span the linear cut and avoid extra channels simultaneously Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.combCutInterpolation : Prop :=
  ∀ (n : ℕ) (C : Finset (Fin n → ℂ)),
    let J := {a : Fin n × Fin n // a.1.val + 1 < a.2.val}
    let D := Fintype.card J
    let det := fun A : Bool → Bool → ℂ => A false false * A true true - A false true * A true false
    ∃ x : Fin n → ℕ, (∀ i, x i ≠ 0) ∧
    let Q := fun (t : Fin D) (i : Fin n) (r s : Bool) =>
      (x i : ℂ) ^ (t.val + 1) * (if r then ((i.val / 2 : ℕ) : ℂ) else 1) *
        (if s then (((i.val + 1) / 2 : ℕ) : ℂ) else 1)
    (∀ (t : Fin D) (i : Fin n), det (Q t i) = 0 ∧ Q t i false false ≠ 0) ∧
    (∀ (t : Fin D) (i j : Fin n), i.val + 1 = j.val →
      det (Q t j - Q t i) = 0 ∧ Q t j ≠ Q t i) ∧
    (∀ (t : Fin D) (c : Fin n → ℂ), c ∈ C →
      (∃ p : J, c p.val.1 ≠ 0 ∧ c p.val.2 ≠ 0) →
        det (∑ i, c i • Q t i) ≠ 0) ∧
    (∀ f : J → ℂ, (∀ t : Fin D, (∑ p : J,
      f p * det (Q t p.val.1 + Q t p.val.2)) = 0) → f = 0)

/-- The fixed-infinity triangle minors imply every one-row Plücker exchange Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.bcjTrianglePlucker : Prop :=
  ∀ (α K R : Type) [AddCommGroup K] [CommRing R] (u v : α) (l : List α)
    (e : α → α → K) (P : List K → R) (f : K → R),
  (∀ i, i ∈ l ++ [u,v]) →
  (∀ i j, e i j = e j i) → (∀ i, e i i = 0) → e u v = 0 →
  (∀ Q : K → Prop, (∀ i j, Q (e i j)) →
    (∀ x y, Q x → Q y → Q (x-y)) → ∀ x, Q x) →
  (∀ a : List K, a.length ≠ l.length → P a = 0) →
  (∀ x y, f (x-y) = f x - f y) →
  (∀ (a b : List K) (x y : K), P (a ++ (x-y) :: b) = P (a ++ x :: b) - P (a ++ y :: b)) →
  (∀ (a b : List K) (x y : K), P (a ++ x :: y :: b) = -P (a ++ y :: x :: b)) →
  (∀ (a b c : List K) (x i j : α), P (a ++ (e x i-e i j) :: (b ++ (e x j-e i j) :: c)) = 0) →
  ((∀ (a : List K) (x i j : α), f (e x i-e i j) * P ((e x j-e i j)::a) =
     f (e x j-e i j) * P ((e x i-e i j)::a)) ↔
   (∀ (b : List K) (x y : K), f x * P (y::b) = f y * P (x::b) +
     ∑ t : Fin b.length, f (b.get t) * P (y :: (b.take t.val ++ x :: b.drop (t.val+1)))))

/-- Physical transverse quotients, Ward descent and identical-copy projection on a four-dimensional tree Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fourDimensionalPfaffianTree : Prop :=
  ∀ (R : Type) [CommRing R] (h : R)
    (q : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R)
    (n : ℕ) (leaf : Fin (n+1) → Bool) (m : Fin (n+1) → ℕ)
    (port : ∀ i, Option (Fin (m i)) → Fin (n+1))
    (P : Fin (n+1) → Fin 4 → R)
    (z w : ∀ i, Option (Fin (m i)) → R)
    (r : ∀ i, Option (Fin (m i)) → Option (Fin (m i)) → R)
    (x ρ scale s : Fin (n+1) → R)
    (π : ∀ i, Equiv.Perm (Option (Option (Fin (m i) × Bool)))),
    h * 2 = 1 →
    (∀ u v, q u v = h * (u 0 * v 3 + u 3 * v 0 - u 1 * v 2 - u 2 * v 1)) →
    (∀ i, leaf i = false → ∀ j, port i j < i) →
    (∀ i, q (P i) (P i) = 0) → (∀ i, ∃ (a : Fin 4) (t : R), P i a * t = 1) →
    let p := fun i a => -P (port i a)
    (∀ i, leaf i = false →
      (ρ i = 1 ∨ (ρ i = 0 ∧ x i = 1)) ∧
      (∀ a, (x i - ρ i * z i a) * w i a = 1) ∧
      (∀ a, r i a a = 0) ∧
      (∀ a b, a ≠ b → (z i a - z i b) * r i a b = 1) ∧
      (∑ a, p i a) = -P i ∧
      (∀ a, (∑ b, r i a b * q (p i a) (p i b)) = ρ i * w i a * q (p i a) (P i))) →
    ∃ (f g : Fin (n+1) → Fin 2 → Fin 4 → R),
      (∀ i, (∀ a, q (P i) (f i a) = 0) ∧ (∀ a, q (P i) (g i a) = 0) ∧
        (∀ a b, q (g i a) (f i b) = if a = b then 1 else 0) ∧
        (∀ a b, q (f i a) (f i b) = if a = b then 0 else 1) ∧
        let L := fun (X : Fin 4 → R) a => q (g i a) X
        (∀ v : Fin 2 → R, ∃ X, q (P i) X = 0 ∧ L X = v) ∧
        (∀ X Y, q (P i) X = 0 → q (P i) Y = 0 →
          (L X = L Y ↔ ∃ t : R, X = t • P i + Y) ∧
          q X Y = L X 0 * L Y 1 + L X 1 * L Y 0)) ∧
      let tr := fun i (M : Fin 2 → Fin 2 → R) => ∑ a, ∑ b, q (f i a) (f i b) * M a b
      let proj := fun i (M : Fin 2 → Fin 2 → R) (a b : Fin 2) =>
        M a b + h * (M b a - M a b) - h * q (g i a) (g i b) * tr i M
      (∀ i M, (proj i M = M ↔ (∀ a b, M a b = M b a) ∧ tr i M = 0) ∧
        (proj i M = M ↔ ∃ v : Fin 2 → R, ∀ a b, M a b =
          ∑ k, v k * (q (g i a) (f i k) * q (g i b) (f i k)))) ∧
      let T := fun i (a : Fin 2) (σ : Option (Fin (m i)) → Fin 2) =>
        let E := fun b => f (port i b) (σ b)
        let δ := fun k => ρ i * w i (some k) * q (E (some k)) (P i) -
          ∑ b, r i (some k) b * q (E (some k)) (p i b)
        let H := Conway.Shared.chyOddBlock R (m i) 4 q (p i) E (r i) δ
        let I := Option (Fin (m i) × Bool)
        let L : I → Option (Fin (m i)) := Option.map Prod.fst
        let row : Option (Fin (m i)) → Bool → Option I := fun k u => match k with
          | none => if u then some none else none
          | some j => some (some (j,u))
        let M : Option I → Option I → R := fun b c => match b,c with
          | none, none => 0
          | none, some j => w i (L j) * q (g i a) (H.1 j)
          | some l, none => -(w i (L l) * q (g i a) (H.1 l))
          | some l, some j => H.2 l j
        scale i * (∑ τ : Equiv.Perm (Option I), ((Equiv.Perm.sign τ : ℤ) : R) *
          ∏ k : Option (Fin (m i)), s i * M (π i (τ (row k false))) (π i (τ (row k true))))
      let A := Fin (n+1)
      let I := fun i => Option (Fin (m i))
      let wt := fun u : A → Fin 2 => ∏ i, if leaf i then 1 else T i (u i) (u ∘ port i)
      (∀ i, leaf i = false → ∀ σ, T i 0 σ * T i 1 σ = 0) ∧
      (∀ u v : A → Fin 2, u ≠ v → (∀ i, leaf i = true → u i = v i) → wt u * wt v = 0) ∧
      let V := fun i (X : I i → Fin 2 → R) a =>
        ∑ σ : I i → Fin 2, T i a σ * ∏ j, X j (σ j)
      let F := fun i (E : I i → Fin 4 → R) =>
        let δ := fun k => ρ i * w i (some k) * q (E (some k)) (P i) -
          ∑ b, r i (some k) b * q (E (some k)) (p i b)
        Conway.Shared.openPfaffianSum R (m i) 4 q (p i) E (w i) (r i) δ
      let c := fun i => scale i * (((Equiv.Perm.sign (π i) : ℤ) : R) * s i ^ (m i + 1) *
        (2 * ((m i : R)+1)))
      let L := fun i (x : Fin 4 → R) a => q (g i a) x
      let lift := fun i (v : Fin 2 → R) => ∑ a, v a • f i a
      (∀ i, leaf i = false → ∀ (E : I i → Fin 4 → R) (u : Fin 4 → R),
        (∀ j, q (p i j) (E j) = 0) → q (P i) u = 0 →
        (∀ (t : I i → R) (b : R),
          F i (fun j => E j + t j • p i j) (u + b • P i) = F i E u) ∧
        c i * F i E u = q u (lift i (V i (fun j => L (port i j) (E j))))) ∧
      (∀ U : A → Fin 4 → R, (∀ i, q (P i) (U i) = 0) →
        ((∀ i, leaf i = false → ∀ u, q (P i) u = 0 →
          q u (U i) = c i * F i (U ∘ port i) u) ↔
        (∀ i, leaf i = false → L i (U i) = V i (fun j => L (port i j) (U (port i j)))))) ∧
      let W := fun i (Y : I i → Fin 2 → Fin 2 → R) a b =>
        ∑ σ : I i → Fin 2, ∑ τ : I i → Fin 2,
          T i a σ * T i b τ * ∏ j, Y j (σ j) (τ j)
      ∀ (X : A → Fin 2 → Fin 2 → R),
        (∀ i, leaf i = true → (∀ a b, X i a b = X i b a) ∧ tr i (X i) = 0) →
        ∃ D : A → Fin 2 → Fin 2 → R,
          (∀ i, proj i (D i) = D i) ∧
          (∀ i, leaf i = false → ∀ a, D i a a =
            ∑ σ : I i → Fin 2, T i a σ ^ 2 * ∏ j, D (port i j) (σ j) (σ j)) ∧
          (∀ (mask : A → Bool) (Y : A → Fin 2 → Fin 2 → R),
            (∀ i, Y i = if leaf i then X i else W i (fun j =>
              if mask (port i j) then proj (port i j) (Y (port i j)) else Y (port i j))) ↔ Y = D) ∧
          ∀ (v : A → Fin 2 → R),
            (∀ i, leaf i = true → ∀ a b, X i a b = v i a * v i b) →
            ∃ J : A → Fin 2 → R,
              (∀ i, J i = if leaf i then v i else V i (J ∘ port i)) ∧
              (∀ U : A → Fin 2 → R, (∀ i, U i = if leaf i then v i else V i (U ∘ port i)) → U = J) ∧
              (∀ i a b, D i a b = J i a * J i b)

/-- The exact quadratic discrepancy between the five-label word cone and its projective charts Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.artinWordProductKernel : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    let D := DualNumber K
    let B := DualNumber D
    let u := TrivSqZeroExt.inlHom D D (DualNumber.eps : D)
    let v := (DualNumber.eps : B)
    let W := fun (R : Type) [CommRing R] (i : B →+* R) (p q : R) =>
      let x := i u
      let y := i v
      let a := -2+x+y+5*x*y
      let d := -2*x-2*x*y
      let e := -2*y-2*x*y
      let L := a+d+e
      let I := a+1+d
      let J := a+1+e
      ∃ r h j k : R,
        a*p+(a+d)*r+L*h = 0 ∧ a*q+(a+e)*j+L*k = 0 ∧
        (1+d)*p-J*q+r = 0 ∧ h-J*j-(J+d)*k = 0 ∧
        -I*p+(1+e)*q+j = 0 ∧ -I*r-(I+e)*h+k = 0 ∧
        -h*j-h*q-j*r+k*p-q*r = 0 ∧ -h*q+j*p+j*r+k*p+k*r = 0 ∧
        h*p+h*q+q*r = 0 ∧ -j*p-k*p-k*q = 0 ∧ h*j+j*r+k*r = 0
    u*v ≠ 0 ∧
    (∃ i : B →+* D, W D i 1 (-1) ∧ i u - i v ≠ 0) ∧
    (∀ (projective : Bool) (a b c : B),
      (∀ (R : Type) [CommRing R] (i : B →+* R) (p q : R), W R i p q →
        (projective = true → ∃ s t : R, s*p+t*q = 1) →
        i a*p^2 + i b*p*q + i c*q^2 = 0) ↔
      ((∃ z : B, a = z*u ∧ c = z*v) ∧
        (if projective then u*v ∣ b else b = 0)))

/-- The cleared product of ordered gauge inputs and its division in the raw word module Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedRawProductDivision : Prop :=
  ∀ (R K M N E I W : Type) [CommRing R] [CommRing K]
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [AddCommGroup E] [Module R E] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype W]
      (f : R →+* K) (s : I → R) (V : W → Finset I)
      (p : W → M) (C : W → M →ₗ[R] R) (m : W → W → K)
      (μ : M →ₗ[R] M →ₗ[R] N) (q : N →ₗ[R] E),
    let D := fun w => ∏ i ∈ V w, s i
    let G := ∏ i, s i
    let weak := fun A : W → K =>
      (∃ v : W → K, ∀ w, A w = ∑ j, m w j * v j) ∧
      (∀ w, ∃ k : ℕ, f (D w ^ k) * A w ∈ f.range)
    let lift := fun (A : W → K) (x : (M →ₗ[R] R) →ₗ[R] R) =>
      ∀ w, f (x (C w)) = f (D w) * A w
    let frame := fun U : W → W → R =>
      (∀ c b, U c b ∈ Ideal.span (Set.range s)) ∧
      ∀ w j, m w j = ∑ c, ∑ b, m w c * f (U c b) * m b j
    let num := fun (U : W → W → R) (x : (M →ₗ[R] R) →ₗ[R] R) =>
      ∑ c, ∑ b, (U c b * (∏ i ∈ (V b)ᶜ, s i) * x (C b)) • p c
    let star := fun (x y : (M →ₗ[R] R) →ₗ[R] R) (t : N →ₗ[R] R) =>
      x (y.comp (((LinearMap.llcomp R M N R) t).comp μ))
    Function.Injective f →
    (∀ i, IsUnit (f (s i))) →
    (∀ i j, i ≠ j → ∀ a : R, s i ∣ s j * a → s i ∣ a) →
    Submodule.span R (Set.range p) = ⊤ →
    (∀ x : M, (∀ w, C w x = 0) → ∀ t : M →ₗ[R] R, t x = 0) →
    (∀ w j, f (C w (p j)) = f (D w) * m w j) →
    (∀ i, ∃ U : W → W → R,
      (∀ c b, i ∈ V b → U c b = 0) ∧
      ∀ w j, m w j = ∑ c, ∑ b, m w c * f (U c b) * m b j) →
    (∀ i z, s i • q z = 0) →
    (∀ z, q z = 0 → (∀ t : N →ₗ[R] R, t z = 0) → z = 0) →
    ∀ A B, weak A → weak B →
    ∃ x y, lift A x ∧ lift B y ∧
      ∀ U V', frame U → frame V' →
        (∀ t : N →ₗ[R] R, t (μ (num U x) (num V' y)) = G^2 * star x y t) ∧
        (∀ z, μ (num U x) (num V' y) = G^2 • z ↔
          ∀ t : N →ₗ[R] R, t z = star x y t) ∧
        (∀ U' V'', frame U' → frame V'' →
          μ (num U' x) (num V'' y) = μ (num U x) (num V' y))

/-- The exact simultaneous kernel of the leading MHV Pfaffian rows Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softMHVBlockKernel : Prop :=
  ∀ (I H X W : Type) [Fintype H] [Fintype X]
      (z : H → I → ℂ) (u : H → X → ℂ) (l : I → ℂ)
      (C : H → I → I → ℂ) (P : I → I → I → W → H → ℂ),
    let f := fun h i x => l i / (u h x - z h i)
    let D := fun h b c d x =>
      f h b x * C h c d - f h c x * C h b d + f h d x * C h b c
    (∀ b c : I, b ≠ c → ∃ d, b ≠ d ∧ c ≠ d) →
    (∃ ι : X → I, Function.Injective ι) →
    (∀ h, Function.Injective (z h)) → (∀ h, Function.Injective (u h)) →
    (∀ h i x, u h x ≠ z h i) → (∀ i, l i ≠ 0) →
    (∀ h i j, C h i j = -C h j i) →
    (∀ h i j, i ≠ j → C h i j ≠ 0) →
    (∀ b c d : I, b ≠ c → b ≠ d → c ≠ d →
      ∀ v : H → ℂ, (∀ w : W, (∑ h, P b c d w h * v h) = 0) → ∀ h, v h = 0) →
    ∀ r : H → X → ℂ,
      (∀ b c d : I, b ≠ c → b ≠ d → c ≠ d → ∀ w : W,
        (∑ h, ∑ x, r h x * P b c d w h * (z h c - z h d) *
          D h b c d x / (u h x - z h b)) = 0) ↔
      (∀ h x, r h x ≠ 0 → ∀ b c d, D h b c d x = 0)

/-- Leading soft tests transfer a fixed-helicity polynomial relation to the unrestricted critical slice Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.singleHelicityInduction : Prop :=
  ∀ (ι H : Type) [Fintype ι] [DecidableEq ι] (a b : ι) (z : ι → ℂ)
    (D : Finset ι) (d m : ℕ) (c : Fin m → ℂ) (p q : Fin m → Fin d → ι)
    (σ : Fin m → Equiv.Perm ι) (s : ι → H → ι → ι → ℂ)
    (y : ι → H → ι → ℂ) (A : ι → H → Fin m → ℂ),
  let crit := fun C : ι → ι → ℂ =>
    (∀ i j, C i j = -C j i) ∧ (∀ i, ∑ j, C i j = 0) ∧ (∀ i, ∑ j, z j * C i j = 0)
  let w := fun C : ι → ι → ℂ => fun i j => (z i-z j)*C i j
  let M := fun (r : Fin m) (W : ι → ι → ℂ) => ∏ k, W (p r k) (q r k)
  let l := fun (t : ι) (r : Fin m) => (σ r).symm t
  let u := fun (t : ι) (r : Fin m) => σ r t
  let J := fun t : ι => Finset.univ.erase t
  let P := fun r => ∏ i, (z i - z (σ r i))⁻¹
  let Pdel := fun t r => (z (l t r)-z (u t r))⁻¹ *
    ∏ i ∈ (J t).erase (l t r), (z i - z (σ r i))⁻¹
  Function.Injective z → a ∉ D → b ∉ D → a ≠ b → 2*d < D.card →
  (∀ t ∈ D, ∀ r, l t r ≠ t ∧ u t r ≠ t ∧ l t r ≠ u t r) →
  (∀ t ∈ D, ∀ h, Set.InjOn (y t h) ↑(J t)) →
  (∀ t ∈ D, ∀ h, ∃ T : Finset ℂ, (J t).card ≤ T.card+1 ∧
    (∀ x ∈ T, ∀ j ∈ J t, x ≠ y t h j) ∧
    ∀ x ∈ T, ∑ r, c r * M r (s t h) * A t h r *
      ((x - y t h (u t r))⁻¹ - (x - y t h (l t r))⁻¹) = 0) →
  (∀ t ∈ D, ∀ e : Fin m → ℂ,
    (∀ h, ∑ r, e r * M r (s t h) * A t h r = 0) →
    ∀ C, crit C → (∀ j, C t j = 0) → ∑ r, e r * M r (w C) * Pdel t r = 0) →
  ∀ C, crit C → ∑ r, c r * M r (w C) * P r = 0

/-- The logarithmic critical ideal in a moving one-node chart and its two child systems Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.logarithmicScatteringCut : Prop :=
  ∀ (R I J : Type) [CommRing R] [Fintype I] [Fintype J]
    (x : I → R) (y : J → R) (a A : I → I → R) (b B : J → J → R)
    (c C : I → J → R) (t h : R) (u v : I) (w z : J),
    h * 2 = 1 → u ≠ v → w ≠ z → x u = 0 → x v = 1 →
    (∀ i, A i i = 0) → (∀ j, B j j = 0) →
    (∀ i k, A i k = A k i) → (∀ j k, B j k = B k j) →
    (∀ i, (∑ k, A i k) + ∑ j, C i j = 0) →
    (∀ j, (∑ k, B j k) + ∑ i, C i j = 0) →
    (∀ i k, i ≠ k → (x i - x k) * a i k = 1) →
    (∀ j k, j ≠ k → (y j - y k) * b j k = 1) →
    (∀ i j, (t * x i - y j) * c i j = 1) →
    let L₀ := fun i => ∑ k, a i k * A i k
    let R₀ := fun j => ∑ k, b j k * B j k
    let L := fun i => L₀ i + t * ∑ j, c i j * C i j
    let H := fun j => R₀ j - ∑ i, c i j * C i j
    let s := h * ∑ i, ∑ k, A i k
    let N := s + t * ∑ i, ∑ j, x i * (c i j * C i j)
    let ω := fun (d : R) (ξ : I → R) (η : J → R) =>
      h * (∑ i, ∑ k, (d + (ξ i - ξ k) * a i k) * A i k) +
      h * (∑ j, ∑ k, (η j - η k) * b j k * B j k) +
      ∑ i, ∑ j, (t * (d * x i + ξ i) - η j) * c i j * C i j
    (∀ d ξ η, ω d ξ η = d * N + (∑ i, ξ i * L i) + ∑ j, η j * H j) ∧
    N = (∑ i, x i * L i) ∧
    (∑ i, L i) + t * ∑ j, H j = 0 ∧
    N + (∑ j, y j * H j) = 0 ∧
    t * (∑ i, x i ^ 2 * L i) + (∑ j, y j ^ 2 * H j) = 0 ∧
    ∀ D : Ideal R,
      let critical := ∀ (d : R) (ξ : I → R) (η : J → R),
        ξ u = 0 → ξ v = 0 → η w = 0 → η z = 0 → ω d ξ η ∈ D
      (critical ↔ N ∈ D ∧ (∀ i, i ≠ u → i ≠ v → L i ∈ D) ∧
        (∀ j, j ≠ w → j ≠ z → H j ∈ D)) ∧
      (critical ↔ (∀ i, L i ∈ D) ∧ (∀ j, H j ∈ D)) ∧
      (∀ d, t * d - 1 ∈ D →
        (critical ↔ (∀ i, (∑ k, (d * a i k) * A i k) + ∑ j, c i j * C i j ∈ D) ∧
          (∀ j, H j ∈ D))) ∧
      (t ∈ D →
        (critical ↔ s ∈ D ∧ (∀ i, L₀ i ∈ D) ∧ (∑ i, x i * ∑ j, C i j) ∈ D ∧
          (∀ j, R₀ j - c u j * ∑ i, C i j ∈ D) ∧ (∑ j, c u j * ∑ i, C i j) ∈ D))

/-- Pivot Pfaffians and one scattering row give the oriented Gram equations over rings Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mhvPfaffianChart : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι]
    (o b : ι) (h : R) (g : ι → ι → R) (m z : ι → R) (A : ι → ι → R),
    2*h = 1 → (∀ i : ι, g i i = 0) → (∀ i j : ι, g i j = g j i) →
    (∀ i j : ι, i ≠ j → IsUnit (g i j)) → g o b = 1 →
    z o = 0 → z b = 1 → (∑ i, m i) = 0 →
    (∑ i, m i*g o i) = ∑ i, m i*g b i →
    let l := fun i : ι => h*(1+g o i-g b i)
    let w := fun i : ι => z i-l i
    let y := fun i : ι => l i-w i
    let pf := (∀ i j : ι, A i j*(z j-z i) = g i j) ∧
      (∀ i j : ι, A i j-A o j+A o i = 0)
    (pf ↔ ((∀ i j : ι, 2*w i*w j = g i j-g o i-g o j+2*l i*l j) ∧
      (∀ i j : ι, A i j = y j-y i))) ∧
    (pf → ((∑ i, m i*A o i) = 0 ↔ (∑ i, m i*w i) = 0) ∧
      (∀ i j : ι, i ≠ j → IsUnit (z j-z i) ∧ IsUnit (y j-y i)) ∧
      (∀ i j k t : ι, A i j*A k t-A i k*A j t+A i t*A j k = 0) ∧
      ((∑ i, m i*A o i) = 0 → (∀ i : ι, (∑ j, m j*A i j) = 0) ∧
        (∑ i, m i*z i) = 0 ∧ (∑ i, m i*y i) = 0))

/-- Four unrestricted deletions and a decomposable deletion force the four-index Pfaffian Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.interiorSoftPfaffian : Prop :=
  ∀ (K : Type) [Field K] [CharZero K]
    (Q : (Fin 10 → K) →ₗ[K] (Fin 10 → K) →ₗ[K] K),
    let e : Fin 10 → Fin 5 × Fin 5 :=
      ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    (∀ (i : Fin 4) (v : Fin 10 → K),
      (∀ j, (e j).1 = i.castSucc ∨ (e j).2 = i.castSucc → v j = 0) → Q v v = 0) →
    (∀ x y t : K,
      let v : Fin 10 → K := ![x,y,-x-y,0,t,x-t,0,y+t,0,0]
      Q v v = 0) →
    ∃ c : K, ∀ z : Fin 10 → K, Q z z = c * (z 0*z 7 - z 1*z 5 + z 2*z 4)

/-- Conserving five-point spinors and the transverse six-point Pfaffian separate three matching coefficients Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointPairDetector : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    let br (a b : Fin 2 → K) := a 0*b 1-a 1*b 0
    let w (t : Fin 5 → K) (i : Fin 5) := (∏ j ∈ Finset.univ.erase i, (t i - t j))⁻¹
    let L (t : Fin 5 → K) (i : Fin 5) := ![w t i,w t i * (t i)^2]
    let M (t : Fin 5 → K) (i : Fin 5) := ![(1:K),-t i]
    let C (t : Fin 5 → K) (i j : Fin 5) :=
      br (L t i) (L t j) * br (M t i) (M t j) / (t i-t j)
    let r (t : Fin 5 → K) (x : K) (j : Fin 5) :=
      br (L t 0) (L t j) * br ![0,-x] (M t j) / (t 0-t j)
    let p (t : Fin 5 → K) (x : K) :=
      (r t x 1*C t 2 3-r t x 2*C t 1 3+r t x 3*C t 1 2) / (t 0-t 4)
    (∀ t : Fin 5 → K, Function.Injective t →
      (∀ i, w t i ≠ 0) ∧ (∀ a b, ∑ i, L t i a * M t i b = 0) ∧
      (∀ x : K, p t x = x * p t 1) ∧ p t 1 ≠ 0) ∧
    (∀ a b c : K,
      (∀ t : Fin 5 → K, Function.Injective t →
        p t 1 * (a / ((t 1-t 2)*(t 3-t 4)) + b / ((t 1-t 3)*(t 2-t 4)) +
          c / ((t 1-t 4)*(t 2-t 3))) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)

/-- Moving ordered soft rows span their entire Pfaffian ideal over a local coefficient ring Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingSoftPfaffianIdeal : Prop :=
  ∀ (k R T I W : Type) [CommRing k] [CommRing R] [CommRing T]
      [Algebra k R] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
      [IsNoetherian k T] (t : k) (C : I → I → R) (f : I → T) (ρ : I → I → I → W → R),
    let distinct := fun i j h : I => i ≠ j ∧ i ≠ h ∧ j ≠ h
    let D := fun i j h : I => C j h • f i - C i h • f j + C i j • f h
    IsUnit (2 : R) →
    (∀ i, C i i = 0) →
    (∀ i j, C j i = -C i j) →
    (∀ i j, i ≠ j → IsUnit (C i j)) →
    Submodule.span R (Set.range f) = ⊤ →
    t ∈ Ideal.jacobson (⊥ : Ideal k) →
    (∀ i j h, distinct i j h → ∀ a : R,
      ∃ b ∈ Submodule.span k (Set.range (ρ i j h)), ∃ u : T,
      algebraMap R T (a-b) = t • u) →
    ∀ N : Submodule k T,
      (∀ i j h, distinct i j h → ∀ w, ρ i j h w • (f i * D i j h) ∈ N) ↔
      ∀ i j h, ∀ t : T, t * D i j h ∈ N

/-- The signed quadratic MHV word expansion and its reversed-order scattering equation Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softMHVWordExpansion : Prop :=
  ∀ z : ℕ → ℂ, Function.Injective z →
    ∃ (P : ℕ → List ℕ → ℕ → ℂ) (sh : List ℕ → List ℕ → List (List ℕ)),
      (∀ x y, P x [] y = (z x - z y)⁻¹) ∧
      (∀ x i w y, P x (i :: w) y = (z x - z i)⁻¹ * P i w y) ∧
      (∀ w, sh [] w = [w] ∧ sh w [] = [w]) ∧
      (∀ i j A B, sh (i :: A) (j :: B) =
        ((sh A (j :: B)).map (List.cons i)) ++ ((sh (i :: A) B).map (List.cons j))) ∧
      ∀ (s : ℕ → ℕ → ℂ) (a b c d : ℕ) (L : List ℕ),
      (a :: b :: c :: d :: L).Nodup → s d c = s c d →
      s a b + s a c + s a d + (L.map (s a)).sum = 0 →
      let C := fun i j => s i j / (z i - z j)
      let E := C a b + C a c + C a d + (L.map (C a)).sum
      let pf := C a b * C c d - C a c * C b d + C a d * C b c
      let F := fun (x y : ℕ) (w : List ℕ) =>
        let T := y :: w;
        -s a x * s b y * P x (a :: b :: T) x -
         s a y * s b x * P x (b :: a :: T) x -
         s x y * (T.map fun i =>
           let A := T.take (T.idxOf i)
           let B := T.drop (T.idxOf i + 1);
           (-1 : ℂ)^B.length * s a i *
             ((sh A B.reverse).map fun u => P x (u ++ [i,a,b]) x).sum).sum;
      F c d L =
        -(z c - z d) * P c (d :: L) c * pf / (z a - z b) +
        s c d * P c (d :: L) c * (z a - z c) * E / ((z a - z b) * (z b - z c)) ∧
      F c d L - (-1 : ℂ)^L.length * F d c L.reverse =
        -s c d * P c (b :: d :: L) c * E

/-- Independent projected helicity measurements give independent full permutation families Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.helicityFourierRows : Prop :=
  ∀ (G I V : Type) [Group G] [Fintype G] [Fintype I]
    [AddCommGroup V] [Module ℚ V] (D T : I → Type)
    [∀ i, Fintype (D i)] [∀ i, Fintype (T i)]
    (r : ∀ i, G → D i → D i → ℚ) (o : ∀ i, D i)
    (A : G → V →ₗ[ℚ] V) (v : ∀ i, T i → G → V) (a : ∀ i, T i → D i),
  let W := fun i (t : T i) (j : D i) => ∑ g, r i g (a i t) j • v i t g
  (∀ i g h u j, r i (g*h) u j = ∑ k, r i g u k * r i h k j) →
  (∀ B : ∀ i, D i → D i → ℚ, ∃ x : G → ℚ,
    ∀ i u j, ∑ g, x g * r i g u j = B i u j) →
  (∀ i t g h, A h (v i t g) = v i t (g*h)) →
  (∀ i (b : T i → ℚ), (∑ t, b t • W i t (o i)) = 0 → ∀ t, b t = 0) →
  ∀ c : ∀ i, T i → D i → ℚ,
    (∑ i, ∑ t, ∑ j, c i t j • W i t j) = 0 → ∀ i t j, c i t j = 0

/-- Deletion independence, Ward shifts and signed coordinate changes for the physical Pfaffian Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pfaffianDeletedRows : Prop :=
  ∀ (R : Type) [CommRing R] (m D : ℕ)
    (q : (Fin D → R) →ₗ[R] (Fin D → R) →ₗ[R] R)
    (p e : Option (Fin m) → Fin D → R) (z : Option (Fin m) → R)
    (r : Option (Fin m) → Option (Fin m) → R),
    (∀ u v, q u v = q v u) →
    (∀ i, q (p i) (p i) = 0 ∧ q (p i) (e i) = 0) →
    (∑ i, p i) = 0 →
    (∀ i, r i i = 0) →
    (∀ i j, i ≠ j → (z i - z j) * r i j = 1) →
    (∀ i, (∑ j, r i j * q (p i) (p j)) = 0) →
    (∀ (n : ℕ) (α : (Fin 3 ⊕ Fin n) ≃ Option (Fin m)) (π : Equiv.Perm (Fin 3 ⊕ Fin n)),
      let u := fun i => z (α i)
      let v := fun i => u (π i)
      let V := fun w : Fin 3 ⊕ Fin n → R =>
        (w (.inl 0) - w (.inl 1)) * (w (.inl 1) - w (.inl 2)) * (w (.inl 2) - w (.inl 0))
      let E := fun (i : Fin 3 ⊕ Fin n) (j : Fin n) => if π i = .inr j then (1 : R) else 0
      ∃ (A : Matrix (Fin 3) (Fin n) R) (J : Matrix (Fin n) (Fin n) R),
        (∀ i j, E (.inl i) j = ∑ k : Fin 3, v (.inl i) ^ k.val * A k j) ∧
        (∀ i j, J i j = E (.inr i) j - ∑ k : Fin 3, v (.inr i) ^ k.val * A k j) ∧
        V v * J.det = ((Equiv.Perm.sign π : ℤ) : R) * V u) ∧
    let I := Option (Option (Fin m × Bool))
    let J := Option (Fin m) × Bool
    let d := fun (v : Option (Fin m) → Fin D → R) i => -(∑ j, r i j * q (v i) (p j))
    let U := fun (v : Option (Fin m) → Fin D → R) (i : J) => if i.2 then v i.1 else p i.1
    let M := fun (v : Option (Fin m) → Fin D → R) (i j : J) => r i.1 j.1 * q (U v i) (U v j) +
      if i.1 = j.1 ∧ i.2 ≠ j.2 then (if i.2 then d v i.1 else -d v i.1) else 0
    ∀ (α : I ≃ J),
      let H := fun v i j => M v (α i) (α j)
      let Z := fun τ : Equiv.Perm I => z (α (τ (some none))).1 - z (α (τ none)).1
      let F := fun (v : Option (Fin m) → Fin D → R) (τ : Equiv.Perm I) => ((Equiv.Perm.sign τ : ℤ) : R) *
        ∑ π : Equiv.Perm (Fin m × Bool), ((Equiv.Perm.sign π : ℤ) : R) *
          ∏ i, H v (τ (some (some (π (i,false))))) (τ (some (some (π (i,true)))))
      ∀ (τ π : Equiv.Perm I),
        (α (τ none)).2 = false → (α (τ (some none))).2 = false →
        (α (π none)).2 = false → (α (π (some none))).2 = false →
        Z τ * F e π = Z π * F e τ ∧ (∀ t : Option (Fin m) → R,
          F (fun i => e i + t i • p i) τ = F e τ) ∧
        ∀ (A B C D' : R) (w : Option (Fin m) → R) (a b c : Option (Fin m)),
          A * D' - B * C = 1 → (∀ i, (C * z i + D') * w i = 1) →
          a ≠ b → b ≠ c → a ≠ c →
          let W := fun i => C * z i + D'
          let y := fun i => (A * z i + B) * w i
          let s := fun i j => W i * W j * r i j
          let d' := fun i => -(∑ j, s i j * q (e i) (p j))
          let M' := fun (i j : J) => s i.1 j.1 * q (U e i) (U e j) +
            if i.1 = j.1 ∧ i.2 ≠ j.2 then (if i.2 then d' i.1 else -d' i.1) else 0
          let F' := ((Equiv.Perm.sign τ : ℤ) : R) *
            ∑ σ : Equiv.Perm (Fin m × Bool), ((Equiv.Perm.sign σ : ℤ) : R) *
              ∏ i, M' (α (τ (some (some (σ (i,false)))))) (α (τ (some (some (σ (i,true))))))
          let V := fun u : Option (Fin m) → R => (u a - u b) * (u b - u c) * (u c - u a)
          let jac := ∏ i ∈ ((Finset.univ.erase a).erase b).erase c, w i ^ 2
          (∀ i j, i ≠ j → (y i - y j) * s i j = 1) ∧
          (∀ i, (∑ j, s i j * q (p i) (p j)) = 0) ∧
          jac * V y * F' * Z τ = V z * F e τ * (y (α (τ (some none))).1 - y (α (τ none)).1)

/-- Disjoint reciprocal matchings detect perfect scattering quotients of length at most five Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.reciprocalMatchingDetection : Prop :=
  ∀ (A ι : Type) [CommRing A] [Nontrivial A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [Fintype ι] (o b : ι) (s : ι → ι → ℂ)
    (r : ι → ι → A) (L : A →ₗ[ℂ] ℂ),
    Module.finrank ℂ A ≤ 5 → o ≠ b → r o b = 1 →
    (∀ i : ι, r i i = 0) → (∀ i j : ι, r i j = -r j i) →
    (∀ i j : ι, s i j = s j i) → (∀ i j : ι, i ≠ j → s i j ≠ 0) →
    (∀ i j k : ι, i ≠ j → j ≠ k → k ≠ i →
      s i j+s j k+s k i ≠ 0 ∧
      r i j*r j k+r j k*r k i+r k i*r i j = 0) →
    (∀ i : ι, ∑ j, s i j • r i j = 0) →
    Algebra.adjoin ℂ (Set.range (r o)) = ⊤ →
    (∀ x : A, (∀ y : A, L (x*y) = 0) → x = 0) →
    ∃ i j k l : ι, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      L (r i j*r k l) ≠ 0

/-- Two scalar moments and the chiral obstruction for the sparse quadratic MHV rows Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoPivotSoftRank : Prop :=
  ∀ (K T I : Type) [Field K] [CommRing T] [Algebra K T] [Fintype I]
      (A B l r H P Q : K) (t z h L R : I → K) (x y : T) (g : I → T)
      (u v j k : I),
    let D := fun i => g i + (t i * h i) • (1:T) - t i • y
    let W := fun i => z i - H * h i
    let V := fun i => r * (P*h i - L i) + l * (Q*h i - R i)
    A ≠ 0 → z u ≠ z v → (∀ i, t i ≠ 0) →
    (∑ i, t i) = -B → (∑ i, t i*h i) = 0 →
    (∑ i, z i*t i) = 0 → (∑ i, z i*t i*h i) = -A →
    (∑ i, z i^2*t i) = -A*H →
    (∑ i, z i*t i*L i) = -A*P → (∑ i, z i*t i*R i) = -A*Q →
    (∑ i, g i) = (-B) • y → (∑ i, z i • g i) = A • (1:T) →
    x*y = (l*r) • (1:T) →
    (∀ i, x*g i = z i • g i +
      (t i * (z i*h i - r*L i - l*R i + l*r)) • (1:T)) →
    Submodule.span K (Set.range g) = ⊤ →
    (∀ a b c w : I, (∀ i, h i ≠ 0) → (∀ i, L i * R i = z i * h i) →
      L a * R b ≠ L b * R a → L a * R c ≠ L c * R a → L b * R c ≠ L c * R b →
      W w ≠ 0 →
      (∀ i, (P*h i - L i)*W w = (P*h w - L w)*W i) →
      (∀ i, (Q*h i - R i)*W w = (Q*h w - R w)*W i) →
      (∃ s, ∀ i, z i = s * L i) ∨ (∃ s, ∀ i, z i = s * R i)) ∧
    ∀ φ : T →ₗ[K] K, (∀ i, i ≠ u → i ≠ v → φ (D i) = 0) →
      (∀ i, φ (g i) = t i * (φ y - h i * φ 1)) ∧
      (∀ i, φ (x * D i) = t i * (V i * φ 1 + W i * φ y)) ∧
      (φ 1 = 0 → φ y = 0 → φ = 0) ∧
      (φ (x * D j) = 0 → φ (x * D k) = 0 →
        V j * W k ≠ V k * W j → φ = 0)

/-- The two chiral configurations are exactly the surviving soft-matrix columns Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softMHVChiralKernel : Prop :=
  ∀ (I H X W : Type) [Fintype H] [Fintype X]
      (z : H → I → ℂ) (u : H → X → ℂ) (l L R : I → ℂ)
      (t : ℂ) (p q : I) (P : I → I → I → W → H → ℂ),
    let Z := fun h x i => (u h x - z h i)⁻¹
    let A := fun h x i => (Z h x i - Z h x p) / (Z h x q - Z h x p)
    let C := fun h i j => t * l i * l j * ((L i - L j) * (R i - R j)) / (z h i - z h j)
    let f := fun h i x => l i / (u h x - z h i)
    let D := fun h b c d x =>
      f h b x * C h c d - f h c x * C h b d + f h d x * C h b c
    t ≠ 0 → Function.Injective L → Function.Injective R →
    L p = 0 → R p = 0 → L q = 1 → R q = 1 →
    (∀ b c : I, b ≠ c → ∃ d, b ≠ d ∧ c ≠ d) →
    (∃ ι : X → I, Function.Injective ι) →
    (∀ h, Function.Injective (z h)) → (∀ h, Function.Injective (u h)) →
    (∀ h i x, u h x ≠ z h i) → (∀ i, l i ≠ 0) →
    (∀ b c d : I, b ≠ c → b ≠ d → c ≠ d →
      ∀ v : H → ℂ, (∀ w : W, (∑ h, P b c d w h * v h) = 0) → ∀ h, v h = 0) →
    ∀ r : H → X → ℂ,
      (∀ b c d : I, b ≠ c → b ≠ d → c ≠ d → ∀ w : W,
        (∑ h, ∑ x, r h x * P b c d w h * (z h c - z h d) *
          D h b c d x / (u h x - z h b)) = 0) ↔
      (∀ h x, r h x ≠ 0 → (A h x = L ∨ A h x = R))

/-- Signed integer row encodings certify independent rational helicity measurements Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.packedHelicityMinor : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (n p B h : ℕ) [Fact p.Prime]
    (v : Fin n → V) (f : Fin n → V →ₗ[ℚ] ℚ) (d : Fin n → ℤ)
    (L U C : Matrix (Fin n) (Fin n) ℤ),
    let pack := fun x : Fin n → ℤ => ∑ j, x j * (B : ℤ)^(Fin.rev j).val
    2 * n * h^2 < B →
    (∀ i j, |L i j| ≤ (h : ℤ)) → (∀ i j, |U i j| ≤ (h : ℤ)) →
    (∀ i j, 2 * |C i j| < (B : ℤ)) →
    (∀ i j, i < j → L i j = 0) → (∀ i j, j < i → U i j = 0) →
    (∀ i, L i i = 1) → (∀ i, (U i i : ZMod p) ≠ 0) →
    (∀ i, pack (C i) = ∑ k, L i k * pack (U k)) →
    (∀ i, (d i : ZMod p) ≠ 0) →
    (∀ i j, ∃ q : ℤ, (d i : ℚ) * f j (v i) = ((d i * C i j + (p : ℤ) * q : ℤ) : ℚ)) →
    ∀ c : Fin n → ℚ, ∑ i, c i • v i = 0 → ∀ i, c i = 0

/-- Simultaneous regularization and one-crossing specialization of planar Pfaffian matchings Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.planarPfaffianTerms : Prop :=
  ∀ (n : ℕ) (A : Type) [Fintype A] [DecidableEq A] (l r : A → Fin n),
    (∀ a, l a ≤ r a) →
    let J := Fin n × Bool
    let inB := fun (i : J) (a : A) =>
      (if i.2 then decide (l a ≤ i.1) else decide (l a < i.1)) && decide (i.1 ≤ r a)
    let B := fun (i j : J) => Finset.univ.filter fun a => inB i a && inB j a
    let V := fun (i j : Fin n) => B (i,true) (j,true)
    let X := fun (π : Equiv.Perm J) (a : A) =>
      ∑ k : Fin n, if inB (π (k,false)) a = inB (π (k,true)) a then 0 else 1
    (∀ (π : Equiv.Perm J) (a : A), X π a % 2 = 1) ∧
    ∀ (R : Type) [CommRing R] (t : A → R) (d : R)
      (w : Fin n → Fin n → R) (c : J → J → R) (p : J → J → Fin n → Fin n → R),
      (∀ (u v : J) (i j : Fin n), p u v i j ≠ 0 →
        i < j ∧ (if u.2 then i ≤ u.1 else i < u.1) ∧ u.1 ≤ j ∧
        (if v.2 then i ≤ v.1 else i < v.1) ∧ v.1 ≤ j) →
      let m := fun (s : Finset A) => ∏ a ∈ s, t a
      let D := d * ∏ i : Fin n, m (B (i,false) (i,false))
      let N := fun (u v : J) => m (B u v) * c u v +
        ∑ i, ∑ j, p u v i j * w i j * m (B u v \ V i j)
      let F := fun (π : Equiv.Perm J) =>
        d * (∏ a, t a ^ (X π a / 2)) * ∏ i, N (π (i,false)) (π (i,true))
      (∀ (S : Type) [CommRing S] (f : R →+* S) (z : Fin n → Fin n → S),
        (∀ a, IsUnit (f (t a))) →
        (∀ i j, i < j → f (m (V i j)) * z i j = f (w i j)) →
        ∀ π : Equiv.Perm J, f (F π) = f D *
          ∏ k, (f (c (π (k,false)) (π (k,true))) +
            ∑ i, ∑ j, f (p (π (k,false)) (π (k,true)) i j) * z i j)) ∧
      ∀ (I : Ideal R) (E : Finset A), (∀ a ∈ E, t a ∈ I) →
        let P := fun π : Equiv.Perm J => ((Equiv.Perm.sign π : ℤ) : R) * F π
        (∑ π, P π) - (∑ π ∈ Finset.univ.filter (fun π => ∀ a ∈ E, X π a = 1), P π) ∈ I

/-- Residual gluing and the exact failure of restriction at a moving quadratic quotient Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quadraticResidualGluing : Prop :=
  ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (τ p q : A →ₗ[R] R) (u : A) (t : R),
    (∀ l : A →ₗ[R] R, ∃! x : A, ∀ y, τ (x*y) = l y) →
    p 1 = 1 → q 1 = 0 → p u = 0 → q u = 1 →
    (∀ x y, p (x*y) = p x*p y + t*q x*q y) →
    (∀ x y, q (x*y) = p x*q y + q x*p y) →
    let K := fun x => p x = 0 ∧ q x = 0
    ∃ h : A, (∀ y, τ (h*y) = q y) ∧
      let g := u*h
      (∀ y, τ (g*y) = p y) ∧
      (∀ x, x*h = p x • h + q x • g) ∧
      (∀ a b : R, a • h + b • g = 0 ↔ a = 0 ∧ b = 0) ∧
      (∀ z, (∀ x, K x → x*z = 0) ↔ h ∣ z) ∧
      (∀ x, x*h = 0 ↔ K x) ∧
      g^2 = t • h^2 ∧ h^2 = p h • h + q h • g ∧
      (∀ x y, (∃ z, K (z-x) ∧ h ∣ z-y) ↔
        ∃ a b : R, p (x-y) = a*p h + t*b*q h ∧ q (x-y) = a*q h + b*p h) ∧
      (∀ z, (K z ∧ h ∣ z) ↔
        ∃ a b : R, z = a • h + b • g ∧ a*p h + t*b*q h = 0 ∧ a*q h + b*p h = 0) ∧
      (∀ x y, K x → h ∣ y → x*y = 0) ∧
      (∀ s : R, s^2 = t →
        let G := g + s • h
        (∀ y, τ (G*y) = p y + s*q y) ∧
        G*(g-s • h) = 0 ∧
        G^2 = (2*s*(p h+s*q h)) • G ∧
        τ (G^2) = 2*s*(p h+s*q h))

/-- From divided ordered residues and two certified minors to the full polynomial kernel Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedEndpointRank : Prop :=
  ∀ (K V W H : Type) [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (b d c m : ℕ)
    (N : W →ₗ[K] (H → K)) (A : (Fin m → K) →ₗ[K] W)
    (J : Submodule K V) (B : (Fin b → K) →ₗ[K] V)
    (δ : Fin d → V →ₗ[K] W) (h : Fin d → W →ₗ[K] K)
    (R : V →ₗ[K] (Fin c → K)) (P : (Fin d → K) →ₗ[K] V)
    (X : (Fin c → K) →ₗ[K] V),
    let D := LinearMap.pi (fun i => (h i).comp (δ i))
    Module.finrank K V = b + d + c →
    LinearMap.ker N = LinearMap.range A →
    (∀ i y, h i (A y) = 0) →
    (∀ x ∈ J, ∀ i t, ∃ l q : K,
      ∀ u ∈ ({1,2,3} : Set K), N (δ i x) t + u*l + u^2*q = 0) →
    J ≤ LinearMap.ker R →
    LinearMap.range B ≤ J →
    Function.Injective B →
    Function.Surjective (D.comp P) →
    (∀ x, D (X x) = 0) →
    Function.Surjective (R.comp X) →
    J = LinearMap.range B ∧ Module.finrank K J = b ∧
    LinearMap.ker D = J ⊔ LinearMap.range X ∧
    Disjoint J (LinearMap.range X) ∧ Module.finrank K (LinearMap.ker D) = b + c

/-- Triangular lifts give simultaneous forest deletion and the exact sum of supported kernels Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.forestDeletionKernel : Prop :=
  ∀ (K V I P : Type) [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I] (D : V →ₗ[K] (I → K))
    (a : P) (A : P → Submodule K V) (allowed : P → I → Prop)
    (w : P → P → I → ℕ),
    A a = ⊤ → (∀ i, allowed a i) →
    (∀ p x, x ∈ A p → ∀ i, ¬ allowed p i → D x i = 0) →
    (∀ p q i, allowed p i → allowed q i →
      ∃ x ∈ A p ⊓ A q, ∀ j, w p q i ≤ w p q j → D x j = if j = i then 1 else 0) →
    let L := ⨆ p : {p // p ≠ a}, A p.val
    let B := ⨆ p : {p // p ≠ a}, A p.val ⊓ LinearMap.ker D
    Function.Surjective D ∧
    (∀ y : I → K, (∃ x ∈ L, D x = y) ↔
      ∀ i, (∀ p, p ≠ a → ¬ allowed p i) → y i = 0) ∧
    L ⊓ LinearMap.ker D = B

/-- The leading transverse square from a perfect integral residue and separated branch evaluations Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.transverseResidueSquare : Prop :=
  ∀ (R A I : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Fintype I]
    (T : A →ₗ[R] R) (v : I → A →ₐ[R] R) (w d b : I → R) (t D : R) (r : ℕ)
    (g : A) (j : I),
    t ≠ 0 → D ≠ 0 →
    (∀ L : A →ₗ[R] R, ∃! c : A, ∀ x : A, T (c*x) = L x) →
    (∀ x : A, D * T x = ∑ i, w i * v i x) →
    (∀ i, w i * (t^r * d i) = D) →
    (∀ i x, t ∣ v i x - v j x) →
    (∀ i, v i g = t^r * d i * b i) →
    ∃ c H : A, (∀ x, T (c*x) = v j x) ∧
      g^2 = (t^r) • H ∧ T g = ∑ i, b i ∧ T H = ∑ i, d i * b i ^ 2 ∧
      (∃ u : A, H - (∑ i, d i * b i ^ 2) • c = t • u) ∧
      ((∀ i, i ≠ j → b i = 0) → H = (d j * T g) • g) ∧
      (¬ t ∣ ∑ i, d i * b i ^ 2 → ¬ ∃ u : A, g^2 = (t^(r+1)) • u)

/-- The leading product of two conductor-supported gauge sections from their central coefficients Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.leadingNodalProduct : Prop :=
  ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
    (J : Ideal R) (F : Finset (Finset I)) (X Y l : I → R)
    (u v w : Finset I → R) (a b g h ε : R),
    let r := Fintype.card I
    let p := fun S : Finset I => ∏ i, if i ∈ S then X i else Y i
    let c := ∏ i, X i
    let D := ∏ i, (X i - Y i)
    let L := ∏ i, l i
    let G := ∑ S ∈ F, u S * p S
    let H := ∑ S ∈ F, v S * p S
    let W := ∑ S ∈ F, w S
    let W₂ := ∑ S ∈ F, w S ^ 2
    (∀ i, X i * Y i = 0) →
    (∀ i, X i - Y i ∈ J) →
    (∀ i, l i ∈ J) →
    (∀ i, (X i - Y i - l i) * c ∈ J^2) →
    (∀ S ∈ F, (∏ i : I, if i ∈ S then (1 : R) else -1) = ε) →
    (∀ S ∈ F, (u S - a * w S) * c ∈ J) →
    (∀ S ∈ F, (v S - b * w S) * c ∈ J) →
    G - g * c ∈ J → H - h * c ∈ J →
    (∀ S T : Finset I, S ≠ T → p S * p T = 0) ∧
    (∀ S ∈ F, p S ^ 2 = ε * D * p S) ∧
    G * H = D * (ε * ∑ S ∈ F, u S * v S * p S) ∧
    G * H ∈ J^r ∧
    G * H - ε * W₂ * a * b * L * c ∈ J^(r+1) ∧
    W^2 * (G * H) - ε * W₂ * g * h * L * c ∈ J^(r+1) ∧
    (ε * W₂ * g * h * L * c ∉ J^(r+1) → G * H ∉ J^(r+1))

/-- Mixed triple restrictions span the full symmetric transfer power Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mixedTripleTransferSpan : Prop :=
  ∀ (ι R : Type) [Fintype ι] [CommRing R] [Algebra ℂ R]
    (sign : ι → Bool) (x : ι → R) (U : Submodule ℂ R) (q : ℕ),
    let L := fun y : ι → ℂ => ∑ i, y i • x i
    q + 2 < Fintype.card ι →
    (∃ a b, sign a ≠ sign b) →
    (∀ i j k, sign i ≠ sign j → k ≠ i → k ≠ j →
      ∀ y : ι → ℂ, y i = y j → y i = y k → (L y)^q ∈ U) →
    ∀ y : Fin q → ι → ℂ, (∏ h, L (y h)) ∈ U

/-- Leading normal coefficients at crossing simple poles and their lower residues Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingPoleResidue : Prop :=
  ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
    (J : Ideal R) (q : ℕ) (s : I → R) (a₀ : R) (a : I → R),
    let Z := fun i => Ideal.span ({s i} : Set R)
    let D := ∏ i, s i
    let E := fun i => ∏ j ∈ Finset.univ.erase i, s j
    let F := fun (r : R) (v : I → R) => D * r + ∑ i, E i * v i
    J.IsPrime →
    (∀ i, s i ∉ J) →
    (∀ k, k = q ∨ k = q+1 → ∀ d x : R, d ∉ J → d*x ∈ J^k → x ∈ J^k) →
    (∀ i k, k = q ∨ k = q+1 → ∀ x : R,
      E i * x ∈ J^k ⊔ Z i → x ∈ J^k ⊔ Z i) →
    (∃ d : R, d ∉ J ∧ d * F a₀ a ∈ J^q) →
    ∃ b c : I → R,
      (∀ i, a i = b i + s i*c i ∧ b i ∈ J^q) ∧
      a₀ + ∑ i, c i ∈ J^q ∧
      F a₀ a = F (a₀ + ∑ i, c i) b ∧
      ∀ i (g g₀ h h₀ : R), a i - g*h ∈ Z i →
        g - g₀ ∈ J ⊔ Z i → h - h₀ ∈ J^(q+1) ⊔ Z i → h₀ ∈ J^q →
        b i - g₀*h₀ ∈ J^(q+1) ⊔ Z i * J^q ∧
        (g₀*h₀ ∉ J^(q+1) ⊔ Z i * J^q →
          ∀ d : R, d ∉ J → d * F a₀ a ∉ J^(q+1))

/-- Lifted pivot roots replace scattering rows by the exact node products over rings Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.reciprocalNodeRows : Prop :=
  ∀ (R ι κ : Type) [CommRing R] [Fintype ι] (z p q r s : ι → R)
    (e : ι → ι → R) (U : Finset ι) (D : Finset κ) (a : κ → R) (f : κ → ι → R),
    IsUnit (2 : R) →
    (∀ i j : ι, i ≠ j → IsUnit (z i-z j)) →
    (∑ i, p i) = 0 → (∑ i, q i) = 0 → (∑ i, r i) = 0 → (∑ i, s i) = 0 →
    (∀ i j : ι, e i j = -e j i) →
    (∀ i j : ι, (z i-z j)*e i j = p i*s j+s i*p j-q i*r j-r i*q j) →
    U.card ≤ D.card + 3 →
    (∀ b ∈ D, ∀ c ∈ D, b ≠ c → IsUnit (a b-a c)) →
    (∀ b ∈ D, ∀ i : ι, (a b-z i)*f b i = 1) →
    (∀ b ∈ D, ∑ i, f b i*p i = 0) →
    let E := fun i => ∑ j, e i j
    let X := fun b => ∑ i, f b i*r i
    let Y := fun b => ∑ i, f b i*q i
    (∀ b ∈ D, ∀ l m n : R,
       ∑ i, (f b i - (l+m*z i+n*(z i)^2))*E i = -(X b*Y b)) ∧
    ((∀ i : ι, E i = 0) ↔
      (∀ i : ι, i ∉ U → E i = 0) ∧ (∀ b ∈ D, X b*Y b = 0))

/-- Moment constraints on transverse gravity products and recovery modulo sign Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.normalMomentProjection : Prop :=
  ∀ (K I A : Type) [Field K] [Fintype I] [Fintype A] [DecidableEq A]
    (p z : I → K) (a : A → K),
    let u := fun (j : A) (i : I) => (a j - z i)⁻¹
    Function.Injective a → (∀ j i, a j ≠ z i) →
    (∑ i, p i) = 0 → (∀ j, (∑ i, p i * u j i) = 0) →
    (∀ (S : Finset A) (c d : A → K),
      (∑ i, p i * ∏ j ∈ S, (c j + d j * u j i)) = 0) ∧
    (∀ (b c d : K) (j k : A),
      (∑ i, p i * (b + c * z i + d * z i ^ 2) * u j i * u k i) =
      if j = k then (b + c * a j + d * a j ^ 2) * ∑ i, p i * u j i ^ 2 else 0) ∧
    (5 ≤ Fintype.card A → (∀ j, (∑ i, p i * u j i ^ 2) ≠ 0) →
      ∀ (b c d : K) (x y : A → K),
      (∀ j k, x j * x k - y j * y k =
        ∑ i, p i * (b + c * z i + d * z i ^ 2) * u j i * u k i) →
      (b = 0 ∧ c = 0 ∧ d = 0) ∧ (x = y ∨ x = -y))

/-- Central reconstruction and detection of the divided product at repeated scalar roots Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.dividedConductorProduct : Prop :=
  ∀ (A S I K L : Type) [CommRing A] [CommRing S]
      [Fintype I] [DecidableEq I] [Fintype K] [Fintype L] [DecidableEq L]
      (π : A →+* S) (j : S →+ A) (b : K → Matrix I I A)
      (U M : Matrix I I S) (C : K → Matrix I I S)
      (V W : Matrix L L S) (H : Finset L) (t : A),
    U.det = 1 →
    (∀ k, π.mapMatrix (b k) = U * M * C k) →
    (∀ s : S, ∃ a : K → A, s = ∑ k, π (a k) * (C k).det) →
    (∀ x y, j (π x * y) = x * j y) →
    (∀ x, π (j x) = M.det * V.det * x) →
    (∀ i l, V i l = if l ∈ H then π t * W i l else W i l) →
    let c := M.det * W.det
    let D := fun x y => j (c*x*y)
    V.det = π (t^H.card) * W.det ∧
    (∀ s, ∃ z : A, π z = M.det * s) ∧
    (∀ y, ∃ z : A, π z = c*y ∧ ∀ x,
      D x y = z*j x ∧ j x*j y = t^H.card * D x y) ∧
    (∀ x y, D x y = D y x) ∧
    (∀ x y z, D (c*x*y) z = D x (c*y*z)) ∧
    (∀ (J : Ideal A) (x y a b : S),
      j x - j a ∈ J → j y - j b ∈ J →
      D x y - D a b ∈ J ∧
      j x * j y - j a * j b ∈ Ideal.span ({t} : Set A)^H.card * J) ∧
    (∀ (s : Finset ℕ) (f : ℕ → S) (x : S),
      (∏ i ∈ s, j (f i)) * j x =
        t^(H.card*s.card) * j (c^s.card * (∏ i ∈ s, f i) * x)) ∧
    ((∀ x : S, (∀ y, j (x*y) = 0) → x = 0) →
      ∀ s : Finset ℕ, (∀ (f : ℕ → S) (x : S),
        j (c^s.card * (∏ i ∈ s, f i) * x) = 0) ↔ c^s.card = 0) ∧
    ((∀ x : S, (∀ y, j (x*y) = 0) → x = 0) →
      let d := Fintype.card I
      let q := H.card
      ∀ (Y P : Type) [CommRing Y] [Fintype P] (ρ : S →+* Y) (e : Y →+ S)
        (B : Matrix (Fin (d+q)) (Fin (d+q)) Y)
        (f : Fin (d+q) ≃ L) (g : Fin (d+q) ≃ I ⊕ Fin q)
        (N : P → Matrix (Fin q) (Fin q) Y) (C' : P → Matrix I (Fin q) Y)
        (Z : P → Matrix L L S),
      Function.Surjective ρ → Function.Injective e →
      (∀ x, e (ρ x) = M.det*x) → B.det = 1 →
      (∀ i, (ρ.mapMatrix (Z i)).submatrix f f =
        B.submatrix id (finRotate (d+q) ^ q) *
          (Matrix.fromBlocks (ρ.mapMatrix M) (C' i) 0 (N i)).submatrix g g) →
      (∀ y : Y, ∃ a : P → A, y = ∑ i, ρ (π (a i)) * (N i).det) →
      (∀ x y, j x = j y → ρ x = ρ y) ∧
      (∀ x y i, j (M.det * (Z i).det * x * y) =
        j (e ((-1 : Y)^(d*q) * (ρ M.det * ρ x * ρ y) * (N i).det))) ∧
      (∀ x y, (∀ i, j (M.det * (Z i).det * x * y) = 0) ↔
        ρ M.det * ρ x * ρ y = 0))

/-- Independent crossing coefficients give a nonsingular projective sum of products Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.crossingProductSmoothness : Prop :=
  ∀ (I K A E : Type) [Fintype I] [Fintype K] [Fintype A]
    [DecidableEq I] [DecidableEq K] [Field E]
    (m : I → K → A → E) (c : I → E) (D : I → E →+ E),
    let L := fun (x : A → E) i j => ∑ a, m i j a * x a
    let P := fun (x : A → E) i => ∏ j, L x i j
    let B := fun (x : A → E) i j =>
      c i * ∏ r ∈ Finset.univ.erase j, L x i r
    (∀ i u v, D i (u * v) = u * D i v + v * D i u) →
    (∀ i h, D i (c h) = if h = i then 1 else 0) →
    (∀ i h j a, D i (m h j a) = 0) →
    (∀ f : I → K, ∀ b : I → E,
      (∀ a, ∑ i, b i * m i (f i) a = 0) → ∀ i, b i = 0) →
    (∀ f g : I → K, (∀ i, f i ≠ g i) → ∀ x : A → E,
      (∀ i, L x i (f i) = 0) → (∀ i, L x i (g i) = 0) → x = 0) →
    ∀ x : A → E, (∑ i, c i * P x i) = 0 →
      (∀ a, ∑ i, ∑ j, B x i j * m i j a = 0) → x = 0

/-- Separating internal helicity assignments and detecting the exact leading order on a tree Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.treeHelicitySeparation : Prop :=
  ∀ (K S : Type) [Field K] [Fintype S] (n : ℕ) (X : Fin n → Type)
    (code : S → Fin n → Bool) (f : ∀ i, S → X i → K),
    Function.Injective code →
    (∀ i a b, (∀ j, j ≤ i → code a j = code b j) → f i a = f i b) →
    (∀ i a, ∃ x, f i a x ≠ 0) →
    (∀ i a b, (∀ j, j < i → code a j = code b j) → code a i ≠ code b i →
      ∃ x y, f i a x * f i b y ≠ f i a y * f i b x) →
    let P := fun a (x : ∀ i, X i) => ∏ i, f i a (x i)
    (∀ a, ∃ (z : ∀ i, Bool → X i) (w : Fin n → Bool → K),
      ∀ c : S → K,
        (∑ u : Fin n → Bool, (∏ i, w i (u i)) *
          ∑ b, c b * P b (fun i => z i (u i))) = c a) ∧
    ∀ (R : Type) [CommRing R] (ρ : R →+* K) (t : R) (d : S → ℕ) (q : ℕ)
      (g : S → (∀ i, X i) → R) (c : S → K),
      ρ t = 0 → (∀ a b : R, t*a = t*b → a = b) →
      (∀ a, q ≤ d a) → (∃ a, d a = q ∧ c a ≠ 0) →
      (∀ a x, ρ (g a x) = c a * P a x) →
      let M := fun x => ∑ a, t ^ d a * g a x
      (∀ x, t ^ q ∣ M x) ∧ ∃ x, ¬ t ^ (q+1) ∣ M x

/-- Exact changes of the two node coordinates under moving spinor pivots Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.transferPivotChange : Prop :=
  ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    (φ ψ : R →ₐ[A] A) (p q r s u v : R),
    (∀ z : R, p*z = 0 → z = 0) → φ p = 0 → p*s = q*r →
    let X := φ r
    let Y := φ q
    q = p*u + algebraMap A R Y → r = p*v + algebraMap A R X →
    X*Y = 0 ∧ s = p*u*v + u*algebraMap A R X + v*algebraMap A R Y ∧
    ∀ a b c d e f g h k : A,
      let M := fun l m i j : A =>
        l*i*ψ p + l*j*ψ q + m*i*ψ r + m*j*ψ s
      let L := a+b*ψ v
      let T := e+f*ψ u
      let U := k*M c d e f
      let V := k*M a b g h
      IsUnit k → IsUnit L → IsUnit T → IsUnit (a*d-b*c) → IsUnit (e*h-f*g) →
      M a b e f = 0 →
      L*U = k*(a*d-b*c)*T*X ∧ T*V = k*(e*h-f*g)*L*Y ∧ U*V = 0 ∧
      (∀ z : A, (U ∣ z ↔ X ∣ z) ∧ (V ∣ z ↔ Y ∣ z)) ∧
      (L = T → a*d-b*c = e*h-f*g → U-V = k*(a*d-b*c)*(X-Y))

/-- The Sylvester shifts force the transverse order of a supported gravity product Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.rankThreeConductorPower : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (J : Ideal R)
    (d D : ℕ) (l h f g : Polynomial B)
    (lift : B →ₗ[R] A) (trace : A →ₗ[R] R),
    d ≤ D → l.natDegree ≤ d → h.natDegree ≤ d →
    f.natDegree ≤ D → g.natDegree ≤ D → IsUnit (l.coeff 0) →
    (∀ i, (l*g - h*f).coeff i ∈ J.map (algebraMap R B)) →
    let c := l.resultant h d d * f.resultant g D D
    (∀ x y, lift x * lift y = lift (c * x * y)) →
    f.resultant g D D ∈ (J.map (algebraMap R B)) ^ (D-d) ∧
    ∀ u v, lift u * lift v ∈ (J.map (algebraMap R A)) ^ (D-d) ∧
      trace (lift u * lift v) ∈ J ^ (D-d)

/-- Three crossing residues force the leading Hessian determinant coefficient Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.crossingHessianDeterminant : Prop :=
  ∀ (R S K I : Type) [CommRing R] [CommRing S] [IsDomain S] [Field K]
    [DecidableEq I] [Fintype I] (cut : R →+* S) (meet : S →+* K)
    (x y z : R) (A : Matrix I I R)
    (B C D : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) R),
    cut x = 0 → cut y ≠ 0 → cut z ≠ 0 → meet (cut y) = 0 → meet (cut z) = 0 →
    cut A.det ≠ 0 →
    (∀ j, B (.inr 1) j = 0) → (∀ j, C (.inr 0) j = 0) →
    B (.inr 0) (.inr 1) = 0 → C (.inr 1) (.inr 0) = 0 →
    meet (cut (B (.inr 0) (.inr 0))) ≠ 0 →
    meet (cut (C (.inr 1) (.inr 1))) ≠ 0 →
    let N := (y*z) • Matrix.fromBlocks A 0 0 (0 : Matrix (Fin 2) (Fin 2) R)
      + (x*z) • B + (x*y) • C + (x*y*z) • D
    ∃ r : R, N.det = x^2*y*z*r ∧ cut r ≠ 0 ∧
      cut r = (cut y * cut z) ^ Fintype.card I * cut A.det *
        ((cut ((B (.inr 0) (.inr 0)) + y*D (.inr 0) (.inr 0))) *
         (cut ((C (.inr 1) (.inr 1)) + z*D (.inr 1) (.inr 1))) -
         cut (y*D (.inr 0) (.inr 1)) * cut (z*D (.inr 1) (.inr 0)))

/-- Orthogonal interpolation directions and a quadratic lower bound at Lorentzian MHV zeros Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.lorentzianRootFrame : Prop :=
  ∀ (I J : Type) [Fintype I] [Nonempty I] (q x : I → ℝ) (r : J → ℝ),
    let B := fun j i => (r j - x i)⁻¹
    (∀ i : I, 0 < q i) →
    (∀ i : I, x i ≠ 0) →
    Function.Injective r →
    (∀ (j : J) (i : I), r j ≠ x i) →
    (∀ j : J, ∑ i, q i * x i * B j i = 0) →
    ((∀ j k : J, j ≠ k → ∑ i, q i * (x i * B j i) * B k i = 0) ∧
     (∀ j : J, 0 < r j * ∑ i, q i * (x i * B j i) * B j i) ∧
     ∀ (a b : I → ℝ) (s : ℝ),
       let D := fun i => (s - a i) ^ 2 + b i ^ 2
       let R := ∑ i, q i * (a i * (s - a i) + b i ^ 2) / D i
       (∀ i : I, 0 < D i) →
       (∑ i, q i * (a i * (s - a i) - b i ^ 2) / D i) = 0 →
       R = 2 * ∑ i, q i * b i ^ 2 / D i ∧
       (∀ i k : I, ∀ m : ℝ, 0 < m → (∀ l : I, m * D l ≤ q l) →
        m * (a i * b k - a k * b i)^2 ≤ (a i ^ 2 + a k ^ 2) * R))

/-- Ordinary determinant reconstruction of the leading gauge product after arbitrary specialization Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.skewProductDeterminant : Prop :=
  ∀ (A S I Q K : Type) [CommRing A] [CommRing S]
      [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype K]
      (π : A →+* S) (t : A) (F Z : Matrix (I ⊕ Q) I A) (W : Matrix (I ⊕ Q) Q A)
      (Y : Matrix (I ⊕ Q) Q A) (B : K → Matrix I I A) (C : K → Matrix I Q A)
      (V : Matrix I Q S),
    let T := fun k (u : A) => Matrix.fromBlocks
      (Matrix.fromCols F (u • W)) (u • Z) (Matrix.fromCols 0 (C k)) (B k)
    let M := fun k => (Matrix.fromCols F Y).det * (B k).det
    let D := fun k => (T k 1).det
    (∀ x : A, t*x = 0 → x = 0) →
    (∀ k x, π x = 0 → M k * x = 0) →
    (∀ k, (C k).map π + (B k).map π * V = 0) →
    π t • (W.map π + Z.map π * V) = Y.map π + F.map π * V →
    (∀ k, (T k t).det = t^(Fintype.card Q) * D k ∧ π ((T k t).det) = π (M k)) ∧
    (∀ k l, M k * M l = t^(Fintype.card Q) * (M k * D l)) ∧
    (∀ (R : Type) [CommRing R] (ρ : A →+* R),
      let m := fun a : K → R => ∑ k, a k * ρ (M k)
      let d := fun a : K → R => ∑ k, a k * ρ (D k)
      (∀ a b, m a * m b = (ρ t)^(Fintype.card Q) * (m a * d b)) ∧
      (∀ a b, m a * d b = m b * d a) ∧
      (∀ a b c e, m a = m c → m b = m e → m a * d b = m c * d e))

/-- The three ten-point merged interpolation polynomials have no quadratic compatibility obstruction Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.tenPointCatalecticant : Prop :=
  ∀ (a b c : Fin 3 → ℂ),
    let X : Polynomial ℂ := Polynomial.X
    let P := fun i : Fin 3 => Polynomial.C (a i) + Polynomial.C (b i) * X +
      Polynomial.C (c i) * X^2
    let D₀ := X^2 + X - Polynomial.C ((1 : ℂ)/2)
    let D₁ := (X-1)^2 + 1
    let D₂ := X^2
    let G := X*(X-1)^2
    G*X ∣ P 1*D₂^2 - P 2*D₁^2 →
    G*(4*X-1) ∣ P 2*D₀^2 - P 0*D₂^2 →
    G*(4*X+9) ∣ P 0*D₁^2 - P 1*D₀^2 →
    ∀ i : Fin 3, a i = 0 ∧ b i = 0 ∧ c i = 0

/-- Division and recovery of the pairing from compatible regularized ordering matrices Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.compatibleKernelLift : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (ρ : R →+* S)
    (X Y : Type) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (A : Y →ₗ[R] X) (U : X →ₗ[R] Y) (z : R),
    ρ z = 0 →
    (∀ r s : R, z*r = z*s → r = s) →
    (∀ x y : X, z • x = z • y → x = y) →
    (∀ x, A (U x) = z • x) → (∀ y, U (A y) = z • y) →
    (∀ b v, U b = z • v ↔ b = A v) ∧
    (∀ (c : Y →ₗ[R] R) (u : X →ₗ[R] R),
      (∀ x, c (U x) = z * u x) ↔ (∀ y, c y = u (A y))) ∧
    ∀ (b : X) (c : Y →ₗ[R] R) (v v₀ : Y) (u u₀ : X →ₗ[R] R),
      U b = z • v → (∀ x, c (U x) = z * u x) →
      (∀ f : X →ₗ[R] R, ρ (f b) = ρ (f (A v₀))) →
      (∀ y, ρ (c y) = ρ (u₀ (A y))) →
      ρ (c (U b)) = 0 ∧ z ∣ c (U b) ∧
        ∀ q : R, c (U b) = z * q → ρ q = ρ (u₀ (A v₀))

/-- Independent root selections and simultaneous detection by products of linear forms Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.crossingRootSelection : Prop :=
  ∀ (K V ι κ : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [Fintype κ] [Nonempty κ]
    (r : ι → κ → V →ₗ[K] K) (a b : ι),
    let L := fun i : ι => ⨅ j : κ, LinearMap.ker (r i j)
    a ≠ b → Module.finrank K V = Fintype.card ι →
    (∀ i : ι, Module.finrank K (L i) = 1) →
    L a ⊓ L b = ⊥ →
    (∀ f g : ι → κ, ∃ (σ : K ≃+* K) (T : V ≃ V),
      T 0 = 0 ∧ ∀ (i : ι) (x : V), r i (g i) (T x) = σ (r i (f i) x)) →
    ∀ x : V, (∀ i : ι, (∏ j : κ, r i j x) = 0) → x = 0

/-- Boolean probes recover the full squarefree momentum ideal of a split translation product Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.translationProbeSpan : Prop :=
  ∀ (R M I A V : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype I] [Fintype A] [DecidableEq A]
    (p : I → M) (y : A → I → R) (o : I) (L : V → A → R)
    (b : Finset A → V),
    (∀ (s : Finset A) (a : A), L (b s) a = y a o + (if a ∈ s then 1 else 0)) →
    let T := fun (v : V) (u : R) =>
      ∑ i : I, (∏ a : A, (L v a + u * (y a i - y a o))) • p i
    let μ := fun (s : Finset A) => ∑ i : I, (∏ a ∈ s, y a i) • p i
    Submodule.span R (Set.range (fun s => T (b s) 1)) =
      Submodule.span R (Set.range μ) ∧
    Submodule.span R (Set.range (fun z : V × R => T z.1 z.2)) =
      Submodule.span R (Set.range μ)

/-- Squarefree momentum moments imply the marked rank-one polynomial Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.normalMomentInterpolation : Prop :=
  ∀ (R I U : Type) [CommRing R] [Nontrivial R] [Fintype I] [DecidableEq I]
      [Fintype U] [DecidableEq U] (z : I → R) (y : U → I → R)
      (p : Fin 3 → I → R) (D : ℕ) (T : Polynomial R) (v : I → R),
    let m := fun (s : Finset U) i => ∏ a ∈ s, y a i
    let H := fun i => ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))
    let P := fun a => ∑ i, Polynomial.C (p a i) * H i
    let Q := fun a => ∑ i, Polynomial.C (p a i * v i) * H i
    D + 2 ≤ Fintype.card I →
    2 * (Fintype.card I - D - 2) < Fintype.card I →
    T.natDegree ≤ D →
    (∀ i j, i ≠ j → IsUnit (z i - z j)) →
    (∀ i, v i * Polynomial.eval (z i) T = 1) →
    (∀ i, p 0 i * p 2 i = (p 1 i)^2) →
    (∀ (s : Finset U) a, ∑ i, p a i * m s i = 0) →
    (∀ j ≤ D, ∃ c : Finset U → R,
      ∀ i, v i * (z i)^j = ∑ s, c s * m s i) →
    (∀ a, P a = T * Q a) ∧
    (∀ a, (Q a).natDegree ≤ Fintype.card I - D - 2) ∧
    Q 0 * Q 2 = (Q 1)^2 ∧ P 0 * P 2 = (P 1)^2

/-- A full-support dual and a rank defect force a common rational evaluation pencil Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fullSupportPencilExtension : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] (b : ℕ) (z y w : ι → K),
    let P := {x : ι → K | ∃ U V : Polynomial K, U.natDegree < b ∧ V.natDegree < b ∧
      ∀ i, x i = U.eval (z i) + y i * V.eval (z i)}
    1 < b → b ≤ Fintype.card ι → Function.Injective z → (∃ i j, y i ≠ y j) →
    (∀ i, w i ≠ 0) → (∀ x ∈ P, ∑ i, w i * x i = 0) →
    Module.finrank K (Submodule.span K P) < 2*b →
    ∃ f g : Polynomial K, IsCoprime f g ∧
      (∀ i, g.eval (z i) ≠ 0 ∧ f.eval (z i) = y i * g.eval (z i)) ∧
      let d := max f.natDegree g.natDegree
      0 < d ∧ d < b ∧ b+d < Fintype.card ι ∧
      ∀ x : ι → K, x ∈ P ↔
        (∃ W : Polynomial K, W.natDegree < b+d ∧
          ∀ i, g.eval (z i) * x i = W.eval (z i))

/-- The projected image of two marked sections meeting to first order Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.nestedMomentImage : Prop :=
  ∀ (R : Type) [CommRing R] (I : Type) (s : R) (f g : I → R),
    (∀ x y : R, s * x = s * y → x = y) →
    (∀ i : I, s ∣ f i - g i) →
    (∃ i j : I, ∃ u : R, IsUnit u ∧
      (f i - f j) - (g i - g j) = s * u) →
    let A := Algebra.adjoin R (Set.range fun i : I => (f i, g i))
    let b := fun x y : R => (x + s * y, x)
    (∀ p : R × R, p ∈ A ↔ s ∣ p.1 - p.2) ∧
    (∀ p : R × R, p ∈ A ↔ ∃! w : R × R, p = b w.1 w.2) ∧
    (∀ x y z t : R, b x y * b z t = b (x * z) (x * t + y * z + s * y * t)) ∧
    (∀ (J : Ideal R) (p : A) (x y : R), p.val = b x y →
      (p ∈ Ideal.map (algebraMap R A) J ↔ x ∈ J ∧ y ∈ J)) ∧
    (∀ (J : Ideal R), s ∈ J → J ≠ ⊤ →
      ∃ e : A, e.val = (s, 0) ∧ e ∉ Ideal.map (algebraMap R A) J ∧
        e ^ 2 ∈ Ideal.map (algebraMap R A) J)

/-- Linearized reciprocal moments force a common motion of the marks Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.reciprocalMomentMotion : Prop :=
  ∀ (K ι κ ρ : Type) [Field K] [Fintype ι] [Nonempty κ]
      (p : ρ → ι → K) (z : ι → K) (r : κ → K) (y v : κ → ι → K)
      (o b c : ι),
    z o ≠ z b → z o ≠ z c → z b ≠ z c →
    Function.Injective r → (∀ a i, (r a-z i)*y a i = 1) →
    let f := fun (S : Finset κ) (i : ι) => ∏ a ∈ S, y a i
    let d := fun (S : Finset κ) (i : ι) => ∑ a ∈ S, y a i*v a i
    (∀ j S, ∑ i, p j i * f S i = 0) →
    (∀ a t : κ, a ≠ t → ∀ w : ι → K, w o = 0 → w b = 0 → w c = 0 →
      (∀ j S, a ∉ S → t ∉ S → ∑ i, p j i * f S i * y a i * y t i * w i = 0) →
      ∀ i, w i = 0) →
    ((∀ j S, ∑ i, p j i * f S i * d S i = 0) ↔
      (∀ j a, ∑ i, p j i * y a i ^ 2 * v a i = 0) ∧
      ∃ (u : ι → K) (h A B : κ → K), u o = 0 ∧ u b = 0 ∧ u c = 0 ∧
        ∀ a i, v a i = u i - h a + A a*(r a-z i) + B a*(r a-z i)^2)

/-- Two diagonal moment forms force rigidity of the unused-root coefficients Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticUnusedPoleRigidity : Prop :=
  ∀ (K I X : Type) [Field K] [Fintype I] [Fintype X] [DecidableEq X]
    (o : I) (A H : I → X → K) (z : X → K) (B : X → I → K),
    (2 : K) ≠ 0 → Function.Injective z →
    (∀ x y, ∑ i, B x i * (A i y - A o y) = if x = y then 1 else 0) →
    (∀ i j, ∑ x, (A i x - A j x) * (H i x - H j x) = 0) →
    (∀ i j, ∑ x, z x * ((A i x - A j x) * (H i x - H j x)) = 0) →
    ∀ i j, H i = H j

/-- An unused root cancels all pair and triple moments while retaining a quartic obstruction Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.cubicMomentArc : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (x a b c : K),
    x ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a - x ≠ 0 → a + x ≠ 0 → b - x ≠ 0 → b + x ≠ 0 →
    c - x ≠ 0 → c + x ≠ 0 → b - a ≠ 0 → c - b ≠ 0 → a - c ≠ 0 →
    let r := fun t : K => 1 / (t-x)
    let e := fun t : K => r t / (t+x)
    let u := fun t : K => (3*x-t)*e t/(2*t)
    let Z := fun s t : K => 3*x/(2*s*t*(t-s))
    let T := fun s t : K => (Z s t + u s) * e t
    let L := fun (i j k s t : K) =>
      (i+j*t^2+k*t^4)*T s t - j*u s - k*((s^2+t^2)*u s + 1/2)
    r b/r a*e a - r a/r b*e b ≠ 0 ∧
    ∀ i j k : K,
      let f := i + j*x^2 + k*x^4
      let h := L i j k
      let D := fun s t v : K => (h s t - h s v)/(v-t) + f*e s*e t*r v
      h a b + h b a + f*e a*e b = 0 ∧ D a b c + D b c a + D c a b = 0

/-- Restoring the marked determinant ideal from moving pole products and first derivatives Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.momentThickening : Prop :=
  ∀ (R ι : Type) [CommRing R] [Nontrivial R] [DecidableEq ι]
    (S U D : Finset ι) (a : ι → R) (A B C L H E : Polynomial R),
    D ⊆ U → U ⊆ S →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (a i - a j)) →
    (∀ i ∈ S, IsUnit (H.eval (a i))) →
    (∀ i ∈ U, A.eval (a i) = 0) →
    A * L - B * C = H * E →
    E.natDegree < S.card + D.card →
    (E = 0 ↔
      (∀ i ∈ U, B.eval (a i) * C.eval (a i) = 0) ∧
      (∀ i ∈ S \ U, (A * L - B * C).eval (a i) = 0) ∧
      (∀ i ∈ D, A.derivative.eval (a i) * L.eval (a i) =
        B.derivative.eval (a i) * C.eval (a i) +
        B.eval (a i) * C.derivative.eval (a i)))

/-- Recovery of a projective mark by the Hessian coefficients of a normal product Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.normTransferMark : Prop :=
  ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
      (x a b : I → R) (z : R),
    let n := Fintype.card I
    let H := fun (s : Finset I) => ∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (x i))
    let G := H Finset.univ
    let D := fun (s : Finset I) (v : I → R) =>
      ∑ i ∈ s, Polynomial.C (v i) * H (s.erase i)
    let B := fun (v w : I → R) =>
      D Finset.univ v * D Finset.univ w -
        G * ∑ i, Polynomial.C (v i) * D (Finset.univ.erase i) w
    let W := B (fun _ => 1) x
    0 < n →
    (∀ i, IsUnit (x i)) →
    (∀ j : ℕ, j < n → IsUnit ((j:R)+1)) →
    (∀ i, a i * b i = z * x i) →
    W = Polynomial.derivative (Polynomial.X * Polynomial.derivative G) * G -
        Polynomial.X * Polynomial.derivative G * Polynomial.derivative G ∧
    B a b = Polynomial.C z * W ∧
    ∃ r : Fin n → R, (∑ i : Fin n, r i * W.coeff i.val) = 1 ∧
      (∑ i : Fin n, r i * (B a b).coeff i.val) = z

/-- The soft mixed moment and primitive direction identity force a single reciprocal pole Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softPairMarking : Prop :=
  ∀ (I R K : Type) [Fintype R] [Field K] (z x : I → K) (a : R → K)
      (g f N M : Polynomial K) (s : ℕ) (c d : ℕ → K),
    let T : Polynomial K := ∏ j, (Polynomial.X - Polynomial.C (a j))
    let P := T*g^2
    let pull := fun h : ℕ → K => ∑ i ∈ Finset.range (s+1),
      Polynomial.C (h i) * N^i * P^(s-i)
    (∃ i j, x i ≠ x j) → Function.Injective a → (∀ i j, z i ≠ a j) →
    (∀ i, g.eval (z i) ≠ 0) → (∀ j, g.eval (a j) ≠ 0) →
    Function.Injective (fun j => f.eval (a j) / g.eval (a j)) →
    IsCoprime g f → N.natDegree ≤ Fintype.card R + 2*g.natDegree →
    (∀ i, N.eval (z i) = x i * P.eval (z i)) →
    N*f^2 = M*g^2 → c s ≠ 0 → g * pull d = f * pull c →
    ∃ j : R, ∃ b u : K, u ≠ 0 ∧ ∀ i, x i = b + u / (z i - a j)

/-- The algebra of two projected markings and the obstruction to separating them by regular linear measurements Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.projectedStarImage : Prop :=
  ∀ (R : Type) [CommRing R] (ι : Type) (f g : ι → R) (s t : R),
    let I := Ideal.span (Set.range fun i : ι => f i - g i)
    let A := Algebra.adjoin R (Set.range fun i : ι => (f i, g i))
    s ∈ I → t ∈ I → (∀ a b : R, s * a = s * b → a = b) →
    (∀ a : R, s ∣ t * a → s ∣ a) →
    (∀ p : R × R, p ∈ A ↔ p.1 - p.2 ∈ I) ∧
    (∀ (J : Ideal R) (p : A), p ∈ Ideal.map (algebraMap R A) J ↔
      p.val.2 ∈ J ∧ p.val.1 - p.val.2 ∈ J * I) ∧
    (∀ L : A →ₗ[R] R, ∃! w : R × R, ∀ p : A,
      L p = w.1 * p.val.1 + w.2 * p.val.2) ∧
    (∀ (J : Ideal R) (x : R), x ∈ I → x ∉ J * I → I ≤ J →
      ∃ p : A, p.val = (x, 0) ∧ p ∉ Ideal.map (algebraMap R A) J ∧
        p ^ 2 ∈ Ideal.map (algebraMap R A) J ∧ ∀ L : A →ₗ[R] R, L p ∈ J)

/-- The square-zero alternating products in the relative moment equations Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.momentWedgeNilpotents : Prop :=
  ∀ (ι : Type) [Fintype ι], 4 ≤ Fintype.card ι →
    (∀ (R : Type) [CommRing R] (x y : ι → R) (A B C : R),
      (∀ i j, i ≠ j → x i*x j=A ∧ y i*y j=B ∧ x i*y j+x j*y i=C) →
      let w := fun i j => x i*y j-x j*y i
      (∀ i j k, w i j*x k=0 ∧ w i j*y k=0) ∧
      (∀ i j k l, w i j*w k l=0)) ∧
    (∀ (K : Type) [Field K] [CharZero K] (a b : ι), a ≠ b →
      let R := DualNumber (DualNumber K)
      ∃ x y : ι → R,
        (∀ i j, i ≠ j → x i*x j=0 ∧ y i*y j=0 ∧ x i*y j+x j*y i=0) ∧
        (∀ i, i ≠ a → i ≠ b → x i=0 ∧ y i=0) ∧
        x a*y b-x b*y a ≠ 0)

/-- Six unique coordinates in the bivariate polynomial scattering quotient over a ring Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointCriticalFrame : Prop :=
  ∀ (R : Type) [CommRing R] (p q r s d t a b c e k u : R),
    u * (1 - t * (p*t + q)) = 1 →
    let A : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let B : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
    let G : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let L : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let F : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C A + Polynomial.C B * Polynomial.X)
    let J : Polynomial (Polynomial R) := Polynomial.C G + Polynomial.C L * Polynomial.X
    ∀ h : Polynomial (Polynomial R), ∃! z : Polynomial R × Polynomial R,
      z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
      ∃ m n : Polynomial (Polynomial R),
        h = Polynomial.C z.1 + Polynomial.C z.2 * Polynomial.X + F*m + J*n

/-- Uniqueness of a normalized reciprocal norm from its binary restriction and the mark equations Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.unsplitMarkStep : Prop :=
  ∀ (R : Type) [CommRing R] (q : ℕ) (z : R)
      (D : Polynomial R → Polynomial R) (F G : ℕ → Polynomial R),
    let B := fun (L : Polynomial R → Polynomial R) (p r : Polynomial R) =>
      L p * D r - p * L (D r)
    let W := fun (p r : Polynomial R) =>
      Polynomial.derivative p * r - p * Polynomial.derivative r
    let eqn := fun (P : ℕ → Polynomial R) (j : ℕ) =>
      (∑ i ∈ Finset.range (j+1),
        Polynomial.C (((j-i:ℕ):R)+1) * W (P i) (P (j-i+1))) =
      Polynomial.C z * ∑ i ∈ Finset.range (j+1),
        (B Polynomial.derivative (P i) (P (j-i)) -
         Polynomial.C (z-1) * B D (P i) (P (j-i)))
    (∀ j : ℕ, j < q → IsUnit ((j:R)+1)) →
    F 0 = G 0 →
    (F 0).natDegree ≤ q →
    IsUnit ((F 0).coeff q) →
    (∀ j : ℕ, j < q → (F (j+1)).natDegree < q ∧ (G (j+1)).natDegree < q) →
    (∀ j : ℕ, j < q → eqn F j ∧ eqn G j) →
    ∀ j : ℕ, j ≤ q → F j = G j

/-- Strict dimension of a product of evaluation pencils determines the common marking Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.strictEvaluationProduct : Prop :=
  ∀ (ι α K : Type) [Fintype ι] [Fintype α] [Field K]
      (y : α → ι → K) (w : ι → K),
    let V := Submodule.span K (Set.range (fun S : Finset α => ∏ a ∈ S, y a))
    let h := Module.finrank K V
    2 ≤ Fintype.card α → (∀ a, Function.Injective (y a)) →
    (∀ i, w i ≠ 0) → (∀ x ∈ V, ∑ i, w i * x i = 0) →
    h + 2 ≤ Fintype.card ι → h < 2 * Fintype.card α →
    ∃ (z : ι → K) (f g : α → Polynomial K),
      Function.Injective z ∧
      (∀ a, IsCoprime (f a) (g a) ∧ 0 < max (f a).natDegree (g a).natDegree ∧
        ∀ i, (g a).eval (z i) ≠ 0 ∧ (f a).eval (z i) = y a i * (g a).eval (z i)) ∧
      (∑ a, max (f a).natDegree (g a).natDegree) + 1 = h ∧
      (∀ x : ι → K, x ∈ V ↔ ∃ p : Polynomial K, p.natDegree < h ∧
        ∀ i, x i * (∏ a, (g a).eval (z i)) = p.eval (z i)) ∧
      ∀ t r : ι → K, Function.Injective t → (∀ i, r i ≠ 0) →
        (∀ x : ι → K, x ∈ V ↔ ∃ p : Polynomial K, p.natDegree < h ∧
          ∀ i, x i = r i * p.eval (t i)) →
        ∃ A B : Polynomial K, IsCoprime A B ∧ max A.natDegree B.natDegree = 1 ∧
          ∀ i, B.eval (z i) ≠ 0 ∧ A.eval (z i) = t i * B.eval (z i)

/-- Independent integral monomial weights make the affine chart equations prime without saturation Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.coxEquationPrime : Prop :=
  ∀ (R E I A : Type) [CommRing R] [IsDomain R] [Fintype E] [Fintype I] [DecidableEq I]
      (J : I → Finset A) (c : I → A → R) (m : I → A → E → ℕ) (d : E → I → ℤ),
    let F := fun i : I => ∑ a ∈ J i, MvPolynomial.C (c i a) *
      ∏ e : E, (MvPolynomial.X e : MvPolynomial E R) ^ (m i a e)
    let L := Ideal.span (Set.range (fun i : I => F i - 1))
    (∀ i : I, F i ≠ 0) →
    (∀ i : I, ∀ a ∈ J i, ∀ j : I,
      (∑ e : E, d e j * (m i a e : ℤ)) = if i = j then 1 else 0) →
    L.IsPrime ∧ ∀ e : E, MvPolynomial.X e ∉ L

/-- The exterior scattering equations and the normalized logarithmic path chart over rings Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.logarithmicPathChart : Prop :=
  ∀ (R ι κ : Type) [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (S : κ → Finset ι) (l : ι → κ) (s : κ → R)
      (P : (κ → R) [⋀^ι]→ₗ[R] R) (C : κ → ι → R),
    let B := fun a b c : κ => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    let e := Pi.basisFun R κ
    let p := fun i : ι => e (l i)
    let f := fun x : κ → R => ∑ a : κ, x a • C a
    (∀ i : ι, S (l i) = {i}) →
    (∀ a : κ, (S a).Nonempty) →
    (∀ c : κ, (∃ i : ι, c = l i) ∨ ∃ a b : κ, B a b c) →
    ((P p = 1 ∧
      (∀ a : κ, ∀ i : ι, C a i = P (Function.update p i (e a))) ∧
      (∀ (x : ι → κ → R) (i : ι) (v : κ → R),
        P (Function.update x i v) =
          ∑ j : ι, P (Function.update p j v) * P (Function.update x i (p j))) ∧
      (∀ a b c : κ, B a b c → ∀ (x : ι → κ → R) (i j : ι), i ≠ j →
        P (Function.update (Function.update x i (e a - e c)) j (e b - e c)) = 0) ∧
      (∀ (x : ι → κ → R) (i : ι), P (Function.update x i s) = 0)) ↔
     ((∀ i : ι, C (l i) = Pi.basisFun R ι i) ∧
      (∀ a : κ, (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : κ, B a b c →
        C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b) ∧
      f s = 0 ∧
      ∀ x : ι → κ → R, P x = (Matrix.of (fun i => f (x i))).det))

/-- From eight ordered insertion equations to the six-point critical face and its gravity readout Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindSixCut : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S)
      (s12 s13 s23 s14 s15 s24 s25 s34 s35 s45 s46 s56 : R)
      (a b c d e f : Sˣ) (X : Bool → Fin 14 → R),
    let t := s45+s46+s56
    let F₄ := fun i => s14*X i 6 + (s14+s24)*X i 7
    let F₅ := fun i => s15*X i 8 + (s15+s25)*X i 9
    let U := fun i => -s12 * (
      (s14+s24)*(s15+s25+s45)*X i 0 + (s14+s24)*(s15+s25)*X i 1 +
      s14*(s15+s25+s45)*X i 2 + s14*(s15+s45)*X i 3 +
      (s14+s24)*s15*X i 4 + s14*s15*X i 5)
    let V := fun i => -s12 * (
      (s15+s25)*(s14+s24)*X i 0 + (s15+s25)*(s14+s24+s45)*X i 1 +
      (s15+s25)*s14*X i 2 + s15*s14*X i 3 +
      s15*(s14+s24+s45)*X i 4 + s15*(s14+s45)*X i 5)
    let x := -a / e
    let x' := -b / e
    let y := -c / f
    let y' := -d / f
    let p := (x'*y')⁻¹
    let q := -(x'*y*y')⁻¹
    let r := (x*y')⁻¹
    let s := -(x*y*y')⁻¹
    let J := (-(a:S)*(↑x⁻¹:S)^2 - (b:S)*(↑x'⁻¹:S)^2) *
      (-(c:S)*(↑y⁻¹:S)^2 - (d:S)*(↑y'⁻¹:S)^2)
    let G := fun i => (r:S)*φ (U i) + (s:S)*φ (V i)
    s12+s13+s23 = t → φ t = 0 → (∀ u v : R, t*u = t*v → u = v) →
    φ s13 = ↑a → φ s23 = ↑b → φ s46 = ↑c → φ s45 = ↑d →
    φ s12 = ↑e → φ s56 = ↑f →
    (∀ i,
      s56*X i 6 = s15*X i 5 + (s15+s45)*X i 3 + (s15+s45+s25)*X i 2 ∧
      s56*X i 7 = s15*X i 4 + (s15+s25)*X i 1 + (s15+s25+s45)*X i 0 ∧
      s46*X i 8 = s14*X i 3 + (s14+s45)*X i 5 + (s14+s45+s24)*X i 4 ∧
      s46*X i 9 = s14*X i 2 + (s14+s24)*X i 0 + (s14+s24+s45)*X i 1 ∧
      (s45+s46)*X i 10 + s46*X i 11 = t * F₄ i ∧
      s56*X i 10 + (s45+s56)*X i 11 = t * F₅ i ∧
      s13*X i 12 = s23*X i 10 + t*((s23+s34)*X i 7 + (s23+s34+s35)*X i 0) ∧
      s13*X i 13 = s23*X i 11 + t*((s23+s35)*X i 9 + (s23+s35+s34)*X i 1)) →
    ((x:S) + ↑x' = 1 ∧ (y:S) + ↑y' = 1) ∧
    (∀ (T : Type) [CommRing T] (ψ : S →+* T) (u v : T),
        (ψ ↑a*(u-1) + ψ ↑b*u = 0 ∧ ψ ↑c*(v-1) + ψ ↑d*v = 0) ↔
        (u = ψ ↑x ∧ v = ψ ↑y)) ∧
    IsUnit J ∧
    (∀ i, (p:S)*G i = J*φ (X i 10) ∧ (q:S)*G i = J*φ (X i 11) ∧
          (r:S)*G i = J*φ (X i 12) ∧
          (s:S)*G i = J*φ (X i 13)) ∧
    (∀ i (H : S), (p:S)*H = J*φ (X i 10) ↔ H = G i) ∧
    (∀ i j, G i * G j = J * (φ (U i) * φ (X j 12) + φ (V i) * φ (X j 13)))

/-- The exact ordered residue ambiguity after arbitrary channel specialization Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.hiddenChannelTorsion : Prop :=
  ∀ (R S I : Type) [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
      (A B : Matrix I I (Polynomial R)) (P : Polynomial R)
      (φ : Polynomial R →+* S) (u : S),
    let t := φ Polynomial.X
    let K := φ.mapMatrix A
    let C := u • φ.mapMatrix B
    let D := φ.mapMatrix (A.map Polynomial.derivative)
    B * A = (Polynomial.X * P) • (1 : Matrix I I (Polynomial R)) →
    A * B = (Polynomial.X * P) • (1 : Matrix I I (Polynomial R)) →
    u * φ P = 1 →
    (∀ F Y : I → S, K.mulVec Y = t • F ↔
      ∃ Z : I → S, t • Z = 0 ∧ Y = C.mulVec (F + Z)) ∧
    (∀ F Y : I → S, K.mulVec Y = t • F →
      let H := Y - C.mulVec F
      t • H = 0 ∧ C.mulVec (D.mulVec H) = H) ∧
    (t = 0 → C * D * C = C ∧ K * C = 0)

/-- Six cleared Parke–Taylor words span the actual polynomial scattering algebra Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointWordSpan : Prop :=
  ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
      (x y z : T) (A B C D E F G P Q S U V W H : R),
    IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
    IsUnit P → IsUnit Q → IsUnit S → IsUnit U →
    IsUnit (D*U - (A+B+C)*(V+W+H)) →
    A • x + B • y + C • z + D • (1 : T) = 0 →
    E • (x*y) + F • (x*z) + G • (y*z) + P • x + Q • y + S • z = 0 →
    U • (x*y*z) + V • (x*y) + W • (x*z) + H • (y*z) = 0 →
    let words : Set T := {x*y*z-x*x*y, x*y*z-x*x*z, x*y*z-x*y*y,
      x*y*z-y*y*z, x*y*z-x*z*z, x*y*z-y*z*z}
    ∀ v : T, v ∈ Algebra.adjoin R ({x,y,z} : Set T) → v ∈ Submodule.span R words

/-- The six-point channel determinants and the two helicity phases Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.cyclotomicSplitPhase : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b c d e f : K),
    let Q := fun t => (t - d) * (t - e) * (t - f)
    let w := fun u v r => u / ((u - v) * (u - r) * Q u)
    let A := w a b c
    let B := w b c a
    let C := w c a b
    let V := (a - b) * (a - c) * (b - c)
    let D := V / (a * b * c)
    let U := (d * e * f / (a * b * c)) ^ 2
    let S := (A + B + C) * (A*a^2 + B*b^2 + C*c^2) - (A*a + B*b + C*c)^2
    V ≠ 0 → Q a * Q b * Q c ≠ 0 →
    (a * b * c) ^ 8 = 1 → (a * b * c * (d * e * f)) ^ 4 = -1 →
    A * B * (a - b)^2 ≠ 0 ∧
    S * (Q a * Q b * Q c) = d * e * f - a * b * c ∧ S ≠ 0 ∧
    D^4 = (a * b * c)^4 * V^4 ∧ D^8 = V^8 ∧
    U = (a * b * c * (d * e * f))^2 * (a * b * c)^4 ∧
    1 + U ≠ 0 ∧ 1 + U^2 = 0 ∧ 1 + U * (-U) = 2

/-- One helicity block separates normalized spinor factorizations and their infinitesimal deformations Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.oneFlagGaugeRecovery : Prop :=
  ∀ (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
      (z y w v : ι → K) (o a b p : ι) (d e : ℕ) (u c ρ : K)
      (A B : ι → Fin 2 → K) (L R M N : Fin 2 → Polynomial K),
    let H := fun (x : ι → K) i => ∏ j ∈ Finset.univ.erase i, (x i - x j)
    let Q := fun (S : Finset ι) (i j : Fin 2) => ∑ l ∈ S, A l i * B l j
    let W := fun (x r : ι → K) (S : Finset ι) =>
      ∏ i ∈ S, ((r i)^4 * ∏ j ∈ S, if i = j then 1 else (x i - x j)^2)
    u^2 = -1 → Function.Injective z → Function.Injective y →
    8 ≤ Fintype.card ι → 0 < d → 2 ≤ e → d + e + 2 = Fintype.card ι →
    a ≠ o → b ≠ o → p ≠ o →
    z a = 0 → y a = 0 → z b = 1 → y b = 1 → z p = ρ → y p = ρ → ρ ≠ 0 → ρ ≠ 1 →
    (∀ i, w i ≠ 0 ∧ v i ≠ 0) →
    (∀ j, (L j).natDegree ≤ d ∧ (M j).natDegree ≤ d ∧
      (R j).natDegree ≤ e ∧ (N j).natDegree ≤ e) →
    (∀ i j, A i j = w i * (L j).eval (z i) ∧ A i j = v i * (M j).eval (y i) ∧
      (R j).eval (z i) = w i * H z i * B i j ∧ (N j).eval (y i) = v i * H y i * B i j) →
    (∀ S : Finset ι, 2 ≤ S.card → S.card + 2 ≤ Fintype.card ι →
      Q S 0 0 * Q S 1 1 ≠ Q S 0 1 * Q S 1 0) →
    (∀ S : Finset ι, o ∉ S → S.card = d+1 → W z w S = c * W y v S) →
    z = y ∧ (∃ r : K, r ≠ 0 ∧ ∀ j, M j = Polynomial.C r * L j ∧ N j = Polynomial.C r⁻¹ * R j) ∧
    ∀ (x t : ι → K) (P T : Fin 2 → Polynomial K) (c : K),
      let E := fun i j => (x i - x j) / (z i - z j)
      x a = 0 → x b = 0 → x p = 0 →
      (∀ j, (P j).natDegree ≤ d ∧ (T j).natDegree ≤ e) →
      (∀ i j, (P j).eval (z i) + x i * (L j).derivative.eval (z i) =
          -(t i) * (L j).eval (z i) ∧
        (T j).eval (z i) + x i * (R j).derivative.eval (z i) =
          (t i + ∑ l, E i l) * (R j).eval (z i)) →
      (∀ S : Finset ι, o ∉ S → S.card = d+1 →
        (∑ i ∈ S, (4*t i + ∑ j ∈ S, 2*E i j)) = c) →
      (∀ i, x i = 0) ∧ ∃ r : K, ∀ j, P j = Polynomial.C (-r) * L j ∧ T j = Polynomial.C r * R j

/-- The integer flag gluing identity with inherited cotangent powers Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.integerFlagDivision : Prop :=
  ∀ (G : Type) [AddCommGroup G] (I J : Type) [Fintype I] [Fintype J]
    [DecidableEq I] (a : ℤ) (t k u : G) (A : I → G) (B w : J → G)
    (Z : I → I → G) (Y : J → J → G),
    let h : ℤ → ℤ := fun z => 2 * z * (z - 1)
    let b : (I → ℤ) → ℤ := fun f => (∑ i, f i) - a
    let P : (I → ℤ) → (J → ℤ) → G := fun f g =>
      (∑ i, (4 * f i) • (A i - a • t - k)) +
      (∑ i, ∑ l, (2 * f i * f l) • (Z i l + if i = l then 0 else t)) +
      (∑ j, (4 * g j) • (B j - a • w j)) +
      (∑ j, ∑ l, (2 * g j * g l) • Y j l) +
      (∑ j, ∑ i, (4 * f i * g j) • w j)
    let Q : (I → ℤ) → (J → ℤ) → G := fun f g =>
      (∑ i, (4 * f i) • A i) + (4 * (1 - b f)) • (u + k) +
      (∑ i, ∑ l, (2 * f i * f l) • Z i l) +
      (∑ j, (4 * g j) • B j) + (4 * b f) • u +
      (∑ j, ∑ l, (2 * g j * g l) • Y j l) +
      (∑ j, (4 * b f * g j) • w j)
    ∀ (f e : I → ℤ) (g r : J → ℤ),
      P f g - P e r + (∑ i, (h (f i) - h (e i))) • t =
      Q f g - Q e r + (h (b f) - h (b e)) • t

/-- Simultaneous marked faces, residual channels and their square-zero intersection kernel Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.compatibleChannelResidual : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (t u : ι → R),
    let f := fun (S : Finset ι) (i : ι) => if i ∈ S then t i else t i * u i
    let J := fun S : Finset ι => Ideal.span (Set.range (f S))
    let O := fun (S : Finset ι) (i : ι) => Ideal.span (f S '' {j : ι | j ≠ i})
    let K := J ∅
    let T := J Finset.univ
    let U := ∏ i : ι, u i
    (∀ (S : Finset ι) (i : ι) (x : R), i ∉ S →
      t i * u i * x ∈ O S i → x ∈ O S i) →
    (∀ (S : Finset ι) (x : R), (∏ i ∈ S, u i) * x ∈ K ↔ x ∈ J S) ∧
    (∀ x : R, (∀ i : ι, t i * x ∈ K) ↔ ∃ y : R, x - U * y ∈ K) ∧
    (∀ x : R, x ∈ T ∧ (∃ y : R, x - U * y ∈ K) ↔
      ∃ y : R, U * y ∈ T ∧ x - U * y ∈ K) ∧
    (∀ x : R, x ∈ T → (∃ y : R, x - U * y ∈ K) → x ^ 2 ∈ K)

/-- Six cyclic gluon measurements reconstruct the actual polynomial quotient and its product residue Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointResidueProduct : Prop :=
  ∀ (K : Type) [Field K] (p q r s d t a b c e k u : K),
    u * (1 - t * (p*t + q)) = 1 →
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    ∃ top : T →ₗ[K] K,
      (∀ v w : Polynomial K, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
        top (Ideal.Quotient.mk I (Polynomial.C v + Polynomial.C w * Polynomial.X)) = w.coeff 2) ∧
      (∀ h : T, (∀ j : T, top (h*j) = 0) → h = 0) ∧
      ∀ (z : T) (A B C D E F G P Q S U V W H : K),
        IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
        IsUnit P → IsUnit Q → IsUnit S → IsUnit U →
        IsUnit (D*U - (A+B+C)*(V+W+H)) →
        A • x + B • y + C • z + D • (1 : T) = 0 →
        E • (x*y) + F • (x*z) + G • (y*z) + P • x + Q • y + S • z = 0 →
        U • (x*y*z) + V • (x*y) + W • (x*z) + H • (y*z) = 0 →
        let v := x*y*z*(x-y)*(x-z)*(y-z)
        let l := (x-1)*(y-1)*(z-1)
        IsUnit (v*l) →
        let word : Fin 6 → T := ![x*y*z-y*z*z, -(x*y*z-y*y*z), -(x*y*z-x*z*z), x*y*z-x*x*z, x*y*z-x*y*y, -(x*y*z-x*x*y)]
        let path : Fin 6 → T := ![x*(x-y)*(y-z), x*(x-z)*(z-y), y*(y-x)*(x-z), y*(y-z)*(z-x), z*(z-x)*(x-y), z*(z-y)*(y-x)]
        let ρ := fun h : T => top (v*l*h) / (A*E*U)
        ∃ recov : (Fin 6 → K) ≃ₗ[K] T,
          (∀ h : T, ∀ i : Fin 6,
            recov.symm h i = top (word i*l*h) / (A*E*U)) ∧
          (∀ h : T, ∀ i : Fin 6, recov.symm (path i * h) i = ρ h) ∧
          (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
          (∀ u v : Fin 6 → K, ρ (recov u * recov v) =
            ∑ i : Fin 6, ∑ j : Fin 6, u i * v j *
              ρ (recov (Pi.single i 1) * recov (Pi.single j 1)))

/-- An explicit six-point scattering algebra, ordered inverse and signed transverse gravity product Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointOrderedProduct : Prop :=
  (∀ (R : Type) [CommRing R] [Algebra ℚ R] (x u v : R),
    let W := 102*u - 17*v + 18*x - 153
    let F := 102*u^2 - 17*u*v + 72*u*x - 153*u - 17*v^2 - 27*v*x +
        102*v + 18*x^2 - 27*x - 153
    let G := 102*u^3 - 17*u^2*v + 72*u^2*x - 153*u^2 - 17*u*v^2 +
        72*u*x^2 - 153*u - 17*v^3 - 27*v^2*x + 102*v^2 - 27*v*x^2 +
        102*v + 18*x^3 - 27*x^2 - 27*x - 153
    let y := 102*u + 27*x - 204
    let split := fun (a : R × R) =>
      let e := a.1
      let f := a.2
      e^2 = e ∧ f^2 = f ∧ e*f = 0 ∧ (14*x-17)*e = 0 ∧ (x+17)*f = 0 ∧
      (y+15*x)*e = 0 ∧ (y-15*x)*f = 0 ∧
      (1-e-f)*x^2 = 0 ∧ (1-e-f)*y^2 = 0
    let sum := fun q : R → R → R =>
      -75*q 0 1 +200*q 0 u -75*q 0 v -27*q x 1+72*q x u-27*q x v
        -153*q 1 u+102*q 1 v-17*q u v
    W=sum (fun a b => a+b) ∧ F=sum (fun a b => a^2+a*b+b^2) ∧
    G=sum (fun a b => a^3+a^2*b+a*b^2+b^3) ∧
    (x-1)*((u^3-u)*(v^4-v)-(v^3-v)*(u^4-u))
      -(x^2-1)*((u^2-u)*(v^4-v)-(v^2-v)*(u^4-u))
      +(x^3-1)*((u^2-u)*(v^3-v)-(v^2-v)*(u^3-u))
        =(x-1)*u*(u-1)*v*(v-1)*(u-x)*(v-x)*(v-u) ∧
    (∀ b c d e f g h i j : R,
      (-1)*b= -75 → (-u)*c=200 → (-v)*d= -75 →
      (x-1)*e= -27 → (x-u)*f=72 → (x-v)*g= -27 →
      (1-u)*h= -153 → (1-v)*i=102 → (u-v)*j= -17 →
      let r := x*(e+f+g)
      let s := j-c-f-h
      let t := -(d+g+i+j)
      W=(x-1)*r+(u^2-u)*s+(v^2-v)*t ∧
      F=(x^2-1)*r+(u^3-u)*s+(v^3-v)*t ∧
      G=(x^3-1)*r+(u^4-u)*s+(v^4-v)*t ∧
      ((W=0 ∧ F=0 ∧ G=0) ↔ (r=0 ∧ s=0 ∧ t=0))) ∧
    17*F+(y^2-225*x^2)=(119*u+17*v+45*x-255)*W ∧
    578*G-17*(238*u+45*x-272)*F+900*x^2*(y+34-13*x)=
      (-3468*u^2-2601*u*x+4624*u+578*v^2+765*v*x-4046*v+513*x^2+765*x+5202)*W ∧
    ((W = 0 ∧ F = 0 ∧ G = 0) ↔
      W = 0 ∧ y^2 = 225*x^2 ∧ x^2*(y+34-13*x) = 0) ∧
    ((W = 0 ∧ F = 0 ∧ G = 0) ↔ W = 0 ∧ ∃! a : R × R, split a) ∧
    (∀ a : R × R, split a →
        73695*a.1 = 2744*x^2*(x+17) ∧ 73695*a.2 = x^2*(17-14*x))) ∧
  (let V := Fin 6 → ℚ
  let M := Fin 6 → V
  let mul := fun (a b : V) => ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 2*b 0,
      a 0*b 3+a 3*b 0+a 1*b 2+a 2*b 1,a 4*b 4,a 5*b 5]
  let dot := fun (a b : V) => a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3+a 4*b 4+a 5*b 5
  let transpose := fun (p : M) (i j : Fin 6) => p j i
  let mat := fun (k : M) (v : V) (i : Fin 6) => dot (k i) v
  let one : V := ![1,0,0,0,1,1]
  let X : V := ![0, 1, 0, 0, 17/14, -17]
  let Y : V := ![0, 0, 1, 0, -255/14, -255]
  let U : V := ![2, -9/34, 1/102, 0, 3/2, 4]
  let W : V := ![3, -9/17, 1/17, 0, 9/7, -3]
  let Z : Fin 3 → V := ![one,U,W]
  let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
  let den := fun (i : Fin 6) =>
      mul (mul (-(Z (p i 0))) (Z (p i 0)-Z (p i 1))) (Z (p i 1)-Z (p i 2))
  let l : Fin 3 → ℚ := ![1,2,3]
  let w : Fin 3 → ℚ := ![-3/2,1,-1/6]
  let a := fun i => 25/51 * w i * (l i)^2
  let s := fun j u v => if pos j u < pos j v then w u * w v * (l u-l v)^2 else 0
  let ker := fun (i j : Fin 6) =>
      -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
      (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))
  let unitInv := fun (d : V) =>
      ![1/d 0,-d 1/(d 0)^2,-d 2/(d 0)^2,
        2*d 1*d 2/(d 0)^3-d 3/(d 0)^2,1/d 4,1/d 5]
  let C : M := fun i => unitInv (den i)
  let B : M := fun i => unitInv (mul (den i) (Z (p i 2)-X))
  let K : M := ker
  let recov := fun (P H : M) (v : V) => mat (transpose P) (mat H v)
  let delta : V := ![-72, 3972/17, -168/17, 8424/289, -243/941192, 5334336]
  let basis : M := fun i j => if i=j then 1 else 0
  let top := fun (z : V) =>
      let excess := fun (i : Fin 6) => z i - z 0 - X i*z 1 - Y i*z 2 - X i*Y i*z 3
      (2744*excess 4 - 14*excess 5)/73695
  let X2 := mul X X
  let Y2 := mul Y Y
  let XY := mul X Y
  let X2Y := mul X2 Y
  let XY2 := mul X Y2
  let X3 := mul X X2
  let dd : M := fun i j =>
      -225*(X i*X2 j+one i*X3 j)
      - XY2 i*one j - XY i*Y j - Y2 i*X j - Y i*XY j
      - 34*(XY i*one j+X i*Y j+Y i*X j+one i*XY j)
      + 13*(X2Y i*one j+X2 i*Y j+XY i*X j+X i*XY j+Y i*X2 j+one i*X2Y j)
  let raw := fun (z : V) => -top z/56
  let t : V := fun i => (102:ℚ)^3*17*(578/900)/(17*102)*raw (mul delta (basis i))
  let obs := fun (P : M) (v : V) (i : Fin 6) => dot t (mul (P i) v)
  let right := fun (P Q H : M) =>
      ∀ i j : Fin 6, dot (fun k => dot t (mul (P i) (Q k))) (transpose H j) = if i=j then 1 else 0
  let gauge : V := ![0,0,0,25/353736,0,0]
  let face := fun (z : V) => (z 0,z 2)
  let js := fun (a : ℚ) (x : V) (i : Fin 6) => a*x i
  let jm := fun (x y : V) =>
      ![x 0*y 0,x 0*y 1+x 1*y 0,x 0*y 2+x 2*y 0,
        x 0*y 3+x 1*y 1+x 3*y 0,x 0*y 4+x 1*y 2+x 2*y 1+x 4*y 0,x 0*y 5+x 2*y 2+x 5*y 0]
  let jone : V := ![1,0,0,0,0,0]
  let ja : V := ![0,1,0,0,0,0]
  let jb : V := ![0,0,1,0,0,0]
  let jx := js (17/3) ja
  let inv := fun (x : V) =>
      let d := x-js (x 0) jone
      js (1/x 0) jone - js (1/(x 0)^2) d + js (1/(x 0)^3) (jm d d)
  let col : Fin 3 → V := ![0,jb,js 6 (ja+jb)]
  let za := fun i => js (l i) jone + col i
  let zz := fun i => js (l i) jone - col i
  let A := fun i => js (25/51*w i) (jm (za i) (zz i))
  let S := fun j u v => if pos j u < pos j v then
      js (w u*w v) (jm (za u-za v) (zz u-zz v)) else 0
  let JK := fun i j => jm (jm (-(A (p i 0))) (A (p i 1)+S j (p i 0) (p i 1)))
      (A (p i 2)+S j (p i 0) (p i 2)+S j (p i 1) (p i 2))
  let jc := fun i => jm (jm (-(za (p i 0))) (za (p i 0)-za (p i 1))) (za (p i 1)-za (p i 2))
  let jd := fun i => jm (jc i) (za (p i 2)-jx)
  let tot := fun f : Fin 6 → V => f 0+f 1+f 2+f 3+f 4+f 5
  let jklt := tot (fun i => jm (inv (jd i)) (tot (fun j => jm (JK i j) (inv (jc j)))))
  let R := fun (r : ℚ) (f g : V) => js r (jm g (inv f))
  let r1 := fun i => R (25/51*w i) (za i) (zz i)
  let r2 := fun i => R (3/17*w i) (za i-jx) (zz i+jx)
  let rij := fun i j => if i=j then (0:V) else R (w i*w j) (za i-za j) (zz i-zz j)
  let H := fun i j => if i=j then
      -(r1 i+r2 i+rij i 0+rij i 1+rij i 2) else rij i j
  let h := -(jm (r2 0) (za 0)+jm (r2 1) (za 1)+jm (r2 2) (za 2))
  let jac := jm h (jm (H 1 1) (H 2 2)-jm (H 1 2) (H 2 1))
      -jm (jm jx (r2 1)) (jm (r2 1) (H 2 2)-jm (H 1 2) (r2 2))
      +jm (jm jx (r2 2)) (jm (r2 1) (H 2 1)-jm (H 1 1) (r2 2))
  let root : V := ![0,-75/578,0,0,0,0]
  let other : V := ![0,0,1/204,0,0,0]
  let thin := mul root other
  let tail := js (25/34) ja
  let core := -js (3/4) ja - js (1/2) jb
  let pred := js (4*dot t thin*(1/9)^2) (jm tail core)
  (∀ i : Fin 6, 102*U i = Y i - 27*X i + 204*one i ∧
      17*W i = 102*U i + 18*X i -153*one i ∧
      Y2 i=225*X2 i ∧ X2Y i+34*X2 i-13*X3 i=0) ∧
  (∀ i : Fin 6, delta i = mul (mul (mul (X-one) U) (mul (U-one) W))
        (mul (mul (W-one) (U-X)) (mul (W-X) (W-U))) i ∧
      mul delta (unitInv delta) i=one i) ∧
  (∀ i j : Fin 6, dot (dd i) (fun k => raw (mul (basis k) (basis j))) =
      if i=j then 1 else 0) ∧
  (∀ i j : Fin 6, mul (den i) (C i) j=one j ∧
      mul (mul (den i) (Z (p i 2)-X)) (B i) j=one j) ∧
  (right B C K) ∧
  (right C B (transpose K)) ∧
  (∀ i : Fin 6, obs B gauge i=B i 0 ∧ obs C gauge i=C i 0 ∧
      mul gauge gauge i=0 ∧ gauge i=(-1/9)*thin i) ∧
  (dot t gauge=1 ∧ dot t thin= -9 ∧ face gauge=(0,0)) ∧
  (∀ i : Fin 6, (∀ k : Fin 6, jm (jc i) (inv (jc i)) k = jone k ∧ jm (jd i) (inv (jd i)) k=jone k) ∧
      inv (jd i) 0 = B i 0 ∧ inv (jc i) 0=C i 0 ∧ jklt i= -jac i ∧ -jac i=pred i ∧
      pred i=(![0,0,0,25/102,25/153,0] : V) i) ∧
  ∀ b c : V,
      let g := recov C K b
      let h := recov B (transpose K) c
      (∀ z : V, (obs B z=b ↔ z=g) ∧ (obs C z=c ↔ z=h)) ∧
      dot t (mul g h)=dot (mat K b) c ∧
      face (mul g h)=(g 0*h 0,g 0*h 2+g 2*h 0))

/-- The divided-difference determinant gives perfect duality on the six-point polynomial scattering quotient Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointResidueDuality : Prop :=
  ∀ (R : Type) [CommRing R] (p q r s d t a b c e k u : R),
    u * (1 - t * (p*t + q)) = 1 →
    let A : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let B : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
    let G : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let L : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let F : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C A + Polynomial.C B * Polynomial.X)
    let J : Polynomial (Polynomial R) := Polynomial.C G + Polynomial.C L * Polynomial.X
    let I := Ideal.span ({F,J} : Set (Polynomial (Polynomial R)))
    ∀ (Q : Type) [CommRing Q] [Algebra R Q] (j : ((Polynomial (Polynomial R)) ⧸ I) ≃ₐ[R] Q),
    let x : Q := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : Q := j (Ideal.Quotient.mk I Polynomial.X)
    let i := algebraMap R (TensorProduct R Q Q)
    let l := (Algebra.TensorProduct.includeLeft : Q →ₐ[R] TensorProduct R Q Q)
    let h := (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R Q Q)
    let D := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
      (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
      (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
    let read := fun w : Q →ₗ[R] R =>
      (TensorProduct.lid R Q) (TensorProduct.map w (LinearMap.id : Q →ₗ[R] Q) D)
    ∃ tr : Q →ₗ[R] R,
      tr 1 = 0 ∧ tr x = 0 ∧ tr (x^2) = 0 ∧ tr y = 0 ∧ tr (x*y) = 0 ∧ tr (x^2*y) = u ∧
      (∀ z : Q, l z * D = h z * D) ∧
      (∀ z : Q, read (tr.comp (LinearMap.mul R Q z)) = z) ∧
      (∀ w : Q →ₗ[R] R, ∀ z : Q, tr (read w * z) = w z) ∧
      (∀ w v : Q →ₗ[R] R, tr (read w * read v) = w (read v) ∧ w (read v) = v (read w))

/-- The pivot cover, smoothing coordinates, logarithmic equations and physical channel divisibility of the interval scheme Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.intervalPivotAtlas : Prop :=
  ∀ (R ι κ : Type) [CommRing R] [Nontrivial R] [Fintype ι] [DecidableEq ι] [Fintype κ]
      (S : κ → Finset ι),
    let N := fun C : κ → ι → R =>
      (∀ a : κ, (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b : κ, S b ⊆ S a → ∃ z : R, ∀ i ∈ S b, C a i = z * C b i)
    let H := fun (T : ι → κ) (p : κ → ι) =>
      (∀ i : ι, p (T i) = i) ∧
      (∀ a : κ, p a ∈ S a ∧ S a ⊆ S (T (p a))) ∧
      (∀ i j : ι, j ∈ S (T i) → S (T j) ⊆ S (T i)) ∧
      (∀ i j : ι, j ∈ S (T i) → i ∈ S (T j) → i = j) ∧
      (∀ i j k : ι, k ∈ S (T i) → k ∈ S (T j) → j ∈ S (T i) ∨ i ∈ S (T j))
    let U := fun (T : ι → κ) (C : κ → ι → R) => ∀ i : ι, IsUnit (C (T i) i)
    (∀ i : ι, ∃ a : κ, S a = {i}) →
    (∀ a b : κ, (S a ∩ S b).Nonempty → ∃ c : κ, S c = S a ∪ S b) →
    let B := fun a b c : κ => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    ((Function.Injective S →
      (∀ a b : κ, S b ⊂ S a → ∃ x y : κ, B x y a ∧ S b ⊆ S x ∧ S x ⊂ S a) →
      ∀ C : κ → ι → R, N C ↔
       ((∀ a : κ, (∀ i : ι, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
        (∀ a b c : κ, B a b c →
         C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b))) ∧
     (IsLocalRing R → ∀ C : κ → ι → R, N C →
        ∃ (T : ι → κ) (p : κ → ι), H T p ∧ U T C) ∧
     ∀ (T : ι → κ) (p : κ → ι), H T p →
      let A := fun i : ι => Finset.univ.filter fun j : ι => i ∈ S (T j)
      let W := fun (t : ι → R) (a : κ) (i : ι) => ∏ j ∈ A i \ A (p a), t j
      let D := fun (t : ι → R) (a : κ) => ∑ i ∈ S a, W t a i
      let V := fun t : ι → R => (∀ i : ι, A i = {i} → t i = 1) ∧ (∀ a : κ, IsUnit (D t a))
      let F := fun (t : ι → R) (C : κ → ι → R) =>
        ∀ (a : κ) (i : ι), D t a * C a i = if i ∈ S a then W t a i else 0
      (∀ C : κ → ι → R, N C → U T C → ∃! t : ι → R, V t ∧ F t C) ∧
      (∀ t : ι → R, V t → ∃! C : κ → ι → R, N C ∧ U T C ∧ F t C) ∧
      (∀ (t : ι → R) (C : κ → ι → R), V t → F t C →
        ((∀ a : κ,
          (∀ b : κ, ¬ S b ⊆ S a → ∀ i ∈ S a, C b i = 0) ↔
            (S a = S (T (p a)) ∧ (A (p a) = {p a} ∨ t (p a) = 0))) ∧
         (∀ s : κ → R,
            (∀ i : ι, ∑ a : κ, s a * C a i = 0) ↔
            (∀ u : ι, ∑ a : κ, s a *
              ((if p a ∈ S (T u) then 1 else 0) +
               C a (p a) * ∑ i ∈ S a, if u ∈ A i \ A (p a) then W t a i else 0) = 0)) ∧
         (∀ s : κ → R, (∀ i : ι, ∑ a : κ, s a * C a i = 0) →
            let M := fun u : ι => ∑ a : κ, if S a ⊆ S (T u) then s a else 0
            (∀ u : ι, t u ∣ M u) ∧
            ((∀ u : ι, A u ≠ {u} → IsUnit (M u)) →
              (∀ i : ι, IsUnit (t i)) ∧
              (∀ a : κ, ∀ i ∈ S a, IsUnit (C a i)) ∧
              (∀ f : κ, S f = Finset.univ → ∀ a : κ, IsUnit (∑ i ∈ S a, C f i) ∧
                ∀ j ∈ S a, C f j = (∑ i ∈ S a, C f i) * C a j))))))

/-- Ordered reconstruction, the localized scattering face and the pure graviton residue at the brief's six-point input Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointOrderedReadout : Prop :=
  let a : ℚ := -165/17
  let b : ℚ := -22
  let c : ℚ := -70/9
  let d : ℚ := 646/9
  let e : ℚ := 539/17
  let f : ℚ := -64
  let l : ℚ := -78
  let m : ℚ := -70
  let n : ℚ := -165/17
  let o : ℚ := -728/153
  let h : ℚ := 403/17
  let k : ℚ := 3416/51
  let x := -a/e
  let y := -c/f
  let H := -n-o/y-x*h-x*k/y
  let Jx := -a/x^2-b/(x-1)^2
  let Jy := -c/y^2-d/(y-1)^2
  let J := Jx*Jy
  let p := 1/((1-x)*(1-y))
  let q := -p/y
  let r := 1/(x*(1-y))
  let s := -r/y
  let F := fun (B : Fin 6 → ℚ) =>
    l*((m*B 5+(m+d)*B 3+(m+d+o)*B 2)/f) +
    (l+n)*((m*B 4+(m+o)*B 1+(m+o+d)*B 0)/f)
  let D := fun (B : Fin 6 → ℚ) =>
    m*((l*B 3+(l+d)*B 5+(l+d+n)*B 4)/c) +
    (m+o)*((l*B 2+(l+n)*B 0+(l+n+d)*B 1)/c)
  let U := fun B => -e*f*F B
  let V := fun B => -e*c*D B
  let G := fun B => r*U B+s*V B
  let A := fun (B : Fin 6 → ℚ) =>
    -212219/2312*B 0-2304757/83232*B 1-5551/68*B 2-
    455/6*B 3-14105/544*B 4-245/16*B 5
  let B₀ : Fin 6 → ℚ := ![-943566700262/104550895833615,
    -7712440736330029913/55507346118995373603,437733463649/3548748269430,
    -42666439472338837/300087121910578002,163735883649467/989890376017725,
    42664484580374/7725607522461675]
  let k1 : (ℚ × ℚ) × ℚ × ℚ := ((1,2),1,5)
  let k2 : (ℚ × ℚ) × ℚ × ℚ := ((3,-1),13/17,-12/17)
  let k3 : (ℚ × ℚ) × ℚ × ℚ := ((2,5),23/17,-50/17)
  let k4 : (ℚ × ℚ) × ℚ × ℚ := ((1,-4),-2,3)
  let k5 : (ℚ × ℚ) × ℚ × ℚ := ((4,3),-22/9,16/9)
  let k6 : (ℚ × ℚ) × ℚ × ℚ := ((2,-3),26/9,-32/9)
  let P : (ℚ × ℚ) × ℚ × ℚ := ((3,4),2,-1)
  let P' : (ℚ × ℚ) × ℚ × ℚ := ((3,4),-2,1)
  let br := fun (u v : ℚ × ℚ) => u.1*v.2-u.2*v.1
  let dot := fun (u v : (ℚ × ℚ) × ℚ × ℚ) => br u.1 v.1*br u.2 v.2/2
  let neg := fun (u : (ℚ × ℚ) × ℚ × ℚ) => (u.1, (0:ℚ),-1/u.2.1)
  let pos := fun (u : (ℚ × ℚ) × ℚ × ℚ) => (((0:ℚ),-1/u.1.1),u.2)
  let elem := fun (u : (ℚ × ℚ) × ℚ × ℚ) (i j : Bool) =>
    (if i then u.1.1 else u.1.2)*(if j then u.2.1 else u.2.2)
  let cut := fun (z : ℚ) (p0 p1 p2 p3 e0 e1 e2 e3 : (ℚ × ℚ) × ℚ × ℚ) =>
    let t := 2*z/(1+z)
    let A := dot p1 p2/(1-t)
    let B0 := dot p1 e0
    let B1 := dot e1 p0+dot e1 p2/(1-t)-dot e1 p3
    let B2 := dot p1 e2/(1-t)
    let B3 := -dot p1 e3
    let D0 := dot p2 e0/t
    let D1 := dot p2 e1/(t-1)
    let D2 := dot e2 p0/t+dot e2 p1/(t-1)+dot e2 p3/(t-2)
    let D3 := dot p2 e3/(t-2)
    let v01 := -dot e0 e1
    let v02 := -dot e0 e2/t
    let v03 := -dot e0 e3/2
    let v12 := dot e1 e2/(1-t)
    let v13 := -dot e1 e3
    let v23 := dot e2 e3/(t-2)
    (-8)*(2/(1+z)^2)*(A*(v01*v23-v02*v13+v03*v12)
      -B0*(D1*v23-D2*v13+D3*v12)+B1*(D0*v23-D2*v03+D3*v02)
      -B2*(D0*v13-D1*v03+D3*v01)+B3*(D0*v12-D1*v02+D2*v01))
  let left := fun u => cut x k1 k2 k3 P' (neg k1) (neg k2) (pos k3) u
  let right := fun u => cut y P k4 k5 k6 u (neg k4) (pos k5) (pos k6)
  let lm := left (neg P)
  let lp := left (pos P)
  let rm := right (neg P)
  let rp := right (pos P)
  let pt := fun (i j v w : (ℚ × ℚ) × ℚ × ℚ) =>
    (br i.1 j.1)^4 / (br i.1 j.1 * br j.1 v.1 * br v.1 w.1 * br w.1 i.1)
  let L := pt k1 k2 k3 P'
  let R := pt P k4 k5 k6
  (e+a+b=0 ∧ d+c+f=0 ∧ m+o+k=c ∧ H=32344/245 ∧ H ≠ 0 ∧ J ≠ 0) ∧
  (∀ (T : Type) [CommRing T] (φ : ℚ →+* T) (w u v : T),
    let W := φ n*(w-v)*(w*u-1)*(w*u-v)+φ o*(w-1)*(w*u-1)*(w*u-v)+
      u*φ h*(w-1)*(w-v)*(w*u-v)+u*φ k*(w-1)*(w-v)*(w*u-1)
    let X := (φ a*(u-1)+φ b*u)*(w*u-1)*(w*u-v)+
      w*u*(u-1)*(φ h*(w*u-v)+φ k*(w*u-1))
    let Y := φ m*(v-w)*(v-w*u)*(v-1)+φ o*v*(v-w*u)*(v-1)+
      φ k*v*(v-w)*(v-1)+φ d*v*(v-w)*(v-w*u)
    (IsUnit v ∧ IsUnit W ∧ w*W=0 ∧ X=0 ∧ Y=0) ↔ (w=0 ∧ u=φ x ∧ v=φ y)) ∧
  (∀ (B : Fin 6 → ℚ) (dc dd df P Q M N : ℚ), dc+dd+df=1 →
    (((d+c)*P+c*Q=0 ∧ f*P+(d+f)*Q=0 ∧ a*M=b*P ∧ a*N=b*Q ∧
      ∃ u v : ℚ, (d+c)*u+c*v+(dd+dc)*P+dc*Q=F B ∧
        f*u+(d+f)*v+df*P+(dd+df)*Q=D B) ↔
      (P=A B ∧ Q=f/c*A B ∧ M=b/a*A B ∧ N=b/a*(f/c*A B)))) ∧
  (∀ (B : Fin 6 → ℚ) (Z : ℚ),
     (p*Z=J*A B ↔ Z=G B) ∧
     q*G B=J*(f/c*A B) ∧ r*G B=J*(b/a*A B) ∧
     s*G B=J*(b/a*(f/c*A B))) ∧
  (∀ B C, G B*G C/J = U B*(b/a*A C)+V B*(b/a*(f/c*A C)) ∧
     G B*G C/J = A B*A C/(75/3183488)) ∧
  (∀ i j : Bool, elem k1 i j+elem k2 i j+elem k3 i j=elem P i j ∧
    elem k4 i j+elem k5 i j+elem k6 i j=elem P' i j ∧ elem P i j+elem P' i j=0) ∧
  (2*dot k1 k3=a ∧ 2*dot k2 k3=b ∧ 2*dot k4 k6=c ∧
    2*dot k4 k5=d ∧ 2*dot k1 k2=e ∧ 2*dot k5 k6=f ∧
    2*dot k1 k4=l ∧ 2*dot k1 k5=m ∧ 2*dot k2 k4=n ∧
    2*dot k2 k5=o ∧ 2*dot k3 k4=h ∧ 2*dot k3 k5=k) ∧
  (e ≠ 0 ∧
    a ≠ 0 ∧
    l ≠ 0 ∧
    m ≠ 0 ∧
    2*dot k1 k6 ≠ 0 ∧
    b ≠ 0 ∧
    n ≠ 0 ∧
    o ≠ 0 ∧
    2*dot k2 k6 ≠ 0 ∧
    h ≠ 0 ∧
    k ≠ 0 ∧
    2*dot k3 k6 ≠ 0 ∧
    d ≠ 0 ∧
    c ≠ 0 ∧
    f ≠ 0 ∧
    2*dot k1 k2+2*dot k1 k4+2*dot k2 k4 ≠ 0 ∧
    2*dot k1 k2+2*dot k1 k5+2*dot k2 k5 ≠ 0 ∧
    2*dot k1 k2+2*dot k1 k6+2*dot k2 k6 ≠ 0 ∧
    2*dot k1 k3+2*dot k1 k4+2*dot k3 k4 ≠ 0 ∧
    2*dot k1 k3+2*dot k1 k5+2*dot k3 k5 ≠ 0 ∧
    2*dot k1 k3+2*dot k1 k6+2*dot k3 k6 ≠ 0 ∧
    2*dot k1 k4+2*dot k1 k5+2*dot k4 k5 ≠ 0 ∧
    2*dot k1 k4+2*dot k1 k6+2*dot k4 k6 ≠ 0 ∧
    2*dot k1 k5+2*dot k1 k6+2*dot k5 k6 ≠ 0) ∧
  (2*dot (neg P) (pos P) = -1 ∧ dot (neg P) (neg P)=0 ∧
    dot (pos P) (pos P)=0 ∧ dot P (neg P)=0 ∧ dot P (pos P)=0) ∧
  (lm=0 ∧ rp=0 ∧ lp=1294139/8670 ∧ rm= -4194304/11305 ∧
    -(lm*rp+lp*rm)=G B₀ ∧
    lm^2*rp^2+lp^2*rm^2=G B₀^2 ∧
    -lp^2/Jx= -1294139/8670 ∧ -rm^2/Jy= -268435456/915705) ∧
  (A B₀=50176/49419 ∧ A B₀=L*R ∧ G B₀=387715170304/7001025 ∧
     G B₀^2/J = (-Jx*(1-x)^2*L^2)*(-Jy*(1-y)^2*R^2) ∧
     G B₀^2/J = 24813770899456/567083025)

/-- Fourth-powered gauge minors recover the unsquared smoothing ideal after arbitrary base change Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.poweredMinorEdge : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (x y : Fin 4 → R) (t u : R),
  let p := fun i j => x i * y j - x j * y i
  IsUnit (2:R) → ¬ IsUnit t → IsUnit u → IsUnit (p 0 1) →
  IsUnit (p 0 2 * p 1 3) → p 2 3 = t * u →
  IsUnit (p 0 3 * p 1 2) ∧
  ∀ (S : Type) [CommRing S] (φ : R →+* S) (a : Fin 4 → Sˣ),
    let F := fun i j => (a i : S) * (a j : S) * (φ (p i j)) ^ 4
    IsUnit (F 0 3 * F 1 2) ∧
    ∀ I : Ideal S,
      (F 2 3 ∈ I ↔ (φ t)^4 ∈ I) ∧
      (F 0 2 * F 1 3 - F 0 3 * F 1 2 ∈ I ↔ φ t ∈ I)

/-- Six cyclic measurements and their product from channel-free scattering equations Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointChannelReconstruction : Prop :=
  ∀ (K : Type) [Field K] (A B C D E F G P Q S U V W H : K),
    E+F+G+P+Q+S=2*(A+B+C+D) → U=E+F+G-(A+B+C) → V=E+P+Q-(A+B+D) →
    W=F+P+S-(A+C+D) → H=G+Q+S-(B+C+D) → A ≠ 0 →
    B ≠ 0 → C ≠ 0 → D ≠ 0 →
    E ≠ 0 → F ≠ 0 → G ≠ 0 →
    P ≠ 0 → Q ≠ 0 → S ≠ 0 →
    U ≠ 0 → V ≠ 0 → W ≠ 0 →
    H ≠ 0 → A+B+C+D ≠ 0 → E-A-B ≠ 0 →
    F-A-C ≠ 0 → G-B-C ≠ 0 → P-A-D ≠ 0 →
    Q-B-D ≠ 0 → S-C-D ≠ 0 → U-A-B-C ≠ 0 →
    V-A-B-D ≠ 0 → W-A-C-D ≠ 0 → H-B-C-D ≠ 0 →
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) ∧
          H • ((x-y)*(x-z)*(x-1)) + (E-A-B) • (x*(x-z)*(x-1)) +
            (F-A-C) • (x*(x-y)*(x-1)) + (P-A-D) • (x*(x-y)*(x-z))=0 ∧
          W • ((y-x)*(y-z)*(y-1)) + (E-A-B) • (y*(y-z)*(y-1)) +
            (G-B-C) • (y*(y-x)*(y-1)) + (Q-B-D) • (y*(y-x)*(y-z))=0 ∧
          V • ((z-x)*(z-y)*(z-1)) + (F-A-C) • (z*(z-y)*(z-1)) +
            (G-B-C) • (z*(z-x)*(z-1)) + (S-C-D) • (z*(z-x)*(z-y))=0)) ∧
    ∃ p q r s d t a b c e k : K,
      (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
        y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
        x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y)) ∧
      let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
      let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
      let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
      let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
      let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
      let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
      let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
      let T := Polynomial (Polynomial K) ⧸ I
      let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
      let y : T := Ideal.Quotient.mk I Polynomial.X
      let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
      let v := x*y*z*(x-y)*(x-z)*(y-z)
      let l := (x-1)*(y-1)*(z-1)
      IsUnit (v*l) ∧
      ∃ top : T →ₗ[K] K,
        (∀ v w : Polynomial K, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
          top (Ideal.Quotient.mk I (Polynomial.C v + Polynomial.C w * Polynomial.X)) = w.coeff 2) ∧
        (∀ h : T, (∀ j : T, top (h*j) = 0) → h = 0) ∧
        let word : Fin 6 → T := ![x*y*z-y*z*z, -(x*y*z-y*y*z), -(x*y*z-x*z*z), x*y*z-x*x*z, x*y*z-x*y*y, -(x*y*z-x*x*y)]
        let path : Fin 6 → T := ![x*(x-y)*(y-z), x*(x-z)*(z-y), y*(y-x)*(x-z), y*(y-z)*(z-x), z*(z-x)*(x-y), z*(z-y)*(y-x)]
        let ρ := fun h : T => top (v*l*h) / (A*E*U)
        ∃ recov : (Fin 6 → K) ≃ₗ[K] T,
          (∀ h : T, ∀ i : Fin 6,
            recov.symm h i = top (word i*l*h) / (A*E*U)) ∧
          (∀ h : T, ∀ i : Fin 6, recov.symm (path i * h) i = ρ h) ∧
          (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
          (∀ u v : Fin 6 → K, ρ (recov u * recov v) =
            ∑ i : Fin 6, ∑ j : Fin 6, u i * v j *
              ρ (recov (Pi.single i 1) * recov (Pi.single j 1)))

/-- Mixed helicity products span the divisor algebra in the nine-label rank alternatives Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.mixedHelicitySpan : Prop :=
  ∀ (K A I : Type) [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
      [Fintype I] [Nontrivial I] (w v : I → A),
    (∀ i : I, w i * v i = 1) →
    Submodule.span K (Set.range (fun p : I × I => w p.1 * w p.2)) = ⊤ →
    ((∃ i : I, ∀ j : I, j ≠ i → w j ∈ Submodule.span K (w '' {k : I | k ≠ j})) ∨
      (Module.finrank K A ≤ Module.finrank K (Submodule.span K (Set.range w)) + 1 ∧
        3 ≤ Module.finrank K (Submodule.span K (Set.range v)))) →
    ∀ L : A →ₗ[K] K,
      (∀ i j k : I, i ≠ j → L (w i * w j * v k) = 0) → L = 0

/-- Signed elimination at a six-point ramified cut and reconstruction of the complete ordered product Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointRamifiedTrace : Prop :=
  let S := fun v : Fin 6 → ℚ =>
    ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
      v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
  let mul := fun u v : Fin 6 → ℚ =>
    u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
    u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
  let W : Fin 6 → Fin 6 → ℚ :=
    ![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
      ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
      ![0, -2/3, -22/3, -576, 0, 0],
      ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
      ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
      ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]
  let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
  let read := fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192
  let obs := fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)
  let A : Fin 6 → ℚ := ![6487/5130, -176207/119700, 45169/6463800, 1413107/2154600, 35263/3471300, -73681/115710]
  (∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
    let H := -3*t*x+16*t-2*y+4
    let Q := 4320*t^2+72*t+9
    let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let f1 := (x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1))
    let f2 := (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1))
    let f4 := 4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)
    let D := (t-1)*(t-y)*(t*x-1)*(t*x-y)
    let V := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y) +
      x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
    let l := algebraMap ℚ R
    let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
      l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
    let Z := f1=0 ∧ f2=0 ∧ f4=0 ∧ IsUnit (x-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-y)
    (let a := -27*t*x-5*x*y+6*x+42*y-76
     let b := -32*t*x*y+63*t*x+x*y-2*y
     let n := Q*x-16128*t^2-18+9*t*P
     let L := 15*t*(Q*x+16128*t^2+18)+(-260*t-8)*Q
     let K := 6220800*t^3*x-9953280*t^3-90720*t^2*x+17280*t^2+9720*t*x+237600*t-405*x+6210
     let m := 2*(y-t)*(x-1)*(t*x-y)
     let d := (x-1)*(t*x-1)*(1-y)
     let r := (1-x)*(t-1)*(t-y)*(x*(x-1)*(t*x-1)*(t*x-y))*(y*(y-t)*(y-t*x)*(y-1))
     f1=2*t*H+t*a+b ∧ f2=2*t*x^2*H+x*(t*a)+b ∧ f4=2*y^2*H+y*(t*a)+t*b ∧
     2*t*(x*t-y)-(2*t*x^2*t-2*y^2)+(2*t*x^2*y-x*2*y^2)=m ∧
     Q^2*t*(2*a+(42-5*x)*H)=(-1620-9*L)*(t^2*P)+t*L*n ∧
     15*Q^2*(2*b+(-32*t*x+x-2)*H)=(-155520-9*K)*(t^2*P)+(540+t*K)*n ∧
     (-1620-9*L)*(540+t*K)-t*L*(-155520-9*K)= -6480*Q^2 ∧
     -2*r=m*d*(x*y*(y-t)*(t-1)*(y-t*x))) ∧
    (t^2*P=0 → IsUnit Q) ∧
    (Z ↔ t^2*P=0 ∧ Q*x=16128*t^2+18-9*t*P ∧ H=0) ∧
    (Z →
    (∀ g h : Fin 6 → ℚ, E (mul g h) = E g * E h) ∧
    (IsUnit (x) ∧ IsUnit (y) ∧ IsUnit (x-1) ∧ IsUnit (y-1) ∧ IsUnit (t-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-1) ∧ IsUnit (t*x-y) ∧
    54*(y-1)*E (W 0) = Q*x*y*(y-t) ∧
    54*(t*x-1)*(y-1)*E (W 1) = -(Q*x*y)*(t-1)*(y-t*x) ∧
    54*E (W 2) = -t*(Q*x*y) ∧
    54*(x-1)*(y-1)*E (W 3) = -(Q*x*y)*(t-1)*(y-t*x) ∧
    54*(t*x-1)*E (W 4) = t*(Q*x)*(y-t*x) ∧
    54*(x-1)*(y-1)*E (W 5) = -(Q*x*y-t*(Q*x))*(y-t*x)) ∧
    V= -3*t*P*D ∧ E C= -4*t*P ∧
    108*(x-1)*(t*x-1)*(1-y)*E C = Q*x*y*(y-t)*(t-1)*(y-t*x)*(3*t*P))) ∧
  Function.Bijective obs ∧
  (∀ u v : Fin 6 → ℚ, read (mul u v) C = -4*u 0*v 0) ∧
  (∃ g : Fin 6 → ℚ, obs g = A ∧
    g = ![1/2, -9, 5554317584/15351525, -21728141888/3070305, -189443319808/15351525, 144423927808/243675] ∧
    mul g g = ![1/4, -9, -808425658145696/5237095996125, -4287771215507008/1047419199225, 388400617434621952/5237095996125, 68275244264603648/83128507875] ∧
    read (mul g g) C = -1)

/-- Simultaneous lifting on all faces of a family of normalized allocations Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.branchFaceDescent : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι]
      (p : Finset ι → R →+* R) (I : Finset ι → Ideal R) (f : Finset ι → R),
    (∀ x : R, p Finset.univ x = x) →
    (∀ (U V : Finset ι) (x : R), p U (p V x) = p (U ∩ V) x) →
    (∀ (U S : Finset ι) (x : R), x ∈ I S → p U x ∈ I S) →
    ((∃ g : Finset ι → R, (∀ S : Finset ι, f S - g S ∈ I S) ∧
      ∀ U S T : Finset ι, S ∩ U = T ∩ U → p U (g S) = p U (g T)) ↔
     ∀ U L : Finset ι, ∃ x : R, ∀ S : Finset ι, S ∩ U = L → p U (f S) - x ∈ I S)

/-- Two signed six-point reconstruction maps from symmetric channels and the mixed determinant Proposed by Axiom I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointMixedReconstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
    (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
    (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
    (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
    (∀ i j k : Fin 6, i < j → j < k → σ i j + σ i k + σ j k ≠ 0) →
    let A := σ 1 5
    let B := σ 2 5
    let C := σ 3 5
    let D := σ 4 5
    let E := σ 1 2 + σ 1 5 + σ 2 5
    let F := σ 1 3 + σ 1 5 + σ 3 5
    let G := σ 2 3 + σ 2 5 + σ 3 5
    let P := σ 1 4 + σ 1 5 + σ 4 5
    let Q := σ 2 4 + σ 2 5 + σ 4 5
    let S := σ 3 4 + σ 3 5 + σ 4 5
    let U := σ 0 4
    let V := σ 0 3
    let W := σ 0 2
    let H := σ 0 1
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) ∧
          H • ((x-y)*(x-z)*(x-1)) + (E-A-B) • (x*(x-z)*(x-1)) +
            (F-A-C) • (x*(x-y)*(x-1)) + (P-A-D) • (x*(x-y)*(x-z))=0 ∧
          W • ((y-x)*(y-z)*(y-1)) + (E-A-B) • (y*(y-z)*(y-1)) +
            (G-B-C) • (y*(y-x)*(y-1)) + (Q-B-D) • (y*(y-x)*(y-z))=0 ∧
          V • ((z-x)*(z-y)*(z-1)) + (F-A-C) • (z*(z-y)*(z-1)) +
            (G-B-C) • (z*(z-x)*(z-1)) + (S-C-D) • (z*(z-x)*(z-y))=0)) ∧
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let k := (B*H*d)/J
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
        y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
        x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y)) ∧
      let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
      let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
      let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
      let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
      let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
      let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
      let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
      let T := Polynomial (Polynomial K) ⧸ I
      let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
      let y : T := Ideal.Quotient.mk I Polynomial.X
      let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
      let Z := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
      let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
      let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
      let PB := fun i : Fin 6 => Ring.inverse (path i * endpt i)
      let PC := fun i : Fin 6 => Ring.inverse (path i)
      let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
      let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
        if rank i l < rank i h ∧ rank j l < rank j h then w else 0
      let M := fun j i : Fin 6 =>
        -((H + pre i j 1 0 (σ 1 2) + pre i j 2 0 (σ 1 3)) *
          (W + pre i j 0 1 (σ 1 2) + pre i j 2 1 (σ 2 3)) *
          (V + pre i j 0 2 (σ 1 3) + pre i j 1 2 (σ 2 3)))
      IsUnit Z ∧ (∀ j : Fin 6, (path j * endpt j) * PB j = 1 ∧ path j * PC j = 1) ∧
      ∃ nf : (Fin 6 → K) ≃ₗ[K] T,
        (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
          (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) ∧
        let ρ := fun g : T => nf.symm (Z*g) 5 / (A*E*U)
        let L := fun g : T => fun j : Fin 6 => ρ (PB j*g)
        let R := fun g : T => fun j : Fin 6 => ρ (PC j*g)
        let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
        let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
        (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) ∧ Function.Bijective R ∧
        ((∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
          let i := algebraMap K Y
          let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
            (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
            (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
          l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
            (A*B*U*F/C) • Bez) →
          (∀ g : T, GB (L g) = g ∧ GC (R g) = g) ∧
          (∀ u v : Fin 6 → K, L (GB u) = u ∧ R (GC v) = v ∧
            ρ (GB u * GC v) = ∑ j : Fin 6, ∑ k : Fin 6, M k j * u j * v k))

/-- The six directed partner paths and the ordered inverse at the ramified six-point cut Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedMixedInverse : Prop :=
  let V := Fin 6 → ℚ
  ∃ (S : V → V) (mul : V → V → V) (W : Fin 6 → V) (C : V) (read : V → V → ℚ) (obs : V → V) (A : V) (dot : V → V → ℚ) (p : Fin 6 → Fin 3 → Fin 3) (K : Fin 6 → V) (kb : V → V) (n : V) (q : Fin 6 → V) (recov : V → V) (mass : V → V),
    S = (fun v : Fin 6 → ℚ =>
        ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
          v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]) ∧
    mul = (fun u v : Fin 6 → ℚ =>
        u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
        u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))) ∧
    W = (![![4/3, 32/3, 48272/45, 31936/9, -1521664/45, -3325952/5],
          ![-4/3, -34/3, -5312/5, -22880/3, 760832/15, 4988928/5],
          ![0, -2/3, -22/3, -576, 0, 0],
          ![4/3, 22/3, 8362/15, -8576/3, -169984/15, 344064/5],
          ![0, -2/3, -752/145, -18016/29, -560128/435, -172032/145],
          ![-4/3, -8, -16336/29, 222656/87, 350208/29, -1720320/29]]) ∧
    C = (![0, 68, 192, 17664, -352256, -4128768]) ∧
    read = (fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192) ∧
    obs = (fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)) ∧
    A = (![6487/5130, -176207/119700, 45169/6463800, 1413107/2154600, 35263/3471300, -73681/115710]) ∧
    dot = (fun (u v : V) => u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4+u 5*v 5) ∧
    p = (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]) ∧
    K = (let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
      let l : Fin 3 → ℚ := ![1,4,7/2]
      let r : Fin 3 → ℚ := ![1,4,9/2]
      let w : Fin 3 → ℚ := ![-1,2,-4]
      let a := fun i => (1/2:ℚ)*w i*l i*r i
      let s := fun j u v => if pos j u < pos j v then w u*w v*(l u-l v)*(r u-r v) else 0
      fun (i j : Fin 6) =>
        -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
        (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))) ∧
    kb = (fun (b : V) (i : Fin 6) => dot (K i) b) ∧
    n = (![0,1,48/17,4416/17,-88064/17,-1032192/17]) ∧
    recov = (fun (b : V) (j : Fin 6) => dot (fun i => q i j) (kb b)) ∧
    mass = (fun (b : V) (i : Fin 6) => read (mul (q i) (recov b)) C) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
      let l := algebraMap ℚ R
      let E := fun g : V => l (g 0)+l (g 1)*t+l (g 2)*t^2+l (g 3)*t^3+l (g 4)*t^4+l (g 5)*t^5
      let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
      let Q := 4320*t^2+72*t+9
      let z : Fin 3 → R := ![t,1,y]
      let u : Fin 3 → R := ![1,1,y]
      let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
      let d := (x-1)*(t*x-1)*(1-y)
      let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
      let B := fun i => -(u (p i 0))*mid i*v (p i 2)
      let D := fun i => x*(-(u (p i 0)))*mid i
      (0-t)*(t-t*x)*(t*x-1)*(1-y)=t^2*d ∧
      (∀ i : Fin 6,
        -(z (p i 0))*mid i*(z (p i 2)-t*x)=(if p i 1=0 then 1 else t)*B i ∧
        t*x*(-(z (p i 0)))*mid i=t*(if p i 0=0 then t else 1)*D i) ∧
      (t^2*P=0 → Q*x=16128*t^2+18-9*t*P → -3*t*x+16*t-2*y+4=0 →
        (∀ g h : V, E (mul g h)=E g*E h) ∧
        IsUnit Q ∧ IsUnit d ∧ E C= -4*t*P ∧
        ∀ i : Fin 6, IsUnit (B i) ∧ IsUnit (D i) ∧
          54*B i*E (W i)=Q*x*y*(y-t)*(t-1)*(y-t*x)*(if p i 1=0 then t else 1) ∧
          D i*E (q i)=d*(if p i 0=0 then 1 else t))) ∧
    (∀ b : V, obs (recov b)=b ∧ recov (obs b)=b ∧
      recov b 0 = dot ![15/8,7/4,-15,55,-63/4,441/8] b ∧
      recov b 1 = dot ![165/8,14,510,20,-1197/2,315/8] b) ∧
    (∀ b c : V,
      let g := recov b
      let h := recov c
      read (mul g h) C = dot (kb b) (mass c) ∧
      dot (kb b) (mass c) = -4*g 0*h 0 ∧
      mul g h 0=g 0*h 0 ∧ mul g h 1=g 0*h 1+g 1*h 0) ∧
    (fun i => q i 0) = ![-1/2,1/4,0,0,0,0] ∧
    (fun i => q i 1) = ![1/4,-7/8,1/4,1/4,1/8,-1/4] ∧
    S n=0 ∧ mul n n=0 ∧ obs n= ![-4/51,4/51,0,-4/51,0,4/51] ∧
    (∀ b : V, mass (b+obs n)=mass b ∧ recov (b+obs n) 1=recov b 1+1) ∧
    recov A= ![1/2,-9,5554317584/15351525,-21728141888/3070305,-189443319808/15351525,144423927808/243675] ∧
    mass A= ![1,-1/2,0,0,0,0] ∧ mul (recov A) (recov A) 0=1/4 ∧
    mul (recov A) (recov A) 1= -9 ∧ dot (kb A) (mass A)= -1

/-- The six-point endpoint determinant equals the quotient divided determinant over rings Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointGradientBezout : Prop :=
  ∀ (R : Type) [CommRing R] (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R),
    E+F+G+P+Q+S=2*(A+B+C0+D) → U=E+F+G-(A+B+C0) → V=E+P+Q-(A+B+D) →
    W=F+P+S-(A+C0+D) → H=G+Q+S-(B+C0+D) →
    A*u+B*v+C0*w+D=0 → E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0 →
    U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0 →
    A*x+B*y+C0*z+D=0 → E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0 →
    U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0 →
    IsUnit (B*G*C0) → IsUnit (A*B*U*F) →
    IsUnit ((x-y)*(x-z)*(y-z)) → IsUnit (u*v*w*(u-v)*(u-w)*(v-w)) →
    B*G*p= -A*F → B*G*q=C0*E-B*F-A*G → B*G*r=C0*P-D*F-A*S →
    B*G*s=C0*Q-D*G-B*S → B*G*d= -D*S → A*F*t=C0*E-B*F →
    A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F →
    A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)) →
    A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S) →
    A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S) → A*B*U*F*k= -B*H*D*S →
    ∀ (h i j l m n : R), h*x*u=H → i*y*v=W → j*z*w=V →
    l*(x-y)*(u-v)=E-A-B → m*(x-z)*(u-w)=F-A-C0 → n*(y-z)*(v-w)=G-B-C0 →
    let a11 := -h+(y-1)*l+(z-1)*m
    let a22 := -i+(x-1)*l+(z-1)*n
    let a33 := -j+(x-1)*m+(y-1)*n
    let a12 := -(x-1)*l
    let a13 := -(x-1)*m
    let a21 := -(y-1)*l
    let a23 := -(y-1)*n
    let a31 := -(z-1)*m
    let a32 := -(z-1)*n
    let det := a11*(a22*a33-a23*a32)-a12*(a21*a33-a23*a31)+a13*(a21*a32-a22*a31)
    let bez := (x^2+x*u+u^2-a*(x+u)-c-(t*(x+u)+b)*y)*(y+v-q*u-s) -
      (t*u^2+b*u+e)*(p*(x+u)+q*y+r)
    C0 * (x*y*z*(x-y)*(x-z)*(y-z) * det) = A*B*U*F * bez

/-- The signed six-point momentum kernel is the inverse residue tensor of the polynomial scattering algebra Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointCyclicCoevaluation : Prop :=
  ∀ (R : Type) [CommRing R] (A B C D E F G P M : R),
    let S := 2*(A+B+C+D)-E-F-G-P-M
    let U := E+F+G-A-B-C
    let V := E+P+M-A-B-D
    let W := F+P+S-A-C-D
    let H := G+M+S-B-C-D
    IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
    IsUnit P → IsUnit M → IsUnit S → IsUnit U →
    IsUnit (D*U-(A+B+C)*(V+W+H)) →
    IsUnit V → IsUnit W → IsUnit H → IsUnit (A+B-E) → IsUnit (A+C-F) → IsUnit (B+C-G) →
    IsUnit (A+B+C+D) → IsUnit (P+E+F-2*A) → IsUnit (M+E+G-2*B) →
    IsUnit (S+F+G-2*C) → IsUnit (U+V-E) → IsUnit (U+W-F) → IsUnit (U+H-G) →
    let n := B*G
    let l := A*B*U*F
    let p := Ring.inverse n * (-A*F)
    let q := Ring.inverse n * (C*E-B*F-A*G)
    let r := Ring.inverse n * (C*P-D*F-A*S)
    let s := Ring.inverse n * (C*M-D*G-B*S)
    let d := Ring.inverse n * (-D*S)
    let t := Ring.inverse (A*F) * (C*E-B*F)
    let a := Ring.inverse l * (A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F)
    let b := Ring.inverse l * (B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)))
    let c := Ring.inverse l * (B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S))
    let e := Ring.inverse l * (B*G*H*D+B*H*(C*M-D*G-B*S))
    let k := Ring.inverse l * (-B*H*D*S)
    let u := Ring.inverse (C*E) * (B*F)
    (∀ (T : Type) [CommRing T] (m : R →+* T) (x y z : T),
      let h1 := m A*x+m B*y+m C*z+m D
      let h2 := m E*(x*y)+m F*(x*z)+m G*(y*z)+m P*x+m M*y+m S*z
      let h3 := m U*(x*y*z)+m V*(x*y)+m W*(x*z)+m H*(y*z)
      let f := y^2-(m p*x^2+m r*x+m d+(m q*x+m s)*y)
      let g := x^3-(m a*x^2+m c*x+m k)-(m t*x^2+m b*x+m e)*y
      let dx := -(m H*(x-1)*(x-y)*(x-z)+(m E-m A-m B)*x*(x-1)*(x-z)+(m F-m A-m C)*x*(x-1)*(x-y)+(m P-m A-m D)*x*(x-y)*(x-z))
      let dy := -(m W*(y-1)*(y-x)*(y-z)+(m E-m A-m B)*y*(y-1)*(y-z)+(m G-m B-m C)*y*(y-1)*(y-x)+(m M-m B-m D)*y*(y-x)*(y-z))
      let dz := -(m V*(z-1)*(z-x)*(z-y)+(m F-m A-m C)*z*(z-1)*(z-y)+(m G-m B-m C)*z*(z-1)*(z-x)+(m S-m C-m D)*z*(z-x)*(z-y))
      let v := x*y*z*((x-1)*(y-1)*(z-1))*(x-y)*(x-z)*(y-z)
      (dx=x^2*h1-x*h2+h3 ∧ dy=y^2*h1-y*h2+h3 ∧ dz=z^2*h1-z*h2+h3 ∧
        Matrix.det !![x^2,-x,1; y^2,-y,1; z^2,-z,1] * v =
          (x*(x-1)*(x-y)*(x-z))*(y*(y-1)*(y-x)*(y-z))*(z*(z-1)*(z-x)*(z-y)) ∧
        (IsUnit v → (dx=0 ∧ dy=0 ∧ dz=0 ↔ h1=0 ∧ h2=0 ∧ h3=0))) ∧
      (h1=0 ∧ h2=0 ∧ h3=0 → IsUnit v) ∧
      m C*h2=(m F*x+m G*y+m S)*h1-m B*m G*f ∧
      m B*m G*m C*h3=m B*m G*(m U*x*y+m W*x+m H*y)*h1-m B*(m U*x+m H)*(m B*m G*f)+m A*m B*m U*m F*g ∧
      (h1=0 ∧ h2=0 ∧ h3=0 ↔ h1=0 ∧ f=0 ∧ g=0)) ∧
    (u*(1-t*(p*t+q))=1) ∧
    let aa : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let bb : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
    let gg : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let ll : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C aa + Polynomial.C bb * Polynomial.X)
    let g : Polynomial (Polynomial R) := Polynomial.C gg + Polynomial.C ll * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial R)))
    ∀ (Q : Type) [CommRing Q] [Algebra R Q] (j : ((Polynomial (Polynomial R)) ⧸ I) ≃ₐ[R] Q),
    let x : Q := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : Q := j (Ideal.Quotient.mk I Polynomial.X)
    let z : Q := Ring.inverse C • (-(A • x + B • y + D • (1 : Q)))
    let vdm := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
    let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
    let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
    let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
    let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
      if p j < q j ∧ p i < q i then a else 0
    let K := fun j i : Fin 6 =>
      -((H+before j i i2 i1 (E-A-B)+before j i i3 i1 (F-A-C)) *
        (W+before j i i1 i2 (E-A-B)+before j i i3 i2 (G-B-C)) *
        (V+before j i i1 i3 (F-A-C)+before j i i2 i3 (G-B-C)))
    let Bp : Fin 6 → Q := ![x*(x-y)*(y-z)*(z-1),x*(x-z)*(z-y)*(y-1),y*(y-x)*(x-z)*(z-1),y*(y-z)*(z-x)*(x-1),z*(z-x)*(x-y)*(y-1),z*(z-y)*(y-x)*(x-1)]
    let Cp : Fin 6 → Q := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
    let PB := fun i => Ring.inverse (Bp i)
    let PC := fun i => Ring.inverse (Cp i)
    let RB := fun b : Fin 6 → R => ∑ i, ∑ j, (b i*K j i) • PC j
    let RC := fun c : Fin 6 → R => ∑ i, ∑ j, (K j i*c j) • PB i
    A • x+B • y+C • z+D • (1:Q)=0 ∧
    E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0 ∧
    U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0 ∧
    IsUnit vdm ∧ (∀ i, IsUnit (Bp i) ∧ IsUnit (Cp i)) ∧
    let ι := algebraMap R (TensorProduct R Q Q)
    let L := (Algebra.TensorProduct.includeLeft : Q →ₐ[R] TensorProduct R Q Q)
    let J := (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R Q Q)
    let D0 := ((L x)^2+L x*J x+(J x)^2-ι a*(L x+J x)-ι c-(ι t*(L x+J x)+ι b)*L y) *
      (L y+J y-ι q*J x-ι s)-(ι t*(J x)^2+ι b*J x+ι e)*(ι p*(L x+J x)+ι q*L y+ι r)
    L ((C * Ring.inverse l) • vdm) *
      (∑ i, ∑ j, K j i • TensorProduct.tmul R (PB i) (PC j)) = D0 ∧
    ∃ tr : Q →ₗ[R] R,
      tr 1=0 ∧ tr x=0 ∧ tr (x^2)=0 ∧ tr y=0 ∧ tr (x*y)=0 ∧ tr (x^2*y)=u ∧
      (∀ v w : Polynomial R, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
        tr (j (Ideal.Quotient.mk I (Polynomial.C v+Polynomial.C w*Polynomial.X))) = u*w.coeff 2) ∧
      (A*E*U)*(C*Ring.inverse l)*u=1 ∧
      let ρ := fun g : Q => tr (((C * Ring.inverse l) • vdm) * g)
      let OB := fun g : Q => fun i => ρ (PB i*g)
      let OC := fun g : Q => fun j => ρ (PC j*g)
      (∀ φ : Q →ₗ[R] R, ∃! z : Q, ∀ w, ρ (z*w)=φ w) ∧
      (∀ g, RB (OB g)=g) ∧ (∀ g, RC (OC g)=g) ∧
      (∀ b, OB (RB b)=b) ∧ (∀ c, OC (RC c)=c) ∧
      (∀ b c, ρ (RB b * RC c)=∑ i, ∑ j, b i*K j i*c j) ∧
      (∀ g h b c, OB g=b → OC h=c → RB b * RC c=g*h ∧ ρ (g*h)=∑ i, ∑ j, b i*K j i*c j)

/-- The whole marked chart at the ramified six-point cut and its signed path ratios Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointIntervalChart : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R],
    let S : Fin 10 → Finset (Fin 4) :=
      ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
    let l : Fin 4 → Fin 10 := ![0,1,2,3]
    let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
    let B := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    let N := fun C : Fin 10 → Fin 4 → R =>
      (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : Fin 10, B a b c →
         C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
    let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
    let U := fun t x y : R => IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧
      IsUnit (y-1) ∧ IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y
    let G := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
      let w := fun a : Fin 10 => if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
      ∀ (a : Fin 10) (i : Fin 4), (∑ j ∈ S a, w a j) * C a i = if i ∈ S a then w a i else 0
    let J := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
      C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
    let f1 := fun t x y : R => (x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1))
    let f2 := fun t x y : R => (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1))
    let f4 := fun t x y : R => 4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)
    let Z := fun t x y : R => f1 t x y=0 ∧ f2 t x y=0 ∧ f4 t x y=0 ∧
      IsUnit (x-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-y)
    let e := Pi.basisFun R (Fin 10)
    let p := fun i : Fin 4 => e (l i)
    let E : Fin 5 → Fin 5 → Fin 10 :=
      ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
    let L : Fin 10 → Fin 5 := ![0,1,2,3,0,1,2,0,1,0]
    let H : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]
    let W := fun (σ : Equiv.Perm (Fin 5)) (a : Fin 10) => s (E (σ (L a)) (σ (H a)))
    let word := fun (C : Fin 10 → Fin 4 → R) (σ : Equiv.Perm (Fin 5)) =>
      (Matrix.of (fun i : Fin 4 => C (E (σ i.castSucc) (σ i.succ)))).det
    let u : Fin 6 → ℤ := ![0,2,4,8,7,6]
    let v : Fin 6 → ℤ := ![0,2,4,8,9,10]
    let k : Fin 6 → ℤ := ![1,-2,1,4,-8,4]
    let h : Fin 10 → ℤ := ![-1,-1,8,4,2,-36,-15,32,70,-63]
    ((∑ i : Fin 6, k i) = 0 ∧ (∑ i : Fin 6, k i*u i) = 0 ∧ (∑ i : Fin 6, k i*v i) = 0 ∧
      (∑ i : Fin 6, k i*u i*v i) = 0 ∧
      ∀ a : Fin 10, s a = (h a : R) ∧
        let i := (L a).castSucc
        let j := (H a).castSucc
        8*h a = k i*k j*(u i-u j)*(v i-v j)) ∧
    (∀ (σ : Equiv.Perm (Fin 5)) (C : Fin 10 → Fin 4 → R), N C →
      (∀ i : Fin 4, (∑ a : Fin 10, W σ a * C a i) = 0) → IsUnit (word C σ.symm)) ∧
    (∀ (C : Fin 10 → Fin 4 → R) (t x y : R), U t x y → G C t x y →
      (∀ r : Fin 4 → Fin 10,
        (∀ i j : Fin 4, S (r i) ⊆ S 4 → S (r j) ⊆ S 4 → i = j) →
        t ∣ (Matrix.of (fun i : Fin 4 => C (r i))).det) ∧
      (Matrix.of (fun i : Fin 4 => C (![9,1,2,3] i))).det = C 9 0 ∧
      ∀ σ : Equiv.Perm (Fin 5),
        let r := fun i : Fin 4 => E (σ i.castSucc) (σ i.succ)
        let m := ∑ i : Fin 4, if S (r i) ⊆ S 4 then 0 else (1 : ℕ)
        let d : Fin 10 → R := ![1,x-1,1-t*x,y-1,x,1-t,y-t*x,1,y-t,y]
        let b := ∏ i : Fin 4, (if σ i.castSucc < σ i.succ then (1:R) else -1)*d (r i)
        2 ≤ m ∧ IsUnit b ∧ b * word C σ =
          (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * (t^(m-2)*(x-1)*(1-t*x)*(y-1))) ∧
    (∀ C : Fin 10 → Fin 4 → R, ∃! P : (Fin 10 → R) [⋀^(Fin 4)]→ₗ[R] R,
      ∀ v : Fin 4 → Fin 10 → R, P v = (Matrix.of (fun i => ∑ a : Fin 10, v i a • C a)).det) ∧
    (∀ (b : Fin 10 → R) (P : (Fin 10 → R) [⋀^(Fin 4)]→ₗ[R] R) (C : Fin 10 → Fin 4 → R),
      (P p = 1 ∧
       (∀ (a : Fin 10) (i : Fin 4), C a i = P (Function.update p i (e a))) ∧
       (∀ (v : Fin 4 → Fin 10 → R) (i : Fin 4) (u : Fin 10 → R),
         P (Function.update v i u) =
          ∑ j : Fin 4, P (Function.update p j u) * P (Function.update v i (p j))) ∧
       (∀ a b c : Fin 10, B a b c → ∀ (v : Fin 4 → Fin 10 → R) (i j : Fin 4), i ≠ j →
         P (Function.update (Function.update v i (e a - e c)) j (e b - e c)) = 0) ∧
       (∀ (v : Fin 4 → Fin 10 → R) (i : Fin 4), P (Function.update v i b) = 0)) ↔
      (N C ∧ (∀ i : Fin 4, (∑ a : Fin 10, b a * C a i) = 0) ∧ ∀ v : Fin 4 → Fin 10 → R,
          P v = (Matrix.of (fun i => ∑ a : Fin 10, v i a • C a)).det)) ∧
    (∀ C : Fin 10 → Fin 4 → R, N C → θ C = 0 →
      ∃ t x y : R, J C t x y ∧ U t x y ∧ G C t x y ∧ Z t x y ∧
        ∀ t' x' y' : R, J C t' x' y' → t'=t ∧ x'=x ∧ y'=y) ∧
    (∀ t x y : R, Z t x y ↔ U t x y ∧
      ∃! C : Fin 10 → Fin 4 → R, N C ∧ θ C = 0 ∧ J C t x y) ∧
    (∀ (C : Fin 10 → Fin 4 → R) (t x y : R), U t x y →
      (G C t x y ↔ N C ∧ J C t x y) ∧
      (G C t x y →
        (θ C = 0 ↔ Z t x y) ∧
        f1 t x y = -(t-1)*(t-y)*((x-1)*θ C 0-θ C 1) ∧
        f2 t x y = -x*(t*x-y)*((1-t*x)*θ C 1-t*(x-1)*θ C 2) ∧
        f4 t x y = y*(y-t)*(y-t*x)*θ C 3 ∧
        (∀ a : Fin 10, ¬ S a ⊆ S 4 → ∀ i ∈ S 4, t ∣ C a i) ∧ C 9 0 ∣ t))

/-- Directed gluon sums, physical child Pfaffians and the marked gravity product at two six-point cuts Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.orderedPhysicalSixCuts : Prop :=
  let ab : Fin 6 → ℚ × ℚ := ![(1,2),(3,-1),(2,5),(1,-4),(4,3),(2,-3)]
  let bb : Fin 6 → ℚ × ℚ := ![(1,5),(13/17,-12/17),(23/17,-50/17),(-2,3),(-22/9,16/9),(26/9,-32/9)]
  let l : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
  let r : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
  let k : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
  let ar := fun i => (l i,(1:ℚ))
  let br := fun i => (k i*r i,k i)
  let B₀ : Fin 6 → ℚ := ![-943566700262/104550895833615,
    -7712440736330029913/55507346118995373603,437733463649/3548748269430,
    -42666439472338837/300087121910578002,163735883649467/989890376017725,
    42664484580374/7725607522461675]
  let A : Fin 6 → ℚ := ![6487/5130,-176207/119700,45169/6463800,
    1413107/2154600,35263/3471300,-73681/115710]
  let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
    [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
  let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
  let cuts := fun w : List (Fin 6) =>
    ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
      (uv.1.filter neg).length == 1
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let row := fun (a b : Fin 6 → ℚ × ℚ) (η : ℚ × ℚ) (c : ℚ) (w : List (Fin 6)) =>
    let terms := (cuts w).map fun uv =>
      let I := uv.1
      let J := uv.2
      let col := fun (e : ℚ × ℚ) =>
        (I.map fun i => ((a i).1*((b i).1*e.1+(b i).2*e.2),
          (a i).2*((b i).1*e.1+(b i).2*e.2))).sum
      let v := col η
      let s := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((I.filter neg).getD 0 0)) v *
        det (a ((J.filter neg).getD 0 0)) (a ((J.filter neg).getD 1 0))
      let den := s*cyc I*cyc J
      ((J.filter neg).length == 2 && den != 0, num^4 / den)
    (terms.all Prod.fst,c*(terms.map Prod.snd).sum)
  let b := fun p q : (ℚ × ℚ) × ℚ × ℚ => det p.1 q.1*det p.2 q.2
  let pf := fun (z : ℚ) (p q r e f g h : (ℚ × ℚ) × ℚ × ℚ) =>
    let A := -b e q-b e r/z
    let B := -b e f
    let C := -b e r/z
    let D := -b e g/z
    let E := b f p
    let F := b p r/z
    let G := b g p/z
    let H := b f r/(1-z)
    let I := b f g/(1-z)
    let J := b g p/z+b g q/(z-1)
    (z-1)*(b h e*(E*J-F*I+G*H)-(b h q+b h r)*(B*J-C*I+D*H)+
      b h f*(A*J-C*G+D*F)-b h r*(A*I-B*G+D*E)+b h g*(A*H-B*F+C*E))
  let test := fun (a c : Fin 6 → ℚ × ℚ) (u v w : ℚ × ℚ) (σ τ x y scale : ℚ)
      (B : Fin 6 → ℚ) (jx jy left right gl gr parent gravity : ℚ) =>
    let P := (u,v)
    let M := (u,(-v.1,-v.2))
    let T := (u,(τ*v.1,τ*v.2))
    let p := fun i => (a i,c i)
    let minus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
      (q.1,σ*w.1/det q.2 w,σ*w.2/det q.2 w)
    let plus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
      ((w.1/det w q.1,w.2/det w q.1),q.2)
    let guard := fun q : (ℚ × ℚ) × ℚ × ℚ =>
      det q.2 w * det w q.1 != 0 && b (plus q) q == 0 && b (minus q) q == 0
    let L := fun e => pf x (p 0) (p 1) (p 2) (minus (p 0)) (minus (p 1)) (plus (p 2)) e
    let R := fun e => pf y P (p 3) (p 4) e (minus (p 3)) (plus (p 4)) (plus (p 5))
    let J := fun z s t : ℚ => -s/z^2-t/(z-1)^2
    let X := J x (b (p 0) (p 2)) (b (p 1) (p 2))
    let Y := J y (b P (p 4)) (b (p 3) (p 4))
    let dl := det (a 0) (a 1)*det (a 1) (a 2)*det (a 2) u*det u (a 0)
    let dr := det u (a 3)*det (a 3) (a 4)*det (a 4) (a 5)*det (a 5) u
    let mass := fun q : (ℚ × ℚ) × ℚ × ℚ => (q.1.1*q.2.1,q.1.1*q.2.2,q.1.2*q.2.1,q.1.2*q.2.2)
    let z := [p 0,p 1,p 2,p 3,p 4,p 5,P,M,T]
    let U := scale*L (plus T)
    let V := scale*R (minus P)
    let inv := -1/scale
    let pair := fun i j => b (p i) (p j)
    let hard : List (Fin 6) := [0,1,2,3,4]
    let isolated := hard.all fun i =>
      ((hard ++ [5]).all fun j => i == j || pair i j != 0) &&
      (hard.all fun j => (hard ++ [5]).all fun h =>
        !(i == 0 && i < j && j < h) ||
          ((pair i j+pair i h+pair j h == 0) == (j == 1 && h == 2)))
    let out := fun η => words.map (row a c η (inv*(-τ*scale)*scale))
    let perms := words.map fun w => (w.drop 1).take 3
    let K := fun (α β : List (Fin 6)) =>
      -((α.map fun i => pair 0 i +
        (((α.take (α.idxOf i)).filter fun j => β.idxOf j < β.idxOf i).map
          fun j => pair j i).sum).prod)
    let pos : Fin 6 → ℚ := ![0,1,x,1,y,0]
    let edge := fun (i j : Fin 6) =>
      if i < 3 then (if j < 3 then ((1:ℕ),pos i-pos j) else (0,-pos j))
      else (0,pos i-(if j < 3 then 0 else pos j))
    let gap := fun L : List (Fin 6) =>
      let E := List.zipWith edge L (L.drop 1)
      ((E.map Prod.fst).sum,(E.map Prod.snd).prod)
    let base := gap [0,1,2,3,4]
    let paths := perms.map fun β => gap (2::0::β)
    let q := paths.map fun f => if f.1 == base.1 then base.2/f.2 else 0
    let weights := fun η =>
      let Y := (out η).map Prod.snd
      perms.map fun β => (List.zipWith (fun α v => K α β*v) perms Y).sum
    let recov := fun η => (List.zipWith (· * ·) q (weights η)).sum
    let dx := (pair 2 3+pair 2 4/y)/X
    let dy := -(pair 1 4+x*pair 2 4)/(y^2*Y)
    let H := -(pair 1 3+pair 1 4/y+x*(pair 2 3+pair 2 4/y))
    let dH := -dx*(pair 2 3+pair 2 4/y)-pair 1 3-pair 1 4*(1-dy)/y^2-
      x^2*pair 2 3-x*pair 2 4*(x-dy)/y^2
    let dq := fun h : ℚ =>
      let dz : Fin 6 → ℚ := ![0,1,x,0,dy,0]
      let du : Fin 6 → ℚ := ![0,0,h,0,0,0]
      let log := fun L : List (Fin 6) =>
        (List.zipWith (fun i j =>
          let f := edge i j
          let v := if f.1 == 1 then du else dz
          (v i-v j)/f.2) L (L.drop 1)).sum
      perms.map fun β =>
        let L := 2::0::β
        let f := gap L
        (base.2/f.2)*(if base.1 == f.1 then log [0,1,2,3,4]-log L
          else if base.1 == f.1+1 then 1 else 0)
    let dg := fun h => (List.zipWith (· * ·) (dq h) (weights (2,13))).sum
    let valid :=
      mass (p 0)+mass (p 1)+mass (p 2) == mass P &&
      mass (p 3)+mass (p 4)+mass (p 5) == mass M &&
      z.all guard && x*y*(x-1)*(y-1)*(x+1)*(y+1)*X*Y*dl*dr != 0 &&
      b (p 0) (p 2)/x+b (p 1) (p 2)/(x-1) == 0 && b P (p 4)/y+b (p 3) (p 4)/(y-1) == 0 &&
      b (plus T) (minus P) == -1 && b (minus T) (plus P) == -1 &&
      b (plus T) (plus P) == 0 && b (minus T) (minus P) == 0 &&
      L (minus T) == 0 && R (plus P) == 0 &&
      -U/((1-x)^2*X) == -τ*scale*(det (a 0) (a 1)^4/dl) &&
      -V/((1-y)^2*Y) == scale*(det u (a 3)^4/dr) &&
      X == jx && Y == jy && U == left && V == right &&
      inv*(scale*b (plus T) (minus P)) == 1 && inv*(scale*b (minus T) (plus P)) == 1 &&
      inv*(U*V) == parent && -U^2/((1-x)^2*X) == gl && -V^2/((1-y)^2*Y) == gr &&
      inv^2*gl*gr == gravity && parent^2/((1-x)^2*(1-y)^2*X*Y) == gravity
    valid = true ∧ isolated = true ∧ base.1=2 ∧ base.2 ≠ 0 ∧
    (paths.all fun f => f.1 ≤ base.1 && f.2 != 0) = true ∧
    q=[(1-x)/x,-(1-x)/(x*y),0,0,0,0] ∧
    out (2,13)=List.ofFn (fun i => (true,B i)) ∧ out (5,19)=List.ofFn (fun i => (true,B i)) ∧
    recov (2,13)=inv*(U*V) ∧ recov (5,19)=inv*(U*V) ∧
    recov (2,13)*recov (5,19)/((1-x)^2*(1-y)^2*X*Y)=gravity ∧
    ((τ=1 ∧ H=32344/245) ∨ (τ= -1 ∧
      dx=1 ∧ dy=5 ∧ H=0 ∧ dH=51/2 ∧
      dq dx=[1/4,-7/8,1/4,1/4,1/8,-1/4] ∧ dg dx= -9 ∧
      2*recov (2,13)*dg dx= -9 ∧ dg (-16)= -53/4))
  words.map (fun w => (cuts w).length) = [6,8,6,8,8,8] ∧
  (test ab bb (3,4) (2,-1) (0,1) (-1) 1 (15/49) (-35/288) 1 B₀
    (1294139/8670) (5308416/11305) (26411/255) (-131072/315)
    (-1294139/8670) (-268435456/915705) (494534656/11475)
    (24813770899456/567083025) ∧
    (494534656/11475)/((1-15/49)*(1+35/288):ℚ)=387715170304/7001025) ∧
  test ar br (1,0) (1,0) (-1,1) 1 (-1) 2 2 (1/2) A
    (1/4) (-1) (1/8) (-2) (-1/16) 4 (1/2) (-1)

/-- Conserving spinor shifts give the physical fourteen-row insertion system through first order Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointPhysicalInsertionJet : Prop :=
  let ab : Fin 6 → ℚ × ℚ := ![(1,2),(3,-1),(2,5),(1,-4),(4,3),(2,-3)]
  let bb : Fin 6 → ℚ × ℚ := ![(1,5),(13/17,-12/17),(23/17,-50/17),(-2,3),(-22/9,16/9),(26/9,-32/9)]
  let l : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
  let r : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
  let k : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
  let ar := fun i => (l i,(1:ℚ))
  let br := fun i => (k i*r i,k i)
  let B₀ : Fin 6 → ℚ := ![-943566700262/104550895833615,
    -7712440736330029913/55507346118995373603,437733463649/3548748269430,
    -42666439472338837/300087121910578002,163735883649467/989890376017725,
    42664484580374/7725607522461675]
  let A : Fin 6 → ℚ := ![6487/5130,-176207/119700,45169/6463800,
    1413107/2154600,35263/3471300,-73681/115710]
  let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
    [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
  let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
  let cuts := fun w : List (Fin 6) =>
    ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
      (uv.1.filter neg).length == 1
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let extra : List (List (Fin 6)) := [[0,3,1,2,4,5],[0,1,3,2,4,5],[0,4,1,2,3,5],[0,1,4,2,3,5],
    [0,1,2,3,4,5],[0,1,2,4,3,5],[0,1,3,4,5,2],[0,1,4,3,5,2]]
  let m := fun x y : ℚ × ℚ => (x.1*y.1,x.1*y.2+x.2*y.1)
  let div := fun x y : ℚ × ℚ => (x.1/y.1,(x.2*y.1-x.1*y.2)/y.1^2)
  let t : ℚ × ℚ := (0,1)
  let wedge := fun x y : (ℚ × ℚ) × ℚ × ℚ =>
    (det x.1 y.1,det x.2 y.1+det x.1 y.2)
  let sample := fun (a b : Fin 6 → ℚ × ℚ) (phase slope : ℚ) (η : ℚ × ℚ) =>
    let w : ℚ × ℚ := ((a 0).1/slope,(a 0).2/slope)
    let angle := fun i => (a i,if i=3 then -w else 0)
    let col := fun (I : List (Fin 6)) (e : ℚ × ℚ) =>
      let h := fun i => (b i).1*e.1+(b i).2*e.2
      let r : ℚ := (if I.contains 0 then 1 else 0)-(if I.contains 3 then 1 else 0)
      ((I.map fun i => ((a i).1*h i,(a i).2*h i)).sum,(r*h 3*w.1,r*h 3*w.2))
    let mass := fun I => wedge (col I (1,0)) (col I (0,1))
    let row := fun (pole : Bool) (W : List (Fin 6)) =>
      let parts := (cuts W).map fun uv =>
        let I := uv.1
        let J := uv.2
        let e := col I η
        let cyc := fun L : List (Fin 6) =>
          let z := L.map angle
          (List.zipWith wedge (e::z) (z++[e])).foldl m (1,0)
        let g := m (wedge (angle ((I.filter neg).getD 0 0)) e)
          (wedge (angle ((J.filter neg).getD 0 0)) (angle ((J.filter neg).getD 1 0)))
        let n := m (m g g) (m g g)
        let s := mass I
        let d := m (cyc I) (cyc J)
        if s.1 = 0 then (pole && s == t && d.1 != 0,true,div n d)
        else (d.1 != 0,false,div (if pole then m t n else n) (m s d))
      (parts.all Prod.fst && (parts.filter fun h => h.2.1).length == (if pole then 1 else 0),
        m (phase,0) (parts.map fun h => h.2.2).sum)
    let Z := ((words ++ extra.take 4).map (row false)) ++ (extra.drop 4).map (row true)
    let X := fun i : ℕ => (Z.getD i (false,0)).2
    let s := fun i j => mass [i,j]
    let a0 := s 0 2
    let b0 := s 1 2
    let c0 := s 3 5
    let d0 := s 3 4
    let f0 := s 4 5
    let L := s 0 3
    let M := s 0 4
    let N := s 1 3
    let O := s 1 4
    let H := s 2 3
    let K := s 2 4
    let ok := Z.all Prod.fst && slope != 0 &&
      mass [0,1,2] == t && mass [3,4,5] == t && mass [0,1,2,3,4,5] == (0,0) &&
      s 0 1+a0+b0 == t && c0+d0+f0 == t &&
      m f0 (X 6) == m M (X 5)+m (M+d0) (X 3)+m (M+d0+O) (X 2) &&
      m f0 (X 7) == m M (X 4)+m (M+O) (X 1)+m (M+O+d0) (X 0) &&
      m c0 (X 8) == m L (X 3)+m (L+d0) (X 5)+m (L+d0+N) (X 4) &&
      m c0 (X 9) == m L (X 2)+m (L+N) (X 0)+m (L+N+d0) (X 1) &&
      m (d0+c0) (X 10)+m c0 (X 11) == m t (m L (X 6)+m (L+N) (X 7)) &&
      m f0 (X 10)+m (d0+f0) (X 11) == m t (m M (X 8)+m (M+O) (X 9)) &&
      m a0 (X 12) == m b0 (X 10)+m t (m (b0+H) (X 7)+m (b0+H+K) (X 0)) &&
      m a0 (X 13) == m b0 (X 11)+m t (m (b0+K) (X 9)+m (b0+K+H) (X 1))
    (ok,Z.map Prod.snd)
  let check := fun (a b : Fin 6 → ℚ × ℚ) (phase slope : ℚ) (B : Fin 6 → ℚ)
      (tail : List (ℚ × ℚ)) =>
    let X := sample a b phase slope (2,13)
    X.1 = true ∧ (X.2.take 6).map Prod.fst = List.ofFn B ∧ X.2.drop 10 = tail ∧
      sample a b phase slope (5,19) = X
  check ab bb 1 8 B₀ [(50176/49419,-497963210901568/8380675336154121),
    (229376/27455,-15238946350952272/10455626108656575),(100352/43605,-98481062/4933074025),
    (458752/24225,-22119152659931011/3801816556512975)] ∧
  check ar br (-1/2) 2 A [(-2,120487/5220),(1,-17822/1215),(1,-2737/228),(-1/2,4913/665)]

/-- The represented six-point critical algebra, signed inverse tensor and ordered double-copy product Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointInteriorProduct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
    (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
    (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
    (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
    (∀ i j k : Fin 6, i < j → j < k → σ i j + σ i k + σ j k ≠ 0) →
    let A := σ 1 5
    let B := σ 2 5
    let C := σ 3 5
    let D := σ 4 5
    let E := σ 1 2 + σ 1 5 + σ 2 5
    let F := σ 1 3 + σ 1 5 + σ 3 5
    let G := σ 2 3 + σ 2 5 + σ 3 5
    let P := σ 1 4 + σ 1 5 + σ 4 5
    let Q := σ 2 4 + σ 2 5 + σ 4 5
    let S := σ 3 4 + σ 3 5 + σ 4 5
    let U := σ 0 4
    let V := σ 0 3
    let W := σ 0 2
    let H := σ 0 1
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) ∧
          H • ((x-y)*(x-z)*(x-1)) + (E-A-B) • (x*(x-z)*(x-1)) +
            (F-A-C) • (x*(x-y)*(x-1)) + (P-A-D) • (x*(x-y)*(x-z))=0 ∧
          W • ((y-x)*(y-z)*(y-1)) + (E-A-B) • (y*(y-z)*(y-1)) +
            (G-B-C) • (y*(y-x)*(y-1)) + (Q-B-D) • (y*(y-x)*(y-z))=0 ∧
          V • ((z-x)*(z-y)*(z-1)) + (F-A-C) • (z*(z-y)*(z-1)) +
            (G-B-C) • (z*(z-x)*(z-1)) + (S-C-D) • (z*(z-x)*(z-y))=0)) ∧
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let k := (B*H*d)/J
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
        y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
        x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y)) ∧
      let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
      let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
      let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
      let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
      let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
      let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
      let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
      let T := Polynomial (Polynomial K) ⧸ I
      let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
      let y : T := Ideal.Quotient.mk I Polynomial.X
      let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
      let Z := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
      let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
      let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
      let PB := fun i : Fin 6 => Ring.inverse (path i * endpt i)
      let PC := fun i : Fin 6 => Ring.inverse (path i)
      let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
      let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
        if rank i l < rank i h ∧ rank j l < rank j h then w else 0
      let M := fun j i : Fin 6 =>
        -((H + pre i j 1 0 (σ 1 2) + pre i j 2 0 (σ 1 3)) *
          (W + pre i j 0 1 (σ 1 2) + pre i j 2 1 (σ 2 3)) *
          (V + pre i j 0 2 (σ 1 3) + pre i j 1 2 (σ 2 3)))
      (∀ (R : Type) [CommRing R] [Algebra K R] (X Y Z' : R),
        (A • X+B • Y+C • Z'+D • (1:R)=0 ∧
         E • (X*Y)+F • (X*Z')+G • (Y*Z')+P • X+Q • Y+S • Z'=0 ∧
         U • (X*Y*Z')+V • (X*Y)+W • (X*Z')+H • (Y*Z')=0) ↔
        ∃! φ : T →ₐ[K] R, φ x = X ∧ φ y = Y ∧ φ z = Z') ∧
      (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
          let i := algebraMap K Y
          let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
            (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
            (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
          l Z * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
            (A*B*U*F/C) • Bez) ∧
      IsUnit Z ∧ (∀ j : Fin 6, (path j * endpt j) * PB j = 1 ∧ path j * PC j = 1) ∧
      ∃ nf : (Fin 6 → K) ≃ₗ[K] T,
        (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
          (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) ∧
        let ρ := fun g : T => nf.symm (Z*g) 5 / (A*E*U)
        let L := fun g : T => fun j : Fin 6 => ρ (PB j*g)
        let R := fun g : T => fun j : Fin 6 => ρ (PC j*g)
        let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
        let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
        (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) ∧ Function.Bijective R ∧
        ((∀ g : T, GB (L g) = g ∧ GC (R g) = g) ∧
          (∀ u v : Fin 6 → K, L (GB u) = u ∧ R (GC v) = v ∧
            ρ (GB u * GC v) = ∑ j : Fin 6, ∑ k : Fin 6, M k j * u j * v k))

/-- From normalized interval determinants and nine reversals to all signed six-point readings Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedCyclicFrames : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (C : Fin 10 → Fin 4 → R) (t x y : R),
    let S : Fin 10 → Finset (Fin 4) := ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
    let E : Fin 5 → Fin 5 → Fin 10 :=
      ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
    let g := fun a : Fin 10 => if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
    IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧ IsUnit (y-1) ∧
      IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y →
    (∀ (a : Fin 10) (i : Fin 4), (∑ j ∈ S a, g a j) * C a i = if i ∈ S a then g a i else 0) →
    ∃ w : (Fin 5 → Fin 5) → R,
      (∀ σ : Equiv.Perm (Fin 5), w σ = (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) *
        (Matrix.of (fun i : Fin 4 => C (E (σ i.castSucc) (σ i.succ)))).det) ∧
      (let rev : Fin 9 → Fin 5 → Fin 5 :=
         ![![1,0,2,3,4],![0,2,1,3,4],![0,1,3,2,4],![0,1,2,4,3],![2,1,0,3,4],
           ![0,3,2,1,4],![0,1,4,3,2],![3,2,1,0,4],![0,4,3,2,1]]
       let u := fun e : Fin 9 => 1 - (-1:R)^(S e.castSucc).card * w (rev e)
       let v := fun e : Fin 9 => if e=4 then x else u e
       let Ω := ∏ e : Fin 9, v e
       let d := (x-1)*(t*x-1)*(1-y)
       let m := fun (f : Fin 5 → Fin 5) (e : Fin 9) => (S e.castSucc).card -
         ∑ i : Fin 4, if S (E (f i.castSucc) (f i.succ)) ⊆ S e.castSucc then 1 else (0:ℕ)
       let M := fun (f : Fin 5 → Fin 5) (z : Fin 9 → R) =>
         (∏ i : Fin 4, if f i.castSucc < f i.succ then (1:R) else -1) * ∏ e : Fin 9, z e ^ m f e
       u 4=t*x ∧ (∏ e : Fin 9, u e)=t*Ω ∧ IsUnit Ω ∧ Ω*(x*y*(1-t)*(y-t*x))=d ∧
       (∀ κ : R, 54*d*κ=(4320*t^2+72*t+9)*x*y*(y-t)*(t-1)*(y-t*x) →
         54*Ω*κ= -(4320*t^2+72*t+9)*(y-t)) ∧
       (∀ σ : Equiv.Perm (Fin 5), w σ=M σ u ∧ w σ=t^(m σ 4)*M σ v) ∧
       (let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
        let z : Fin 3 → R := ![t,1,y]
        let a : Fin 3 → R := ![1,1,y]
        let b : Fin 3 → R := ![1-x,1-t*x,y-t*x]
        let L : Fin 3 → Fin 5 := ![1,3,4]
        ∀ i : Fin 6,
          let mid := (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
          let B := -(a (p i 0))*mid*b (p i 2)
          let D := x*(-(a (p i 0)))*mid
          let f := ![0,L (p i 0),L (p i 1),L (p i 2),2]
          let h := ![2,0,L (p i 0),L (p i 1),L (p i 2)]
          let β := t^(m f 4-1)*M f v
          1 ≤ m f 4 ∧ w f=t*β ∧ B*β=d*(if p i 1=0 then t else 1) ∧
            D*w h=d*(if p i 0=0 then 1 else t) ∧ IsUnit B ∧ IsUnit D ∧
            ∀ κ W q : R, 54*d*κ=(4320*t^2+72*t+9)*x*y*(y-t)*(t-1)*(y-t*x) →
              ((54*B*W=(4320*t^2+72*t+9)*x*y*(y-t)*(t-1)*(y-t*x)*(if p i 1=0 then t else 1) ∧
                D*q=d*(if p i 0=0 then 1 else t)) ↔ W=κ*β ∧ q=w h)))

/-- Signed determinant, regular duality and face insertion at the ramified six-point cut Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedFaceAdjoint : Prop :=
  let S := fun v : Fin 6 → ℚ =>
    ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
      v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
  let mul := fun u v : Fin 6 → ℚ =>
    u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
    u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
  let D : Fin 6 → Fin 6 → ℚ :=
    ![![0,-17,-48,-4416,88064,1032192], ![-17,-48,-4416,88064,1032192,0],
      ![-48,-4416,88064,1032192,0,0], ![-4416,88064,1032192,0,0,0],
      ![88064,1032192,0,0,0,0], ![1032192,0,0,0,0,0]]
  let C : Fin 6 → ℚ := ![0, 68, 192, 17664, -352256, -4128768]
  let e := (-1/17 : ℚ) • D 1 + (48/289 : ℚ) • D 0
  (C ≠ 0 ∧ mul C C = 0 ∧ S e ≠ 0 ∧ mul (S e) (S e) = 0 ∧
  (∀ g : Fin 6 → ℚ, (fun i => (mul g (D i)) 5 / 1032192) = g ∧
    (S g = 0 ↔ ∃ c : ℚ, g = c • C) ∧
    ((∃ v : Fin 6 → ℚ, S v = g) ↔ g 0 = 0) ∧
    mul C g = g 0 • C ∧ (mul (S e) g) 5 / 1032192 = -g 0/17 ∧ mul g e = g 0 • e + g 1 • S e ∧
    (mul g ((-8/3 : ℚ) • e + (-76/3 : ℚ) • S e)) 5 / 1032192 =
      908/867 * g 0 + 8/51 * g 1) ∧
  mul e e = e ∧ e 0 = 1 ∧ e 1 = 0 ∧ (68:ℚ) • S e = C ∧
  (∀ g h : Fin 6 → ℚ, mul g h 0 = g 0 * h 0 ∧
    mul g h 1 = g 0 * h 1 + g 1 * h 0)) ∧
  (let X : Polynomial ℚ := Polynomial.X
  let F := X^2*((8*X+1)*(16*X-1)*(8064*X^2+184*X+17))
  let t := AdjoinRoot.root F
  let l := algebraMap ℚ (AdjoinRoot F)
  let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  Function.Bijective E ∧ t^2*((8*t+1)*(16*t-1)*(8064*t^2+184*t+17))=0 ∧
  (∀ g h : Fin 6 → ℚ, E (mul g h) = E g * E h)) ∧
  (∀ (R : Type) [CommRing R] [Algebra ℚ R],
    let P := fun t : R => (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := fun t : R => 4320*t^2+72*t+9
    let H := fun t x y : R => -3*t*x+16*t-2*y+4
    let n := fun t x : R => Q t*x-16128*t^2-18+9*t*P t
    let f := fun t x y : R =>
      ![(x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1)),
        (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1)),
        4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)]
    let l := algebraMap ℚ R
    let E := fun (t : R) (g : Fin 6 → ℚ) => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
      l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
    (∀ t : R, t^2*P t=0 ↔ ∃! p : R × R,
      f t p.1 p.2=0 ∧ IsUnit (p.1-1) ∧ IsUnit (t-p.2) ∧ IsUnit (t*p.1-p.2)) ∧
    ∀ (t x y u w z : R),
    let J := E t (D 1)+E t (D 2)*u+E t (D 3)*u^2+E t (D 4)*u^3+E t (D 5)*u^4
    let B := E t (D 0)+u*J
    let q := Q t
    let l₁ := 15*t*(q*x+16128*t^2+18)+(-260*t-8)*q
    let l₂ := 6220800*t^3*x-9953280*t^3-90720*t^2*x+17280*t^2+9720*t*x+237600*t-405*x+6210
    let a := 60*q^2
    let M := !![2*t,1,1; 2*t*x^2,x,1; 2*y^2,y,t] *
      !![a,0,0; -30*t*q^2*(42-5*x),30*(-1620-9*l₁),30*t*l₁;
         -30*q^2*(-32*t*x+x-2),2*(-155520-9*l₂),2*(540+t*l₂)] *
      !![16-3*w,-3*t,-2; B,0,0; (4320*(t+u)+72)*w-16128*(t+u)+9*J,q,0]
    let d := (x-1)*(t*x-1)*(1-y)
    let r := (1-x)*(t-1)*(t-y)*(x*(x-1)*(t*x-1)*(t*x-y))*(y*(y-t)*(y-t*x)*(y-1))
    let V := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y)+x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
    (t-u)*B=t^2*P t-u^2*P u ∧
    (u=0 → 4*B= -(E t C)) ∧
    q*M.det= -432*a^3*(x-1)*(t-y)*(t*x-y)*B ∧
    (u^2*P u=0 → n u w=0 → H u w z=0 →
      M.mulVec ![t-u,x-w,y-z] = a • (f t x y-f u w z)) ∧
    (t^2*P t=0 → n t x=0 → H t x y=0 →
      IsUnit a ∧ IsUnit d ∧ IsUnit r ∧
      (∃ κ h : R, IsUnit κ ∧
        54*d*κ=q*x*y*(y-t)*(t-1)*(y-t*x) ∧
        -(d^2)*κ*M.det=8*r*a^3*B ∧
        2*(t-1)*(t-y)*(t*x-1)*(t*x-y)*h=V ∧
        2*h= -3*t*P t ∧ κ*(-h)=E t C ∧ (t^2=0 → 3*κ= -8-76*t) ∧
        (t^2=0 → 4*h=51*t*x ∧ (u^2=0 →
          x*y*(1-t)*(y-t*x)*B=d*κ*(51*(t+u)-366*t*u)))) ∧
      (t^2=0 → x=2+t ∧ y=2+5*t)))

/-- The six-point cyclic reversal chart, ordered path measurements and ramified face multiplier Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointReversalFrame : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R],
    let S : Fin 10 → Finset (Fin 4) :=
      ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
    let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
    let B := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    let N := fun C : Fin 10 → Fin 4 → R =>
      (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : Fin 10, B a b c →
         C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
    let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
    let J := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
      C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
    let E : Fin 5 → Fin 5 → Fin 10 :=
      ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
    let L : Fin 10 → Fin 5 := ![0,1,2,3,0,1,2,0,1,0]
    let H : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]
    let M := fun u : Fin 9 → R =>
      let a := u 0
      let b := u 1
      let c := u 2
      let d := u 3
      let e := u 4
      let f := u 5
      let g := u 6
      let h := u 7
      let i := u 8
      ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
        ![a,b*f*i,0,0], ![0,b*e,c*g,0], ![0,0,c*f*h,d],
        ![a*e,b*e*f*i,c*f*g*i,0], ![0,b*e*f*h,c*f*g*h,d*g],
        ![a*e*h,b*e*f*h*i,c*f*g*h*i,d*g*i]]
    let gap := fun u : Fin 9 → R => ∀ a : Fin 10, ∑ i : Fin 4, M u a i = 1
    let rev := fun C : Fin 10 → Fin 4 → R =>
      ![1-C 4 1,1-C 4 0*C 5 2,1-C 5 1*C 6 3,1-C 6 2,1-C 7 2,
        1-C 7 0*C 8 3,1-C 8 1,1-C 9 3,1-C 9 0]
    let edge := fun (w : Fin 5 → Fin 5) (i : Fin 4) => E (w i.castSucc) (w i.succ)
    let count := fun (w : Fin 5 → Fin 5) (e : Fin 9) =>
      ∑ i : Fin 4, if S (edge w i) ⊆ S e.castSucc then 1 else (0 : ℕ)
    let q := fun (u : Fin 9 → R) (w : Fin 5 → Fin 5) =>
      (∏ i : Fin 4, if w i.castSucc < w i.succ then (1:R) else -1) *
      ∏ e : Fin 9, u e ^ ((S e.castSucc).card - count w e)
    let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
    let label : Fin 3 → Fin 5 := ![1,3,4]
    let left := fun j : Fin 6 => ![(0:Fin 5),label (p j 0),label (p j 1),label (p j 2),2]
    let right := fun j : Fin 6 => ![(2:Fin 5),0,label (p j 0),label (p j 1),label (p j 2)]
    let red := fun (u : Fin 9 → R) (x : R) (w : Fin 5 → Fin 5) =>
      x*((∏ i : Fin 4, if w i.castSucc < w i.succ then (1:R) else -1) *
        ∏ e : Fin 9, u e ^ ((S e.castSucc).card - count w e - (if e=4 then 1 else 0)))
    let flips : Fin 9 → Fin 5 → Fin 5 := ![![1,0,2,3,4],![0,2,1,3,4],![0,1,3,2,4],![0,1,2,4,3],![2,1,0,3,4],![0,3,2,1,4],![0,1,4,3,2],![3,2,1,0,4],![0,4,3,2,1]]
    let paths : Fin 4 → List (Fin 5 → Fin 5) := ![
      [![0,1,2,3,4],![1,0,2,3,4],![1,2,0,3,4],![1,2,3,0,4],![1,2,3,4,0]],
      [![0,1,2,3,4],![0,2,1,3,4],![0,2,3,1,4],![0,2,3,4,1],![2,0,1,3,4],![2,0,3,1,4],![2,0,3,4,1],![2,3,0,1,4],![2,3,0,4,1],![2,3,4,0,1]],
      [![0,1,2,3,4],![0,1,3,2,4],![0,1,3,4,2],![0,3,1,2,4],![0,3,1,4,2],![0,3,4,1,2],![3,0,1,2,4],![3,0,1,4,2],![3,0,4,1,2],![3,4,0,1,2]],
      [![0,1,2,3,4],![0,1,2,4,3],![0,1,4,2,3],![0,4,1,2,3],![4,0,1,2,3]]]
    let cmp := fun (u : Fin 9 → R) (a : Fin 10) (j : Fin 4) =>
      ((paths j).map (fun w : Fin 5 → Fin 5 =>
        if (List.ofFn w).idxOf (L a) < (List.ofFn w).idxOf (H a) then q u w else 0)).sum
    let bc := fun (u : Fin 9 → R) (j : Fin 4) =>
      ∑ a : Fin 10, if j ∈ S a then s a * cmp u a j else 0
    let sol := fun u : Fin 9 → R => gap u ∧ bc u = 0
    let n := fun u : Fin 9 → R => 36*u 1-32-70*u 1*u 5*u 7+63*u 7
    let P := fun t : R => (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := fun t : R => 4320*t^2+72*t+9
    let tri := fun t x y : R =>
      t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ -3*t*x+16*t-2*y+4=0
    (∀ j : Fin 4, (paths j).Nodup ∧ ∀ w : Fin 5 → Fin 5,
      w ∈ paths j ↔ ∀ a b : Fin 5, a < b → w a < w b ∨ (w b ≤ j.castSucc ∧ j.castSucc < w a)) ∧
    (∀ (e : Fin 9) (j : Fin 5), flips e j =
      if L e.castSucc ≤ j ∧ j ≤ H e.castSucc then L e.castSucc + (H e.castSucc - j) else j) ∧
    (∀ C : Fin 10 → Fin 4 → R, N C ↔ gap (rev C) ∧ M (rev C) = C) ∧
    (∀ u : Fin 9 → R,
      (gap u ↔ N (M u)) ∧
      (gap u ↔ rev (M u) = u) ∧
      (∀ σ : Equiv.Perm (Fin 5),
        (∀ e : Fin 9, count σ e ≤ (S e.castSucc).card) ∧
        (Matrix.of (fun i : Fin 4 => M u (edge σ i))).det =
          (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * q u σ) ∧
      (∀ e : Fin 9, rev (M u) e = 1 - (-1:R)^(S e.castSucc).card * q u (flips e)) ∧
      (gap u →
        (∀ (a : Fin 10) (j : Fin 4), j ∈ S a → cmp u a j = M u a j) ∧
        bc u = θ (M u) ∧ θ (M u) 0+θ (M u) 1+u 4*n u = 0)) ∧
    (∀ (u : Fin 9 → R) (t x y : R), gap u → J (M u) t x y →
      (IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧ IsUnit (y-1) ∧
       IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y) →
      let z : Fin 3 → R := ![t,1,y]
      let v : Fin 3 → R := ![1,1,y]
      let w : Fin 3 → R := ![1-x,1-t*x,y-t*x]
      let d := (x-1)*(t*x-1)*(1-y)
      ∀ j : Fin 6,
        let m := (z (p j 0)-z (p j 1))*(z (p j 1)-z (p j 2))
        count (left j) 4 < (S 4).card ∧ q u (left j) = t*red u x (left j) ∧
        -(v (p j 0))*m*w (p j 2)*red u x (left j) = d*(if p j 1=0 then t else 1) ∧
        x*(-(v (p j 0)))*m*q u (right j) = d*(if p j 0=0 then 1 else t)) ∧
    (∀ t x y : R, tri t x y ↔ ∃! u : Fin 9 → R, sol u ∧ J (M u) t x y) ∧
    (∀ u : Fin 9 → R, sol u → ∃ t x y : R,
      let Ω := x*(u 0*u 1*u 2*u 3*u 5*u 6*u 7*u 8)
      let d := (x-1)*(t*x-1)*(1-y)
      J (M u) t x y ∧ tri t x y ∧
      (∀ t' x' y' : R, J (M u) t' x' y' → t'=t ∧ x'=x ∧ y'=y) ∧
      u 4 = t*x ∧ IsUnit Ω ∧ t*Ω = ∏ i : Fin 9, u i ∧
      Ω*(x*y*(1-t)*(y-t*x)) = d ∧ x*n u = 3*t*P t ∧
      (∃! k : R, 54*d*k=Q t*x*y*(y-t)*(t-1)*(y-t*x)) ∧
      ∀ k : R, 54*d*k=Q t*x*y*(y-t)*(t-1)*(y-t*x) →
        IsUnit k ∧ k*x*n u = -8*t*P t ∧
        54*Ω*k = -Q t*(y-t) ∧
        (t^2=0 → 16*Ω=2+t ∧ 3*Ω*k= -(1+10*t) ∧ 4*n u= -102*t))

/-- The regular six-point scattering chart and its signed face adjoint at a single triple cut Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointTripleAdjoint : Prop :=
  ∀ (K : Type) [Field K] (A B C D E F G P Q S U V W H : K),
    E+F+G+P+Q+S=2*(A+B+C+D) → U=E+F+G-(A+B+C) → V=E+P+Q-(A+B+D) →
    W=F+P+S-(A+C+D) → H=G+Q+S-(B+C+D) → A ≠ 0 →
    B ≠ 0 → C ≠ 0 → D ≠ 0 →
    E ≠ 0 → F ≠ 0 → G ≠ 0 →
    P ≠ 0 → Q ≠ 0 → S = 0 →
    U ≠ 0 → V ≠ 0 → W ≠ 0 →
    H ≠ 0 → A+B+C+D ≠ 0 → E-A-B ≠ 0 →
    F-A-C ≠ 0 → G-B-C ≠ 0 → P-A-D ≠ 0 →
    Q-B-D ≠ 0 → S-C-D ≠ 0 → U-A-B-C ≠ 0 →
    V-A-B-D ≠ 0 → W-A-C-D ≠ 0 → H-B-C-D ≠ 0 →
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let k := (B*H*d)/J
    (∀ (R : Type) [CommRing R] [Algebra K R] (x y z : R),
        (A • x+B • y+C • z+D • (1:R)=0 ∧
        E • (x*y)+F • (x*z)+G • (y*z)+P • x+Q • y+S • z=0 ∧
        U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0) ↔
        (z = -(C⁻¹ • (A • x+B • y+D • (1:R))) ∧
        y^2 = p • x^2+r • x+d • (1:R)+(q • x+s • (1:R))*y ∧
        x^3 = a • x^2+c • x+k • (1:R)+(t • x^2+b • x+e • (1:R))*y)) ∧
    (∀ (R : Type) [CommRing R] [Algebra K R] (x v z : R),
      let ι : K →+* R := algebraMap K R
      let y := x*v
      let L := (ι U*z+ι V)*x+ι H*z
      let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
      let h1 := ι A*x+ι B*y+ι C*z+ι D
      let h2 := ι E*(x*y)+ι F*(x*z)+ι G*(y*z)+ι P*x+ι Q*y+ι S*z
      let h3 := L*v+ι W*z
      let d1 := (1-v)*(x-z)*(x-1)
      let d2 := v*(v-1)*(y-z)*(y-1)
      let d3 := z*(z-x)*(z-y)*(z-1)
      let F1 := -ι H-(ι E-ι A-ι B)*Ring.inverse (1-v)-
        x*((ι F-ι A-ι C)*Ring.inverse (x-z)+(ι P-ι A-ι D)*Ring.inverse (x-1))
      let F2 := -(ι W*Ring.inverse v)-(ι E-ι A-ι B)*Ring.inverse (v-1)-
        x*((ι G-ι B-ι C)*Ring.inverse (y-z)+(ι Q-ι B-ι D)*Ring.inverse (y-1))
      let F3 := -(ι V*Ring.inverse z)-(ι F-ι A-ι C)*Ring.inverse (z-x)-
        (ι G-ι B-ι C)*Ring.inverse (z-y)-(ι S-ι C-ι D)*Ring.inverse (z-1)
      let det := x*((-v)*x+z)+(x*v^2*x-z^2)+(v*z^2-x*v^2*z)
      IsUnit Z →
        d1*F1=x*h1-h2+h3 ∧ d2*F2=x*v^2*h1-v*h2+h3 ∧
        d3*F3=z^2*h1-z*h2+x*h3 ∧ Z*det=d1*d2*d3 ∧
        ((F1=0 ∧ F2=0 ∧ F3=0) ↔
          (h1=0 ∧ h2=0 ∧ h3=0 ∧ IsUnit L ∧ v= -(ι W*z*Ring.inverse L)))) ∧
      let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
      let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
      let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
      let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
      let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
      let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
      let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
      let T : Type := Polynomial (Polynomial K) ⧸ I
      let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
      let y : T := Ideal.Quotient.mk I Polynomial.X
      let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
      let ι : K →+* T := algebraMap K T
      let L := (ι U*z+ι V)*x+ι H*z
      let v := -(ι W*z*Ring.inverse L)
      let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
      let R := (1-v)*(y-z)*(z-1)
      let N := -((ι F-ι A-ι C)*Ring.inverse (x-z) +
        (ι P-ι A-ι D)*Ring.inverse (x-1) +
        v*((ι G-ι B-ι C)*Ring.inverse (y-z)+(ι Q-ι B-ι D)*Ring.inverse (y-1)))
      let σ := (1/H+1/(E-A-B))*(1/D+1/(S-C-D))
      IsUnit L ∧ y = x*v ∧ IsUnit Z ∧ IsUnit R ∧
      ι A*x+ι B*y+ι C*z+ι D = 0 ∧
      ι E*(x*y)+ι F*(x*z)+ι G*(y*z)+ι P*x+ι Q*y+ι S*z = 0 ∧
      (ι U*z+ι V)*x*v+ι W*z+ι H*z*v = 0 ∧
      x*N = 0 ∧ z*N = -(ι E*y+ι F*z+ι P+v*(ι G*z+ι Q)) ∧
      ∃ (φ : T →ₐ[K] K) (top : T →ₗ[K] K),
        φ x = 0 ∧ φ y = 0 ∧ φ z = -D/C ∧ φ v = -W/H ∧
        (∀ h : T, φ h = 0 ↔ ∃ j : T, h = x*j) ∧
        (∀ l m : Polynomial K, l.natDegree ≤ 2 → m.natDegree ≤ 2 →
          top (Ideal.Quotient.mk I (Polynomial.C l + Polynomial.C m * Polynomial.X)) = m.coeff 2) ∧
        let ρ := fun h : T => top (Z * Ring.inverse R ^ 2 * h) / (A*E*U)
        (∀ h : T, (∀ j : T, ρ (h*j) = 0) → h = 0) ∧
        σ ≠ 0 ∧ N ≠ 0 ∧
        (∀ h : T, x*h = 0 ↔ ∃ a : K, h = a • N) ∧
        (∀ h j : T, ρ (N*(h*j)) = σ * φ h * φ j) ∧
        (N^2 = 0 ↔ φ N = 0)

/-- The extra infinitesimal marking in the mixed kernel test and two exact repairs Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedKernelRecognition : Prop :=
  let V := Fin 6 → ℚ
  let S := fun v : V =>
    ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
      v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
  let read := fun u v : V => (u 0 • v + u 1 • S v + u 2 • S (S v) +
    u 3 • S (S (S v)) + u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))) 5 / 1032192
  let p : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
  let l : Fin 3 → ℚ := ![1,4,7/2]
  let r : Fin 3 → ℚ := ![1,4,9/2]
  let w : Fin 3 → ℚ := ![-1,2,-4]
  let a := fun i => (1/2:ℚ)*w i*l i*r i
  let s := fun j u v => if pos j u < pos j v then w u*w v*(l u-l v)*(r u-r v) else 0
  let K := fun (i j : Fin 6) =>
    -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
    (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))
  ∃ q : Fin 6 → V,
    let col := fun i : Fin 6 => ∑ j : Fin 6, K j i • q j
    ∀ (R : Type) [CommRing R] [Algebra ℚ R] (t x y : R),
    let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := 4320*t^2+72*t+9
    let H := -3*t*x+16*t-2*y+4
    let X := Q*x=16128*t^2+18-9*t*P
    let d := (x-1)*(t*x-1)*(1-y)
    let f := algebraMap ℚ R
    let E := fun g : V => f (g 0)+f (g 1)*t+f (g 2)*t^2+f (g 3)*t^3+f (g 4)*t^4+f (g 5)*t^5
    let Z : Fin 3 → R := ![t,1,y]
    let A : Fin 3 → R := ![1,1,y]
    let path := fun i : Fin 6 =>
      let D := x*(-(A (p i 0)))*(Z (p i 0)-Z (p i 1))*(Z (p i 1)-Z (p i 2))
      IsUnit D ∧ D*E (q i)=d*(if p i 0=0 then 1 else t)
    let rows := fun z : Fin 6 → R =>
      54*(y-1)*z 0=Q*x*y*(y-t) ∧
      54*(t*x-1)*(y-1)*z 1= -(Q*x*y)*(t-1)*(y-t*x) ∧
      54*z 2= -t*(Q*x*y) ∧
      54*(x-1)*(y-1)*z 3= -(Q*x*y)*(t-1)*(y-t*x) ∧
      54*(t*x-1)*z 4=t*(Q*x)*(y-t*x) ∧
      54*(x-1)*(y-1)*z 5= -(Q*x*y-t*(Q*x))*(y-t*x)
    let k : V := ![-8/3,-76/3,-69491/58,82696/87,2414912/87,-946176/29]
    let load := fun a : R => 54*d*a=Q*x*y*(y-t)*(t-1)*(y-t*x)
    (t^2*P=0 → X → H=0 → IsUnit (E k) ∧ load (E k) ∧ ∀ i : Fin 6, path i) ∧
    (IsUnit x → IsUnit y → IsUnit (x-1) → IsUnit (y-1) → IsUnit (t-1) →
      IsUnit (t-y) → IsUnit (t*x-1) → IsUnit (t*x-y) →
      (∃! z : Fin 6 → R, rows z) ∧
      ∀ z : Fin 6 → R, rows z →
        let L := fun g : V => ∑ i : Fin 6, z i*f (read (col i) g)
        let test := L ![1,0,0,0,0,0]=1 ∧ ∀ g : V, L (S g)=t*L g
        (test ↔ t^2*P=0 ∧ X ∧ t*H=0 ∧ H^2=0) ∧
        (test → ∀ g : V, L g=E g) ∧
        (test → ∀ i : Fin 6, path i ↔ i ≠ 1 ∨ H=0) ∧
        ((test ∧ path 1) ↔ t^2*P=0 ∧ X ∧ H=0) ∧
        ((IsUnit (L ![1,0,0,0,0,0]) ∧ (∀ g : V, L (S g)=t*L g) ∧ load (L k)) ↔
          t^2*P=0 ∧ X ∧ H=0))

/-- Conserving spinors determine the six-point angle marking and both directed path normalizations Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointSpinorChart : Prop :=
  ∀ (R : Type) [CommRing R] (a b c d : Fin 6 → R),
    (∑ i, a i*c i)=0 → (∑ i, a i*d i)=0 → (∑ i, b i*c i)=0 → (∑ i, b i*d i)=0 →
    let e := fun i j => a i*b j-a j*b i
    let s := fun i j => e i j*(c i*d j-c j*d i)
    let τ := fun i j k => s i j+s i k+s j k
    (∀ i j, i<j → IsUnit (s i j)) → (∀ i j, i<j → j<5 → IsUnit (τ i j 5)) →
    let D := fun i => e i 5
    let L := D 0*D 4*Ring.inverse (e 4 0)
    let Z := fun i => L*e i 0*Ring.inverse (D i*D 0)
    let N := L^4*Ring.inverse ((D 0*D 1*D 2*D 3*D 4)^2)
    let i : Fin 6 → Fin 6 := ![1,1,2,2,3,3]
    let j : Fin 6 → Fin 6 := ![2,3,1,3,1,2]
    let k : Fin 6 → Fin 6 := ![3,2,3,1,2,1]
    let B := fun l => e 0 (i l)*e (i l) (j l)*e (j l) (k l)*e (k l) 4*e 4 5*e 5 0
    let C := fun l => e 0 (i l)*e (i l) (j l)*e (j l) (k l)*e (k l) 5*e 5 4*e 4 0
    (∀ i j, s i j=s j i) ∧ (∀ i, s i i=0) ∧ (∀ i, ∑ j, s i j=0) ∧
    (∀ i j k, i<j → j<k → IsUnit (τ i j k)) ∧
    (∀ i j, s i j=(a i*c i+a j*c j)*(b i*d i+b j*d j)-(a i*d i+a j*d j)*(b i*c i+b j*c j)) ∧
    (∀ i j k, τ i j k=(a i*c i+a j*c j+a k*c k)*(b i*d i+b j*d j+b k*d k)-
      (a i*d i+a j*d j+a k*d k)*(b i*c i+b j*c j+b k*c k)) ∧
    (∀ i j, i≠j → IsUnit (e i j)) ∧ IsUnit N ∧ Z 0=0 ∧ Z 4=1 ∧
    (∀ i j, i<5 → j<5 → (Z i-Z j)*(D i*D j)=L*e i j) ∧
    (s 1 5*Z 1+s 2 5*Z 2+s 3 5*Z 3+s 4 5=0 ∧
     τ 1 2 5*(Z 1*Z 2)+τ 1 3 5*(Z 1*Z 3)+τ 2 3 5*(Z 2*Z 3)+τ 1 4 5*Z 1+τ 2 4 5*Z 2+τ 3 4 5*Z 3=0 ∧
     s 0 4*(Z 1*Z 2*Z 3)+s 0 3*(Z 1*Z 2)+s 0 2*(Z 1*Z 3)+s 0 1*(Z 2*Z 3)=0) ∧
    (∀ l, N*B l=Z (i l)*(Z (i l)-Z (j l))*(Z (j l)-Z (k l))*(Z (k l)-1) ∧
          N*C l=Z (i l)*(Z (i l)-Z (j l))*(Z (j l)-Z (k l)))

/-- From physical six-gluon MHV readings to the marked gravity product and its precise square-zero criterion Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointMHVProduct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a₀ b₀ c₀ d₀ : Fin 6 → K),
    (∑ i, a₀ i*c₀ i)=0 → (∑ i, a₀ i*d₀ i)=0 → (∑ i, b₀ i*c₀ i)=0 → (∑ i, b₀ i*d₀ i)=0 →
    let E₀ := fun i j => a₀ i*b₀ j-a₀ j*b₀ i
    let σ := fun i j => E₀ i j*(c₀ i*d₀ j-c₀ j*d₀ i)
    let τ := fun i j k => σ i j+σ i k+σ j k
    (∀ i j, i<j → IsUnit (σ i j)) → (∀ i j, i<j → j<5 → IsUnit (τ i j 5)) →
    let D₀ := fun i => E₀ i 5
    let L₀ := D₀ 0*D₀ 4*Ring.inverse (E₀ 4 0)
    let w := fun i => L₀*E₀ i 0*Ring.inverse (D₀ i*D₀ 0)
    let N := L₀^4*Ring.inverse ((D₀ 0*D₀ 1*D₀ 2*D₀ 3*D₀ 4)^2)
    let i : Fin 6 → Fin 6 := ![1,1,2,2,3,3]
    let j : Fin 6 → Fin 6 := ![2,3,1,3,1,2]
    let k : Fin 6 → Fin 6 := ![3,2,3,1,2,1]
    let δB := fun l => E₀ 0 (i l)*E₀ (i l) (j l)*E₀ (j l) (k l)*E₀ (k l) 4*E₀ 4 5*E₀ 5 0
    let δC := fun l => E₀ 0 (i l)*E₀ (i l) (j l)*E₀ (j l) (k l)*E₀ (k l) 5*E₀ 5 4*E₀ 4 0
    let A := σ 1 5
    let B := σ 2 5
    let C := σ 3 5
    let D := σ 4 5
    let E := σ 1 2 + σ 1 5 + σ 2 5
    let F := σ 1 3 + σ 1 5 + σ 3 5
    let G := σ 2 3 + σ 2 5 + σ 3 5
    let P := σ 1 4 + σ 1 5 + σ 4 5
    let Q := σ 2 4 + σ 2 5 + σ 4 5
    let S := σ 3 4 + σ 3 5 + σ 4 5
    let U := σ 0 4
    let V := σ 0 3
    let W := σ 0 2
    let H := σ 0 1
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let Δ := ((w 1)^2+w 1*w 1+(w 1)^2-a*(w 1+w 1)-c-(t*(w 1+w 1)+b)*w 2) *
      (w 2+w 2-q*w 1-s)-(t*(w 1)^2+b*w 1+e)*(p*(w 1+w 1)+q*w 2+r)
    let Ω := (A*B*U*F/C)*Δ/(w 1*w 2*w 3*(w 1-w 2)*(w 1-w 3)*(w 2-w 3)*((w 1-1)*(w 2-1)*(w 3-1)))
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (x y z : T) (nf : (Fin 6 → K) ≃ₗ[K] T) (φ : T →ₐ[K] K),
      let Z := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
      let path : Fin 6 → T := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
      let endpt : Fin 6 → T := ![z-1,y-1,z-1,x-1,y-1,x-1]
      let PB := fun i : Fin 6 => Ring.inverse (path i * endpt i)
      let PC := fun i : Fin 6 => Ring.inverse (path i)
      let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
      let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
        if rank i l < rank i h ∧ rank j l < rank j h then w else 0
      let M := fun j i : Fin 6 =>
        -((H + pre i j 1 0 (σ 1 2) + pre i j 2 0 (σ 1 3)) *
          (W + pre i j 0 1 (σ 1 2) + pre i j 2 1 (σ 2 3)) *
          (V + pre i j 0 2 (σ 1 3) + pre i j 1 2 (σ 2 3)))
      (∀ (R : Type) [CommRing R] [Algebra K R] (X Y Z' : R),
        (A • X+B • Y+C • Z'+D • (1:R)=0 ∧
         E • (X*Y)+F • (X*Z')+G • (Y*Z')+P • X+Q • Y+S • Z'=0 ∧
         U • (X*Y*Z')+V • (X*Y)+W • (X*Z')+H • (Y*Z')=0) ↔
        ∃! φ : T →ₐ[K] R, φ x = X ∧ φ y = Y ∧ φ z = Z') ∧
      φ x=w 1 ∧ φ y=w 2 ∧ φ z=w 3 ∧
        (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
          (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) ∧
        let ρ := fun g : T => nf.symm (Z*g) 5 / (A*E*U)
        let L := fun g : T => fun j : Fin 6 => ρ (PB j*g)
        let R := fun g : T => fun j : Fin 6 => ρ (PC j*g)
        let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
        let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
        let m := fun u : K => fun j => u / δB j
        let n := fun u : K => fun j => u / δC j
        let G := fun u : K => GB (m u)
        (∀ u : K, G u=GC (n u) ∧ L (G u)=m u ∧ R (G u)=n u ∧ φ (G u)=u*N*Ω ∧
          (∀ h : T, ρ (h*G u)=u*N*φ h ∧ h*G u=φ h • G u) ∧
          (u≠0 → G u≠0 ∧ (∀ h : T, h*G u=0 ↔ φ h=0))) ∧
        (∀ u v : K, G u * GC (n v)=(u*N*Ω) • G v ∧
          ρ (G u * GC (n v))=(u*N)*(v*N)*Ω ∧
          ρ (G u * GC (n v))=∑ j : Fin 6, ∑ k : Fin 6, M k j * m u j * n v k) ∧
        (∀ r s : Fin 6, r≠s → (G ((E₀ r s)^4)^2=0 ↔ Δ=0))

/-- The homogeneous cross-ratio cover and Gaudin plane of the ramified six-point scattering scheme Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointGaudinCover : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R],
    let S : Fin 10 → Finset (Fin 4) :=
      ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
    let l : Fin 4 → Fin 10 := ![0,1,2,3]
    let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
    let B := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    let N := fun C : Fin 10 → Fin 4 → R =>
      (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : Fin 10, B a b c →
         C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
    let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
    let f1 := fun t x y : R => (x-2)*(t-1)*(t-y)+t*(1-x)*(-36*(t-y)+70*(t-1))
    let f2 := fun t x y : R => (x-2)*(t*x-1)*(t*x-y)+t*(x-1)*x*(8*(t*x-y)-15*(t*x-1))
    let f4 := fun t x y : R => 4*y*(y-t)*(y-t*x)-63*(y-t)*(y-t*x)*(y-1)+70*y*(y-t*x)*(y-1)-15*y*(y-t)*(y-1)
    let Z := fun t x y : R => f1 t x y=0 ∧ f2 t x y=0 ∧ f4 t x y=0 ∧
      IsUnit (x-1) ∧ IsUnit (t-y) ∧ IsUnit (t*x-y)
    let E : Fin 5 → Fin 5 → Fin 10 :=
      ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
    let D := Fin 5 → Fin 5 → Fin 5 → R
    let tri := fun a b c : Fin 5 => a ≠ b ∧ a ≠ c ∧ b ≠ c
    let good := fun d : D =>
      (∀ a b c : Fin 5, tri a b c →
        d b a c = -d a b c ∧ d a c b = d a b c+d b c a ∧
        ∃ u v : R, u*d a b c+v*d a c b=1) ∧
      (∀ a b c j : Fin 5, tri a b c → a ≠ j → b ≠ j → c ≠ j →
        d a c b*d a j c*d a b j = d a b c*d a c j*d a j b)
    let e := Pi.basisFun R (Fin 10)
    let W := fun d : D => Submodule.span R {v : Fin 10 → R | ∃ a b c : Fin 5,
      a<b ∧ b<c ∧ v=d a c b • e (E a c) - d a b c • e (E a b) - d b c a • e (E b c)}
    let fit := fun (d : D) (C : Fin 10 → Fin 4 → R) =>
      ∀ a b c : Fin 5, a<b → b<c → d a c b*(∑ i ∈ S (E a b), C (E a c) i)=d a b c
    let same := fun d f : D => ∀ a b c : Fin 5, a<b → b<c →
      ∃ u : R, IsUnit u ∧ d a b c = u*f a b c ∧ d a c b = u*f a c b
    let can := fun (t x y : R) (a b c : Fin 5) =>
      let p : Fin 5 → R := ![0,1,x,0,0]
      let z : Fin 5 → R := ![0,t,t*x,1,y]
      if a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 then p b-p a else z b-z a
    let face := fun d : D => Ideal.span {r : R | ∃ a b c : Fin 5,
      a < b ∧ b ≤ 2 ∧ 2 < c ∧ r=d a b c}
    let cross := fun X Y : D =>
      (∀ a b c : Fin 5, tri a b c →
        (∃ u v : R, u*X a b c+v*Y a b c=1) ∧
        X a c b * X a b c = Y a c b * Y a b c ∧
        X b a c * Y a b c = Y a b c * Y b a c-X a b c * Y b a c) ∧
      (∀ a b c j : Fin 5, tri a b c → a ≠ j → b ≠ j → c ≠ j →
        X a b c * X a c j * Y a b j = Y a b c * Y a c j * X a b j)
    (∀ X Y : D, cross X Y → ∃ d : D, good d ∧
      (∀ a b c : Fin 5, a<b → b<c → d a c b=X a b c ∧ d a b c=Y a b c) ∧
      (∀ a b c : Fin 5, tri a b c → ∃ u : R, IsUnit u ∧ X a b c=u*d a c b ∧ Y a b c=u*d a b c) ∧
      W d = Submodule.span R {v : Fin 10 → R | ∃ a b c : Fin 5, a<b ∧ b<c ∧
        v=X a b c • e (E a c) - Y a b c • e (E a b) - (X a b c-Y a b c) • e (E b c)}) ∧
    (∀ d : D, good d → cross (fun a b c : Fin 5 => d a c b) d) ∧
    (∀ t x y : R, Z t x y → good (can t x y) ∧ s ∈ W (can t x y)) ∧
    (∀ C : Fin 10 → Fin 4 → R, N C → θ C=0 → ∃ d : D, good d ∧ s ∈ W d ∧ fit d C) ∧
    (∀ d : D, good d → ∀ (K : Type) [Field K] (f : R →+* K),
      ∃ r : Fin 4 → Fin 10,
        (∀ i : Fin 4, ∃ j : Fin 5, i.castSucc < j ∧ r i = E i.castSucc j) ∧
        ∀ v : Fin 10 → K, (∀ a b c : Fin 5, a<b → b<c →
          f (d a c b)*v (E a c)=f (d a b c)*v (E a b)+f (d b c a)*v (E b c)) →
          (∀ i : Fin 4, v (r i)=0) → v=0) ∧
    ∀ d : D, good d →
      (s ∈ W d ↔ ∀ (T : Type) [CommRing T] (f : R →+* T) (v : Fin 10 → T),
        (∀ a b c : Fin 5, a<b → b<c →
          f (d a c b)*v (E a c)=f (d a b c)*v (E a b)+f (d b c a)*v (E b c)) →
        ∑ a : Fin 10, f (s a)*v a = 0) ∧
      (s ∈ W d ↔ ∃ t x y : R, Z t x y ∧ same d (can t x y)) ∧
      (s ∈ W d →
        (∀ a b c : Fin 5, a<b → b<c → IsUnit (d a c b)) ∧
        (∃! C : Fin 10 → Fin 4 → R, N C ∧ fit d C ∧ θ C=0) ∧
        (∀ C : Fin 10 → Fin 4 → R, N C → fit d C →
          (∀ z : Fin 10 → R, z ∈ W d ↔ ∀ i : Fin 4, ∑ a : Fin 10, z a*C a i = 0) ∧
          (∀ (T : Type) [CommRing T] (f : R →+* T) (v : Fin 10 → T),
            (∀ a b c : Fin 5, a<b → b<c →
              f (d a c b)*v (E a c)=f (d a b c)*v (E a b)+f (d b c a)*v (E b c)) ↔
            ∀ a : Fin 10, v a = ∑ i : Fin 4, f (C a i)*v (l i)) ∧
          ∀ d' : D, good d' → s ∈ W d' → fit d' C → same d d')) ∧
      ∀ t x y : R, same d (can t x y) →
        (∀ t' x' y' : R, same d (can t' x' y') → t'=t ∧ x'=x ∧ y'=y) ∧
        face d = Ideal.span {t} ∧
        d 0 1 2*x=d 0 2 1 ∧ t*d 0 3 1=d 0 1 3 ∧ d 0 3 4*y=d 0 4 3 ∧
        IsUnit (d 0 1 2) ∧ IsUnit (d 0 3 1) ∧ IsUnit (d 0 3 4)

/-- The regularized parent Pfaffian on all six dimensions of the ramified scattering algebra Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedParentPfaffian : Prop :=
  let l : ℕ → ℚ := fun i => [0,1,2,4,7/2,3].getD i 0
  let r : ℕ → ℚ := fun i => [0,1,2,4,9/2,5].getD i 0
  let k : ℕ → ℚ := fun i => [1/2,-1,1/2,2,-4,2].getD i 0
  let p := fun i => ((l i,(1:ℚ)),k i*r i,k i)
  let e := fun i => if i=0 ∨ i=1 ∨ i=3 then
      ((p i).1,-1/(k i*(r i+1)),1/(k i*(r i+1)))
    else ((1/(1+l i),-1/(1+l i)),(p i).2)
  let det := fun a b : ℚ × ℚ => a.1*b.2-a.2*b.1
  let ip := fun a b : (ℚ × ℚ) × ℚ × ℚ => det a.1 b.1*det a.2 b.2
  let F := List.range 5
  let inner := fun i : ℕ => i != 0 && i < 6
  let sectionAt := fun (u v : ℚ) (t x y h : ℚ × ℚ) =>
    let one : ℚ × ℚ := (1,0)
    let m := fun a b : ℚ × ℚ =>
      (a.1*b.1+u*a.2*b.2,a.1*b.2+a.2*b.1+v*a.2*b.2)
    let mul := fun c : ℚ => fun a : ℚ × ℚ => (c*a.1,c*a.2)
    let norm := fun a : ℚ × ℚ => a.1*(a.1+v*a.2)-u*a.2^2
    let inv := fun a : ℚ × ℚ => ((a.1+v*a.2)/norm a,-a.2/norm a)
    let z := fun i : ℕ => [0,t,m t x,one,y].getD i 0
    let w := fun i : ℕ => [0,one,x].getD i 0
    let gap := fun i j => if i<3 ∧ j<3 then w i-w j else z i-z j
    let K := fun i j : ℕ =>
      let a := i/2
      let b := j/2
      let term := fun (c : ℚ) d f =>
        let q := mul c (inv (gap d f))
        if inner i && inner j && !(d<3 && f<3) then m t q else q
      if i=0 then
        if j%2=1 then (ip (e 5) (e b),0)
        else (((F.drop b).map fun f => ip (e 5) (p f)).sum,0)
      else if i%2=1 then
        if j%2=1 then term (ip (e a) (e b)) a b
        else ((F.drop b).map fun f => term (ip (e a) (p f)) a f).sum
      else if j%2=1 then
        ((F.take a).map fun d => term (ip (e b) (p d)) b d).sum
      else
        ((F.take a).flatMap fun d =>
          (F.drop b).map fun f => term (-ip (p d) (p f)) d f).sum
    let pf := Nat.rec (motive := fun _ => List ℕ → ℚ × ℚ) (fun _ => one)
      (fun _ prev L =>
        let i := L.headD 0
        let R := L.drop 1
        let even := (L.filter inner).length%2 == 0
        (R.zipIdx.map fun (j,s) =>
          let a := K i j
          let b := if even && inner i != inner j then m h a else a
          let c := m b (prev (R.eraseIdx s))
          if s%2=0 then c else -c).sum) 5
    let d := m (x-one) (m (m t x-one) (one-y))
    let P := m (m (mul 8 t+one) (mul 16 t-one)) (mul 8064 (m t t)+mul 184 t+(17,0))
    let Q := mul 4320 (m t t)+mul 72 t+(9,0)
    let ok := (F.all fun i => F.all fun j => i == j || norm (gap i j) != 0) &&
      norm Q != 0 && m (m t t) P == 0 &&
      m Q x == mul 16128 (m t t)+(18,0)-mul 9 (m t P) &&
      mul 2 y == (4,0)+mul 16 t-mul 3 (m t x)
    (ok,mul (1/2) (m d (pf (List.range 10))))
  let T : ℚ × ℚ := (0,1)
  let A := sectionAt 0 0 T (2,1) (2,5) T
  let B := sectionAt 0 0 (-1/8,0) (4,0) (7/4,0) (-1/8,0)
  let C := sectionAt 0 0 (1/16,0) (8/3,0) (9/4,0) (1/16,0)
  let D := sectionAt (-17/8064) (-184/8064) T (44/5,-1344/5) (23/20,-72/5) T
  let ev := fun (u v : ℚ) (z : ℚ × ℚ) (g : Fin 6 → ℚ) =>
    let step := fun i => fun a : ℚ × ℚ =>
      (g i+z.1*a.1+u*z.2*a.2,z.1*a.2+z.2*a.1+v*z.2*a.2)
    step 0 (step 1 (step 2 (step 3 (step 4 (g 5,0)))))
  ((List.range 6).all fun i => (1+l i)*(r i+1)*k i != 0) = true ∧
  A=(true,1/2,-9) ∧ B=(true,0,0) ∧ C=(true,0,0) ∧
  D=(true,-255796/341145,-2121408/341145) ∧
  sectionAt 0 0 T (2,1) (2,5) 0=(true,1/2,31/16) ∧
  ∀ g : Fin 6 → ℚ,
    (ev 0 0 T g=A.2 ∧ ev 0 0 (-1/8,0) g=B.2 ∧ ev 0 0 (1/16,0) g=C.2 ∧
      ev (-17/8064) (-184/8064) T g=D.2) ↔
    g = ![1/2,-9,5554317584/15351525,-21728141888/3070305,
      -189443319808/15351525,144423927808/243675]

/-- The brief's physical six-point hidden channel from directed gluon sums through the localized gravity residue Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointPhysicalBenchmark : Prop :=
  let ab : Fin 6 → ℚ × ℚ := ![(1,2),(3,-1),(2,5),(1,-4),(4,3),(2,-3)]
  let bb : Fin 6 → ℚ × ℚ := ![(1,5),(13/17,-12/17),(23/17,-50/17),(-2,3),(-22/9,16/9),(26/9,-32/9)]
  let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
    [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
  let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
  let cuts := fun w : List (Fin 6) =>
    ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
      (uv.1.filter neg).length == 1
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let extra : List (List (Fin 6)) := [[0,3,1,2,4,5],[0,1,3,2,4,5],[0,4,1,2,3,5],[0,1,4,2,3,5],
    [0,1,2,3,4,5],[0,1,2,4,3,5],[0,1,3,4,5,2],[0,1,4,3,5,2]]
  let prod := fun x y : ℚ × ℚ => (x.1*y.1,x.1*y.2+x.2*y.1)
  let div := fun x y : ℚ × ℚ => (x.1/y.1,(x.2*y.1-x.1*y.2)/y.1^2)
  let t : ℚ × ℚ := (0,1)
  let wedge := fun x y : (ℚ × ℚ) × ℚ × ℚ =>
    (det x.1 y.1,det x.2 y.1+det x.1 y.2)
  let sample := fun (a b : Fin 6 → ℚ × ℚ) (phase slope : ℚ) (η : ℚ × ℚ) =>
    let w : ℚ × ℚ := ((a 0).1/slope,(a 0).2/slope)
    let angle := fun i => (a i,if i=3 then -w else 0)
    let col := fun (I : List (Fin 6)) (e : ℚ × ℚ) =>
      let h := fun i => (b i).1*e.1+(b i).2*e.2
      let r : ℚ := (if I.contains 0 then 1 else 0)-(if I.contains 3 then 1 else 0)
      ((I.map fun i => ((a i).1*h i,(a i).2*h i)).sum,(r*h 3*w.1,r*h 3*w.2))
    let mass := fun I => wedge (col I (1,0)) (col I (0,1))
    let row := fun (pole : Bool) (W : List (Fin 6)) =>
      let parts := (cuts W).map fun uv =>
        let I := uv.1
        let J := uv.2
        let e := col I η
        let cyc := fun L : List (Fin 6) =>
          let z := L.map angle
          (List.zipWith wedge (e::z) (z++[e])).foldl prod (1,0)
        let g := prod (wedge (angle ((I.filter neg).getD 0 0)) e)
          (wedge (angle ((J.filter neg).getD 0 0)) (angle ((J.filter neg).getD 1 0)))
        let n := prod (prod g g) (prod g g)
        let s := mass I
        let d := prod (cyc I) (cyc J)
        if s.1 = 0 then (pole && s == t && d.1 != 0,true,div n d)
        else (d.1 != 0,false,div (if pole then prod t n else n) (prod s d))
      (parts.all Prod.fst && (parts.filter fun h => h.2.1).length == (if pole then 1 else 0),
        prod (phase,0) (parts.map fun h => h.2.2).sum)
    let Z := ((words ++ extra.take 4).map (row false)) ++ (extra.drop 4).map (row true)
    let X := fun i : ℕ => (Z.getD i (false,0)).2
    let s := fun i j => mass [i,j]
    let a0 := s 0 2
    let b0 := s 1 2
    let c0 := s 3 5
    let d0 := s 3 4
    let f0 := s 4 5
    let L := s 0 3
    let M := s 0 4
    let N := s 1 3
    let O := s 1 4
    let H := s 2 3
    let K := s 2 4
    let ok := Z.all Prod.fst && slope != 0 &&
      mass [0,1,2] == t && mass [3,4,5] == t && mass [0,1,2,3,4,5] == (0,0) &&
      s 0 1+a0+b0 == t && c0+d0+f0 == t &&
      prod f0 (X 6) == prod M (X 5)+prod (M+d0) (X 3)+prod (M+d0+O) (X 2) &&
      prod f0 (X 7) == prod M (X 4)+prod (M+O) (X 1)+prod (M+O+d0) (X 0) &&
      prod c0 (X 8) == prod L (X 3)+prod (L+d0) (X 5)+prod (L+d0+N) (X 4) &&
      prod c0 (X 9) == prod L (X 2)+prod (L+N) (X 0)+prod (L+N+d0) (X 1) &&
      prod (d0+c0) (X 10)+prod c0 (X 11) == prod t (prod L (X 6)+prod (L+N) (X 7)) &&
      prod f0 (X 10)+prod (d0+f0) (X 11) == prod t (prod M (X 8)+prod (M+O) (X 9)) &&
      prod a0 (X 12) == prod b0 (X 10)+prod t (prod (b0+H) (X 7)+prod (b0+H+K) (X 0)) &&
      prod a0 (X 13) == prod b0 (X 11)+prod t (prod (b0+K) (X 9)+prod (b0+K+H) (X 1))
    (ok,Z.map Prod.snd)
  let X := sample ab bb 1 8 (2,13)
  let Y := sample ab bb 1 8 (5,19)
  let head := fun L : List (ℚ × ℚ) => fun i : Fin 6 =>
    ((L.take 6).map Prod.fst).getD i.val 0
  let tail := fun i : ℕ => (X.2.drop 10).getD i (0,0)
  let U := head X.2
  let V := head Y.2
  let δ := fun i => -(det (ab 0) (ab i)*det (bb 3) (bb i))/8
  let pair := fun i j => 2*(det (ab i) (ab j)*det (bb i) (bb j)/2)
  let a : ℚ := -165/17
  let b : ℚ := -22
  let c : ℚ := -70/9
  let d : ℚ := 646/9
  let e : ℚ := 539/17
  let f : ℚ := -64
  let l : ℚ := -78
  let m : ℚ := -70
  let n : ℚ := -165/17
  let o : ℚ := -728/153
  let h : ℚ := 403/17
  let k : ℚ := 3416/51
  let x := -a/e
  let y := -c/f
  let H := -n-o/y-x*h-x*k/y
  let Jx := -a/x^2-b/(x-1)^2
  let Jy := -c/y^2-d/(y-1)^2
  let J := Jx*Jy
  let p := 1/((1-x)*(1-y))
  let F := fun (B : Fin 6 → ℚ) =>
    l*((m*B 5+(m+d)*B 3+(m+d+o)*B 2)/f) +
    (l+n)*((m*B 4+(m+o)*B 1+(m+o+d)*B 0)/f)
  let D := fun (B : Fin 6 → ℚ) =>
    m*((l*B 3+(l+d)*B 5+(l+d+n)*B 4)/c) +
    (m+o)*((l*B 2+(l+n)*B 0+(l+n+d)*B 1)/c)
  let weak := fun P Q M N Z : ℚ =>
    (d+c)*P+c*Q=0 ∧ f*P+(d+f)*Q=0 ∧ a*M=b*P ∧ a*N=b*Q ∧ p*Z=J*P
  let jet := fun (B : Fin 6 → ℚ) (dc dd df P Q u v : ℚ) =>
    (d+c)*u+c*v+(dd+dc)*P+dc*Q=F B ∧ f*u+(d+f)*v+df*P+(dd+df)*Q=D B
  let admits := fun (B : Fin 6 → ℚ) (dc dd df Z : ℚ) =>
    ∃ P Q M N : ℚ, weak P Q M N Z ∧ ∃ u v : ℚ, jet B dc dd df P Q u v
  let pt := fun a b c d : ℚ × ℚ =>
    det a b ^ 4/(det a b*det b c*det c d*det d a)
  let L := pt (ab 0) (ab 1) (ab 2) (3,4)
  let R := pt (3,4) (ab 3) (ab 4) (ab 5)
  let ip := fun p q : (ℚ × ℚ) × ℚ × ℚ => det p.1 q.1*det p.2 q.2
  let pf := fun (z : ℚ) (p q r e f g h : (ℚ × ℚ) × ℚ × ℚ) =>
    let A := -ip e q-ip e r/z
    let B := -ip e f
    let C := -ip e r/z
    let D := -ip e g/z
    let E := ip f p
    let F := ip p r/z
    let G := ip g p/z
    let H := ip f r/(1-z)
    let I := ip f g/(1-z)
    let J := ip g p/z+ip g q/(z-1)
    (z-1)*(ip h e*(E*J-F*I+G*H)-(ip h q+ip h r)*(B*J-C*I+D*H)+
      ip h f*(A*J-C*G+D*F)-ip h r*(A*I-B*G+D*E)+ip h g*(A*H-B*F+C*E))
  let P : (ℚ × ℚ) × ℚ × ℚ := ((3,4),2,-1)
  let mom := fun i => (ab i,bb i)
  let mn := fun v : (ℚ × ℚ) × ℚ × ℚ => (v.1,(0:ℚ),-1/v.2.1)
  let pl := fun v : (ℚ × ℚ) × ℚ × ℚ => (((0:ℚ),-1/v.1.1),v.2)
  let left := fun v => pf x (mom 0) (mom 1) (mom 2) (mn (mom 0)) (mn (mom 1)) (pl (mom 2)) v
  let right := fun v => pf y P (mom 3) (mom 4) v (mn (mom 3)) (pl (mom 4)) (pl (mom 5))
  let G := -(left (pl P)*right (mn P))/((1-x)*(1-y))
  let vec := fun v : (ℚ × ℚ) × ℚ × ℚ =>
    (v.1.1*v.2.1,v.1.1*v.2.2,v.1.2*v.2.1,v.1.2*v.2.2)
  let square := fun u : ℚ × ℚ × ℚ × ℚ => u.1*u.2.2.2-u.2.1*u.2.2.1
  let safe := fun v : (ℚ × ℚ) × ℚ × ℚ =>
    v.1.1*v.2.1 != 0 && ip (mn v) v == 0 && ip (pl v) v == 0
  let dl := det (ab 0) (ab 1)*det (ab 1) (ab 2)*det (ab 2) P.1*det P.1 (ab 0)
  let dr := det P.1 (ab 3)*det (ab 3) (ab 4)*det (ab 4) (ab 5)*det (ab 5) P.1
  words.map (fun w => (cuts w).length) = [6,8,6,8,8,8] ∧
  X.1=true ∧ Y=X ∧ U=V ∧
  (vec (mom 0)+vec (mom 1)+vec (mom 2)=vec P ∧
    vec (mom 3)+vec (mom 4)+vec (mom 5)= -vec P ∧
    [mom 0,mom 1,mom 2,mom 3,mom 4,mom 5,P].all safe=true ∧
    dl*dr*a*e*c*f*x*y*(x-1)*(y-1)≠0) ∧
  (∀ z : ℚ,
    let B := vec (ab 0,bb 3)
    vec (ab 0,bb 0+(z/8) • bb 3)=vec (mom 0)+(z/8) • B ∧
    vec (ab 3-(z/8) • ab 0,bb 3)=vec (mom 3)-(z/8) • B ∧
    square (vec P+(z/8) • B)=z) ∧
  (∀ (r s : ℚ × ℚ) (i j z : ℚ),
    let w : ℚ × ℚ := ((ab 0).1/8,(ab 0).2/8)
    det (r+(z*i) • w) (s+(z*j) • w) =
      det r s+z*(det (i • w) s+det r (j • w))) ∧
  (pair 0 2=a ∧ pair 1 2=b ∧ pair 3 5=c ∧ pair 3 4=d ∧ pair 0 1=e ∧ pair 4 5=f ∧
    pair 0 3=l ∧ pair 0 4=m ∧ pair 1 3=n ∧ pair 1 4=o ∧ pair 2 3=h ∧ pair 2 4=k) ∧
  (x=15/49 ∧ y= -35/288 ∧ H=32344/245 ∧ H≠0 ∧ J≠0) ∧
  (∀ (T : Type) [CommRing T] (φ : ℚ →+* T) (w u v : T),
    let W := φ n*(w-v)*(w*u-1)*(w*u-v)+φ o*(w-1)*(w*u-1)*(w*u-v)+
      u*φ h*(w-1)*(w-v)*(w*u-v)+u*φ k*(w-1)*(w-v)*(w*u-1)
    let X := (φ a*(u-1)+φ b*u)*(w*u-1)*(w*u-v)+
      w*u*(u-1)*(φ h*(w*u-v)+φ k*(w*u-1))
    let Y := φ m*(v-w)*(v-w*u)*(v-1)+φ o*v*(v-w*u)*(v-1)+
      φ k*v*(v-w)*(v-1)+φ d*v*(v-w)*(v-w*u)
    (IsUnit v ∧ IsUnit W ∧ w*W=0 ∧ X=0 ∧ Y=0) ↔ (w=0 ∧ u=φ x ∧ v=φ y)) ∧
  (ip (mn P) (pl P)= -1 ∧ ip (pl P) (mn P)= -1 ∧
    ip (pl P) (pl P)=0 ∧ ip (mn P) (mn P)=0 ∧ left (mn P)=0 ∧ right (pl P)=0 ∧
    left (pl P)=26411/255 ∧ right (mn P)= -131072/315 ∧ G=387715170304/7001025) ∧
  (δ 5+δ 4=1 ∧
    weak (tail 0).1 (tail 1).1 (tail 2).1 (tail 3).1 G ∧
    jet U (δ 5) (δ 4) 0 (tail 0).1 (tail 1).1 (tail 0).2 (tail 1).2) ∧
  (∀ Z : ℚ, ∃ P Q M N, weak P Q M N Z) ∧
  (∀ dc dd df Z : ℚ, dc+dd+df=1 →
    (admits U dc dd df Z ↔ Z=387715170304/7001025) ∧
    (admits V dc dd df Z ↔ Z=387715170304/7001025)) ∧
  (∀ Z W dc dd df ec ed ef : ℚ, dc+dd+df=1 → ec+ed+ef=1 →
    admits U dc dd df Z → admits V ec ed ef W →
    Z=G ∧ W=G ∧ Z*W/J=(-Jx*(1-x)^2*L^2)*(-Jy*(1-y)^2*R^2) ∧ Z*W/J=24813770899456/567083025)

/-- The normalized six-point interval chart, two regular gauge prescriptions and the signed ramified product Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedMarkedProduct : Prop :=
  let l : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
  let r : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
  let k : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
  let ar := fun i => (l i,(1:ℚ))
  let br := fun i => (k i*r i,k i)
  let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
    [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
  let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
  let cuts := fun w : List (Fin 6) =>
    ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
      (uv.1.filter neg).length == 1
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let row := fun (a b : Fin 6 → ℚ × ℚ) (η : ℚ × ℚ) (c : ℚ) (w : List (Fin 6)) =>
    let terms := (cuts w).map fun uv =>
      let I := uv.1
      let J := uv.2
      let col := fun (e : ℚ × ℚ) =>
        (I.map fun i => ((a i).1*((b i).1*e.1+(b i).2*e.2),
          (a i).2*((b i).1*e.1+(b i).2*e.2))).sum
      let v := col η
      let s := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((I.filter neg).getD 0 0)) v *
        det (a ((J.filter neg).getD 0 0)) (a ((J.filter neg).getD 1 0))
      let den := s*cyc I*cyc J
      ((J.filter neg).length == 2 && den != 0, num^4 / den)
    (terms.all Prod.fst,c*(terms.map Prod.snd).sum)
  let b := fun p q : (ℚ × ℚ) × ℚ × ℚ => det p.1 q.1*det p.2 q.2
  let pf := fun (z : ℚ) (p q r e f g h : (ℚ × ℚ) × ℚ × ℚ) =>
    let A := -b e q-b e r/z
    let B := -b e f
    let C := -b e r/z
    let D := -b e g/z
    let E := b f p
    let F := b p r/z
    let G := b g p/z
    let H := b f r/(1-z)
    let I := b f g/(1-z)
    let J := b g p/z+b g q/(z-1)
    (z-1)*(b h e*(E*J-F*I+G*H)-(b h q+b h r)*(B*J-C*I+D*H)+
      b h f*(A*J-C*G+D*F)-b h r*(A*I-B*G+D*E)+b h g*(A*H-B*F+C*E))
  let a := ar
  let c := br
  let w : ℚ × ℚ := (-1,1)
  let P : (ℚ × ℚ) × ℚ × ℚ := ((1,0),1,0)
  let M : (ℚ × ℚ) × ℚ × ℚ := ((1,0),-(1:ℚ),-(0:ℚ))
  let T : (ℚ × ℚ) × ℚ × ℚ := ((1,0),(-1)*1,(-1)*0)
  let p := fun i => (a i,c i)
  let minus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
    (q.1,1*w.1/det q.2 w,1*w.2/det q.2 w)
  let plus := fun q : (ℚ × ℚ) × ℚ × ℚ =>
    ((w.1/det w q.1,w.2/det w q.1),q.2)
  let L := fun e => pf 2 (p 0) (p 1) (p 2) (minus (p 0)) (minus (p 1)) (plus (p 2)) e
  let R := fun e => pf 2 P (p 3) (p 4) e (minus (p 3)) (plus (p 4)) (plus (p 5))
  let X := -b (p 0) (p 2)/2^2-b (p 1) (p 2)/(2-1)^2
  let Y := -b P (p 4)/2^2-b (p 3) (p 4)/(2-1)^2
  let out := fun η => words.map (row a c η (-1/2))
  let guard := fun q : (ℚ × ℚ) × ℚ × ℚ =>
    det q.2 w * det w q.1 != 0 && b (plus q) q == 0 && b (minus q) q == 0
  let mass := fun q : (ℚ × ℚ) × ℚ × ℚ => (q.1.1*q.2.1,q.1.1*q.2.2,q.1.2*q.2.1,q.1.2*q.2.2)
  let pair := fun i j => b (p i) (p j)
  let hard : List (Fin 6) := [0,1,2,3,4]
  let isolated := hard.all fun i =>
    ((hard ++ [5]).all fun j => i == j || pair i j != 0) &&
    (hard.all fun j => (hard ++ [5]).all fun h =>
      !(i == 0 && i < j && j < h) ||
        ((pair i j+pair i h+pair j h == 0) == (j == 1 && h == 2)))
  let U := (1/2)*L (plus T)
  let V₀ := (1/2)*R (minus P)
  let A := fun i : Fin 6 => ((out (2,13)).getD i.val (false,0)).2
  (words.map (fun w => (cuts w).length) = [6,8,6,8,8,8] ∧
  out (2,13)=List.ofFn (fun i => (true,A i)) ∧ out (5,19)=List.ofFn (fun i => (true,A i)) ∧
  b (plus T) (minus P) = -1 ∧ b (minus T) (plus P)= -1 ∧
  b (plus T) (plus P)=0 ∧ b (minus T) (minus P)=0 ∧
  L (minus T)=0 ∧ R (plus P)=0 ∧
  X=1/4 ∧ Y= -1 ∧ U=1/8 ∧ V₀= -2 ∧
  isolated = true ∧
  (mass (p 0)+mass (p 1)+mass (p 2) == mass P) = true ∧
  (mass (p 3)+mass (p 4)+mass (p 5) == mass M) = true ∧
  [p 0,p 1,p 2,p 3,p 4,p 5,P,M,T].all guard = true ∧
  M=T ∧ (2:ℚ) / b (plus T) (minus P) = -2 ∧
  (2:ℚ) / b (minus T) (plus P) = -2 ∧
  (∀ i : Fin 10,
      let l₀ : Fin 10 → Fin 6 := ![0,1,2,3,0,1,2,0,1,0]
      let r₀ : Fin 10 → Fin 6 := ![1,2,3,4,2,3,4,3,4,4]
      2*pair (l₀ i) (r₀ i) = ![-1,-1,8,4,2,-36,-15,32,70,-63] i) ∧
  (∀ i : Fin 6,
      let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
      let lab : Fin 3 → Fin 6 := ![1,3,4]
      words.getD i.val [] = [0,lab (perm i 0),lab (perm i 1),lab (perm i 2),2,5])) ∧
  let V := Fin 6 → ℚ
  let regular := fun (mul : V → V → V) (C : V) =>
  (let X : Polynomial ℚ := Polynomial.X
  let F := X^2*((8*X+1)*(16*X-1)*(8064*X^2+184*X+17))
  let t := AdjoinRoot.root F
  let l := algebraMap ℚ (AdjoinRoot F)
  let E := fun g : Fin 6 → ℚ => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
    l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
  let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
  let Q := 4320*t^2+72*t+9
  Function.Bijective E ∧ t^2*P=0 ∧ (∀ g h : V, E (mul g h) = E g * E h) ∧
  ∃ (x y : AdjoinRoot F) (k h : V),
    Q*x=16128*t^2+18-9*t*P ∧ -3*t*x+16*t-2*y+4=0 ∧
    54*((x-1)*(t*x-1)*(1-y))*E k=Q*x*y*(y-t)*(t-1)*(y-t*x) ∧
    2*E h=3*t*P ∧ Function.Bijective (mul k) ∧ mul k h=C ∧
    ∀ g : V, (mul (mul g h) k) 5 / 1032192 = (mul g C) 5 / 1032192)
  ∃ (S : V → V) (mul : V → V → V) (W : Fin 6 → V) (C : V) (read : V → V → ℚ) (obs : V → V) (dot : V → V → ℚ) (p : Fin 6 → Fin 3 → Fin 3) (K : Fin 6 → V) (kb : V → V) (n : V) (q : Fin 6 → V) (recov : V → V) (mass : V → V),
    S = (fun v : Fin 6 → ℚ =>
        ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
          v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]) ∧
    mul = (fun u v : Fin 6 → ℚ =>
        u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
        u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))) ∧
    C = (![0, 68, 192, 17664, -352256, -4128768]) ∧
    read = (fun u v : Fin 6 → ℚ => (mul u v) 5 / 1032192) ∧
    obs = (fun (u : Fin 6 → ℚ) (i : Fin 6) => read u (W i)) ∧
    dot = (fun (u v : V) => u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4+u 5*v 5) ∧
    p = (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]) ∧
    K = (let pos := fun (j : Fin 6) (i : Fin 3) => if p j 0 = i then (0:ℕ) else if p j 1 = i then 1 else 2
      let l : Fin 3 → ℚ := ![1,4,7/2]
      let r : Fin 3 → ℚ := ![1,4,9/2]
      let w : Fin 3 → ℚ := ![-1,2,-4]
      let a := fun i => (1/2:ℚ)*w i*l i*r i
      let s := fun j u v => if pos j u < pos j v then w u*w v*(l u-l v)*(r u-r v) else 0
      fun (i j : Fin 6) =>
        -(a (p i 0)) * (a (p i 1)+s j (p i 0) (p i 1)) *
        (a (p i 2)+s j (p i 0) (p i 2)+s j (p i 1) (p i 2))) ∧
    kb = (fun (b : V) (i : Fin 6) => dot (K i) b) ∧
    n = (![0,1,48/17,4416/17,-88064/17,-1032192/17]) ∧
    recov = (fun (b : V) (j : Fin 6) => dot (fun i => q i j) (kb b)) ∧
    mass = (fun (b : V) (i : Fin 6) => read (mul (q i) (recov b)) C) ∧
  (∀ (R : Type) [CommRing R] [Algebra ℚ R],
    let S : Fin 10 → Finset (Fin 4) :=
      ![{0},{1},{2},{3},{0,1},{1,2},{2,3},{0,1,2},{1,2,3},Finset.univ]
    let s : Fin 10 → R := ![-1,-1,8,4,2,-36,-15,32,70,-63]
    let split := fun a b c : Fin 10 => Disjoint (S a) (S b) ∧ S c = S a ∪ S b
    let N := fun C : Fin 10 → Fin 4 → R =>
      (∀ a : Fin 10, (∀ i : Fin 4, i ∉ S a → C a i = 0) ∧ ∑ i ∈ S a, C a i = 1) ∧
      (∀ a b c : Fin 10, split a b c →
         C c = (∑ i ∈ S a, C c i) • C a + (1 - ∑ i ∈ S a, C c i) • C b)
    let θ := fun (C : Fin 10 → Fin 4 → R) (i : Fin 4) => ∑ a : Fin 10, s a * C a i
    let U := fun t x y : R => IsUnit x ∧ IsUnit (x-1) ∧ IsUnit (1-t*x) ∧
      IsUnit (y-1) ∧ IsUnit (1-t) ∧ IsUnit (y-t*x) ∧ IsUnit (y-t) ∧ IsUnit y
    let G := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
      let w := fun a : Fin 10 => if S a ⊆ S 4 then ![1,x-1,0,0] else ![t,t*(x-1),1-t*x,y-1]
      ∀ (a : Fin 10) (i : Fin 4), (∑ j ∈ S a, w a j) * C a i = if i ∈ S a then w a i else 0
    let J := fun (C : Fin 10 → Fin 4 → R) (t x y : R) =>
      C 4 0*x=1 ∧ (C 9 0+C 9 1+C 9 2)*y=1 ∧ t=y*C 9 0
    let E : Fin 5 → Fin 5 → Fin 10 :=
      ![![0,0,4,7,9],![0,0,1,5,8],![4,1,0,2,6],![7,5,2,0,3],![9,8,6,3,0]]
    let word := fun (C : Fin 10 → Fin 4 → R) (σ : Equiv.Perm (Fin 5)) =>
      (Matrix.of (fun i : Fin 4 => C (E (σ i.castSucc) (σ i.succ)))).det
    let P := fun t : R => (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := fun t : R => 4320*t^2+72*t+9
    let H := fun t x y : R => -3*t*x+16*t-2*y+4
    let l := algebraMap ℚ R
    let eval := fun (t : R) (g : Fin 6 → ℚ) => l (g 0) + l (g 1)*t + l (g 2)*t^2 +
      l (g 3)*t^3 + l (g 4)*t^4 + l (g 5)*t^5
    let L : Fin 3 → Fin 5 := ![1,3,4]
    let bpath := fun i => ![(0:Fin 5),L (p i 0),L (p i 1),L (p i 2),2]
    let cpath := fun i => ![(2:Fin 5),0,L (p i 0),L (p i 1),L (p i 2)]
    let pts := fun t x y : R => U t x y ∧
      ∃! c : Fin 10 → Fin 4 → R, N c ∧ θ c=0 ∧ J c t x y
    (∀ t : R, t^2*P t=0 ↔ ∃! a : R × R, pts t a.1 a.2) ∧
    (∀ t x y : R, pts t x y ↔ t^2*P t=0 ∧ Q t*x=16128*t^2+18-9*t*P t ∧ H t x y=0) ∧
    ∀ c : Fin 10 → Fin 4 → R, N c → θ c=0 →
    ∃ t x y : R, J c t x y ∧ (∀ t' x' y', J c t' x' y' → t'=t ∧ x'=x ∧ y'=y) ∧
      U t x y ∧ G c t x y ∧ (c 9 0 ∣ t ∧ t ∣ c 9 0) ∧ pts t x y ∧
      let z : Fin 3 → R := ![t,1,y]
      let u : Fin 3 → R := ![1,1,y]
      let v : Fin 3 → R := ![1-x,1-t*x,y-t*x]
      let d := (x-1)*(t*x-1)*(1-y)
      let mid := fun i => (z (p i 0)-z (p i 1))*(z (p i 1)-z (p i 2))
      let B := fun i => -(u (p i 0))*mid i*v (p i 2)
      let D := fun i => x*(-(u (p i 0)))*mid i
      let num := (-36*(t-y)+70*(t-1))*(t*x-1)*(t*x-y)+x*(8*(t*x-y)-15*(t*x-1))*(t-1)*(t-y)
      IsUnit (Q t) ∧ IsUnit d ∧ eval t C= -4*t*P t ∧
      (∀ g h : V, eval t (mul g h)=eval t g*eval t h) ∧
      ∃ κ h : R, IsUnit κ ∧ 54*d*κ=Q t*x*y*(y-t)*(t-1)*(y-t*x) ∧
        2*(t-1)*(t-y)*(t*x-1)*(t*x-y)*h=num ∧ 2*h= -3*t*P t ∧ κ*(-h)=eval t C ∧
        (t^2=0 → x=2+t ∧ y=2+5*t ∧ 3*κ= -8-76*t ∧ 4*h=51*t*x) ∧
        ∀ i : Fin 6,
          IsUnit (B i) ∧ IsUnit (D i) ∧
          B i*eval t (W i)=κ*d*(if p i 1=0 then t else 1) ∧ D i*eval t (q i)=d*(if p i 0=0 then 1 else t) ∧
          ∃ σ τ : Equiv.Perm (Fin 5), (σ : Fin 5 → Fin 5)=bpath i ∧ (τ : Fin 5 → Fin 5)=cpath i ∧
            κ * word c σ=(↑(↑(Equiv.Perm.sign σ) : ℤ) : R)*t*eval t (W i) ∧
            word c τ=(↑(↑(Equiv.Perm.sign τ) : ℤ) : R)*eval t (q i)) ∧
  C ≠ 0 ∧ mul C C=0 ∧
  (∀ g : V, (S g=0 ↔ ∃ c : ℚ, g=c • C) ∧ ((∃ u : V, S u=g) ↔ g 0=0) ∧ mul C g=g 0 • C) ∧
  (∃ D : Fin 6 → V, ∀ g : V, (fun i => read g (D i)) = g) ∧
  regular mul C ∧
  
  (∀ b : V, obs (recov b)=b ∧ recov (obs b)=b ∧
      recov b 0 = dot ![15/8,7/4,-15,55,-63/4,441/8] b ∧
      recov b 1 = dot ![165/8,14,510,20,-1197/2,315/8] b) ∧
    (∀ b c : V,
      let g := recov b
      let h := recov c
      read (mul g h) C = dot (kb b) (mass c) ∧
      dot (kb b) (mass c) = -4*g 0*h 0 ∧
      mul g h 0=g 0*h 0 ∧ mul g h 1=g 0*h 1+g 1*h 0) ∧
    (fun i => q i 0) = ![-1/2,1/4,0,0,0,0] ∧
    (fun i => q i 1) = ![1/4,-7/8,1/4,1/4,1/8,-1/4] ∧
    S n=0 ∧ mul n n=0 ∧ obs n= ![-4/51,4/51,0,-4/51,0,4/51] ∧
    (∀ b : V, mass (b+obs n)=mass b ∧ recov (b+obs n) 1=recov b 1+1) ∧
  
  recov A= ![1/2,-9,5554317584/15351525,-21728141888/3070305,-189443319808/15351525,144423927808/243675] ∧
    mass A= ![1,-1/2,0,0,0,0] ∧
    recov A 0=1/2 ∧ recov A 1= -9 ∧ recov A 0= -2*(U*V₀) ∧
    mul (recov A) (recov A) 0=1/4 ∧ mul (recov A) (recov A) 1= -9 ∧
    mul (recov A) (recov A) = ![1/4, -9, -808425658145696/5237095996125, -4287771215507008/1047419199225, 388400617434621952/5237095996125, 68275244264603648/83128507875] ∧
    read (mul (recov A) (recov A)) C = 4*(-U^2/X)*(-V₀^2/Y) ∧
    read (mul (recov A) (recov A)) C = -1

/-- The actual six-point marked quotient, its two regular measurement bases and its signed face adjoint Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointBlindReconstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
    (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
    (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
    (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
    (∀ i j k : Fin 6, i < j → j < k → (i,j,k) ≠ (0,1,2) → (i,j,k) ≠ (3,4,5) → σ i j + σ i k + σ j k ≠ 0) →
    let A := σ 1 5
    let B := σ 2 5
    let C := σ 3 5
    let D := σ 4 5
    let E := σ 1 2 + σ 1 5 + σ 2 5
    let F := σ 1 3 + σ 1 5 + σ 3 5
    let G := σ 2 3 + σ 2 5 + σ 3 5
    let P := σ 1 4 + σ 1 5 + σ 4 5
    let Q := σ 2 4 + σ 2 5 + σ 4 5
    let S := σ 3 4 + σ 3 5 + σ 4 5
    let U := σ 0 4
    let V := σ 0 3
    let W := σ 0 2
    let H := σ 0 1
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let k := (B*H*d)/J
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T : Type := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
    let ι : K →+* T := algebraMap K T
    let L := (ι U*z+ι V)*x+ι H*z
    let v := -(ι W*z*Ring.inverse L)
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let R := (1-v)*(y-z)*(z-1)
    let N := -((ι E*y+ι F*z+ι P+v*(ι G*z+ι Q))*Ring.inverse z)
    let Jreg := Z * Ring.inverse R ^ 2
    let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
      z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
    let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
      v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
    let nb : Fin 6 → T := ![1,1,x,1,x,1]
    let nc : Fin 6 → T := ![1,1,x,x,x,x]
    let PB := fun i : Fin 6 => (nb i*R)*Ring.inverse (db i)
    let PC := fun i : Fin 6 => (nc i*R)*Ring.inverse (dc i)
    let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
    let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
      if rank i l < rank i h ∧ rank j l < rank j h then w else 0
    let M := fun j i : Fin 6 =>
      -((H + pre i j 1 0 (σ 1 3) + pre i j 2 0 (σ 1 4)) *
        (V + pre i j 0 1 (σ 1 3) + pre i j 2 1 (σ 3 4)) *
        (U + pre i j 0 2 (σ 1 4) + pre i j 1 2 (σ 3 4)))
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (u w l : Y),
      (A • u+B • w+C • l+D • (1:Y)=0 ∧
       E • (u*w)+F • (u*l)+G • (w*l)+P • u+Q • w+S • l=0 ∧
       U • (u*w*l)+V • (u*w)+W • (u*l)+H • (w*l)=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ y = w ∧ ψ z = l) ∧
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (u o l : Y),
      let m := algebraMap K Y
      (m A*u+m B*(u*o)+m C*l+m D = 0 ∧
       m E*(u*(u*o))+m F*(u*l)+m G*((u*o)*l)+m P*u+m Q*(u*o)+m S*l=0 ∧
       ((m U*l+m V)*u+m H*l)*o+m W*l=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ v = o ∧ ψ z = l) ∧
    IsUnit L ∧ y=x*v ∧ IsUnit Z ∧ IsUnit R ∧ IsUnit Jreg ∧ x*N=ι S ∧
    (∀ i : Fin 6, IsUnit (db i) ∧ IsUnit (dc i) ∧
      db i * PB i = nb i*R ∧ dc i * PC i = nc i*R) ∧
    ∃ nf : (Fin 6 → K) ≃ₗ[K] T,
      (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
        (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) ∧
      let ρ := fun g : T => nf.symm (Jreg*g) 5 / (A*E*U)
      let ObsB := fun g : T => fun j : Fin 6 => ρ (PB j*g)
      let ObsC := fun g : T => fun j : Fin 6 => ρ (PC j*g)
      let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
      let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
      let χ := (1/H+1/(E-A-B))*(1/D+1/(S-C-D))
      let pole := fun b : Fin 6 → K => fun j : Fin 6 => ρ (N*(PC j*GB b))
      (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) ∧
      Function.Bijective ObsB ∧ Function.Bijective ObsC ∧
      (S = 0 →
        let B0 := (x^2-ι a*x-ι c-(ι t*x+ι b)*y)*(y-ι s)-ι e*(ι p*x+ι q*y+ι r)
        (ι C)^2 * (-(z*L)*N) = (ι A*ι B*ι U*ι F)*B0 ∧
        ∃ φ : T →ₐ[K] K,
        φ x = 0 ∧ φ y = 0 ∧ φ z = -D/C ∧ φ v = -W/H ∧
        (∀ h : T, φ h = 0 ↔ ∃ j : T, h = x*j) ∧
        χ ≠ 0 ∧ N ≠ 0 ∧ (∀ h : T, x*h = 0 ↔ ∃ a : K, h = a • N) ∧
        (∀ h j : T, ρ (N*(h*j)) = χ * φ h * φ j) ∧
        (N^2 = 0 ↔ φ N = 0)) ∧
      ((∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Jreg * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) →
        (∀ g : T, GB (ObsB g) = g ∧ GC (ObsC g) = g) ∧
        (∀ u v : Fin 6 → K, ObsB (GB u) = u ∧ ObsC (GC v) = v ∧
          ρ (GB u * GC v) = ∑ j : Fin 6, ∑ k : Fin 6, M k j * u j * v k) ∧
        (∀ u w : Fin 6 → K,
          ρ (N*(GB u * GB w)) = ∑ i : Fin 6, ∑ j : Fin 6, M j i * u i * pole w j))

/-- The fourfold physical six-point cut from directed gluon sums to the signed gravity sections Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticPhysicalCut : Prop :=
  let V := Fin 6 → ℚ
  let l : V := ![-1,0,1,3/7,4/7,5/7]
  let r : V := ![-1,0,1,5/7,4/7,3/7]
  let k : V := ![1/2,-1,1/2,49/2,-49,49/2]
  let a := fun i => (l i,(1:ℚ))
  let b := fun i => (k i*r i,k i)
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let s := fun i j => det (a i) (a j)*det (b i) (b j)
  let p : Fin 6 → List (Fin 6) := ![[1,3,4],[1,4,3],[3,1,4],[3,4,1],[4,1,3],[4,3,1]]
  let neg : Fin 5 → List (Fin 6) := ![[0,1,3],[0,1,4],[0,1,5],[0,2,3],[1,2,3]]
  let dot := fun f g : V => f 0*g 0+f 1*g 1+f 2*g 2+f 3*g 3+f 4*g 4+f 5*g 5
  let ex := fun n : Fin 5 => if n=3 then (16:ℚ) else 1
  let polecol := fun n => ex n • (![49/4,-49/8,0,0,0,0] : V)
  let conserved := ((List.finRange 6).map fun i =>
      ((a i).1*(b i).1,(a i).1*(b i).2,(b i).1,(b i).2)).sum
  let isolated := (List.finRange 6).all fun i =>
    ((List.finRange 6).all fun j => i == j || s i j != 0) &&
    (List.finRange 6).all fun j => (List.finRange 6).all fun k =>
      !(i == 0 && i < j && j < k) || ((s i j + s i k + s j k == 0) == (j == 1 && k == 2))
  let h := fun i j => s i j+s i 5+s j 5
  let pars := [s 1 5,s 2 5,s 3 5,s 4 5,h 1 2,h 1 3,h 2 3,h 1 4,h 2 4,h 3 4,s 0 4,s 0 3,s 0 2,s 0 1]
  let detb := fun (p q : (ℚ × ℚ) × ℚ × ℚ) => det p.1 q.1*det p.2 q.2
  let pf := fun (p q r e f g h : (ℚ × ℚ) × ℚ × ℚ) =>
    let A := -detb e q-detb e r/2
    let B := -detb e f
    let C := -detb e r/2
    let D := -detb e g/2
    let E := detb f p
    let F := detb p r/2
    let G := detb g p/2
    let H := -detb f r
    let I := -detb f g
    let J := detb g p/2+detb g q
    (detb h e*(E*J-F*I+G*H)-(detb h q+detb h r)*(B*J-C*I+D*H)+
      detb h f*(A*J-C*G+D*F)-detb h r*(A*I-B*G+D*E)+detb h g*(A*H-B*F+C*E))/2
  let P : (ℚ × ℚ) × ℚ × ℚ := ((1,0),(1,0))
  let M : (ℚ × ℚ) × ℚ × ℚ := ((1,0),(-1,0))
  let pol := fun (p : (ℚ × ℚ) × ℚ × ℚ) (ng : Bool) =>
    if ng then (p.1,2/det p.2 (2,3),3/det p.2 (2,3))
    else ((2/det (2,3) p.1,3/det (2,3) p.1),p.2)
  let mom := fun i => (a i,b i)
  let eps := fun n i => pol (mom i) ((neg n).contains i)
  let jl := -s 0 2/4-s 1 2
  let jr := -detb P (mom 4)/4-s 3 4
  let e : V := ![1,0,0,0,1,1]
  let X : V := ![0,1,0,0,-7/33,7/55]
  let Y : V := ![0,2,-2,254/7,7/22,-7/11]
  let Z : V := ![1/2,-1/14,-4/49,508/343,6/11,5/11]
  let T : V := ![2,-2,254/7,-1298/49,-3/2,-5]
  let N : V := ![0,0,0,31680/49,0,0]
  let mul := fun u v : V =>
    ![u 0*v 0,u 0*v 1+u 1*v 0,u 0*v 2+u 1*v 1+u 2*v 0,
      u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0,u 4*v 4,u 5*v 5]
  let unit := fun v : V => v 0 ≠ 0 ∧ v 4 ≠ 0 ∧ v 5 ≠ 0
  let pw : Fin 6 → V := ![e,X,mul X X,mul X (mul X X),mul (mul X X) (mul X X),mul X (mul (mul X X) (mul X X))]
  let bas : Fin 6 → V := ![e,X,mul X X,Y,mul X Y,mul (mul X X) Y]
  let mat := fun (c : Fin 6 → V) (u : V) j => dot (fun i => c i j) u
  let top := fun v : V => dot ![14641/2744,-2057/392,33/56,11/16,-11979/686,33275/2744] v
  let p0 : V := ![-4,-24,2292/49,144304/343,484/125,121/432]
  let v0 := mul (mul (mul T Z) (mul (e-T) (X-Z))) (mul (mul (Y-Z) (X-e)) (mul (Y-e) (Z-e)))
  let wt : V := ![-4/5445,8/38115,424/38115,-17656/1867635,-32/43923,-8/73205]
  let lam := fun g : V => dot ![-281/56595,94/8085,-1/3465,-1/1980,48/3773,-5/3773] g
  let mark : Fin 6 → V := ![0,X,Y,Z,e,0]
  let inner : Fin 6 → V := ![0,e,T,0,0,0]
  let path := fun (w : List (Fin 6)) (d : ℕ) (b0 : V) =>
    let edges := List.zip w (w.drop 1)
    let inside := fun ij : Fin 6 × Fin 6 => ij.1 < 3 && ij.2 < 3
    let count := (edges.filter inside).length
    let gaps := edges.map fun ij =>
      let z := if inside ij then inner else mark
      z ij.1-z ij.2
    let h := gaps.foldl mul p0
    count ≤ d ∧ d ≤ count+1 ∧ unit h ∧ mul h b0= -(if d=count then e else X)
  let trim := fun u : V => ![u 0,u 1,u 2,u 3]
  let cols := fun (M : Fin 4 → V) (w : Fin 4 → ℚ) =>
    trim (w 0 • M 0+w 1 • M 1+w 2 • M 2+w 3 • M 3)
  let gen := fun u : V => Function.Bijective (cols ![e,u,mul u u,mul u (mul u u)])
  ∃ (cswRow : Fin 5 → Bool → ℚ × ℚ → Fin 6 → Bool × ℚ) (phys : Fin 5 → V) (mk : List (Fin 6) → List (Fin 6) → ℚ) (kb : V → V) (left : Fin 5 → Bool → ℚ) (right : Fin 5 → Bool → ℚ) (grav : Fin 5 → ℚ),
    cswRow = (fun (n : Fin 5) (pole : Bool) (η : ℚ × ℚ) (i : Fin 6) =>
    let w := 0::(p i ++ if pole then [5,2] else [2,5])
    let red := fun L : List (Fin 6) => L.filter fun j => (neg n).contains j
    let cuts := ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun c => (red c.1).length == 1
    let terms := cuts.map fun c =>
      let I := c.1
      let J := c.2
      let col := fun e : ℚ × ℚ =>
        (I.map fun j => ((a j).1*((b j).1*e.1+(b j).2*e.2),(b j).1*e.1+(b j).2*e.2)).sum
      let v := col η
      let ch := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((red I).getD 0 0)) v * det (a ((red J).getD 0 0)) (a ((red J).getD 1 0))
      let den := cyc I*cyc J
      ((red J).length == 2 && den != 0 && (pole || ch != 0),
        if pole then (if ch=0 then num^4/den else 0) else num^4/(ch*den))
    (terms.all Prod.fst,-(terms.map Prod.snd).sum/2)) ∧
    phys = (fun n i => (cswRow n false (2,13) i).2) ∧
    mk = (fun (α β : List (Fin 6)) =>
    -((α.map fun i => s 0 i + (((α.take (α.idxOf i)).filter fun j =>
      β.idxOf j < β.idxOf i).map fun j => s j i).sum).prod)) ∧
    kb = (fun v : V => fun j => dot (fun i => mk (p j) (p i)) v) ∧
    left = (fun n σ => pf (mom 0) (mom 1) (mom 2) (eps n 0) (eps n 1) (eps n 2) (pol M σ)) ∧
    right = (fun n σ => pf P (mom 3) (mom 4) (pol P σ) (eps n 3) (eps n 4) (eps n 5)) ∧
    grav = (fun n => 4*(-(left n false)^2/jl)*(-(right n true)^2/jr)) ∧
  (∀ (D : Type) [CommRing D] [Algebra ℚ D] (x y z : D),
    let h := -15*x+4*y-98*z+49
    let i := -6*x*y-64*x*z-45*y*z+33*x+22*y
    let k := -121*x*y*z+60*x*y+2*x*z-y*z
    let j := 49-112*x-2321*x^2
    let b := 2640*x^3+322*x^2-98*x
    (h=0 ∧ i=0 ∧ k=0 ↔
      x^4*(33*x+7)*(55*x-7)=0 ∧ IsUnit j ∧ j*y+b=0 ∧ h=0)) ∧
  (∀ (D : Type) [CommRing D] (x r z : D),
    let y := x*r
    let a := (1-r)*(x-z)*(x-1)
    let b := r*(r-1)*(y-z)*(y-1)
    let c := z*(z-x)*(z-y)*(z-1)
    let f := -a-(x-z)*(x-1)-15*x*(1-r)*(x-1)+32*x*(1-r)*(x-z)
    let g := (2*(r-1)-r)*(y-z)*(y-1)+4*x*r*(r-1)*(y-1)-9*x*r*(r-1)*(y-z)
    let j := 60*(z-x)*(z-y)*(z-1)-15*z*(z-y)*(z-1)+4*z*(z-x)*(z-1)+49*z*(z-x)*(z-y)
    let h := -15*x+4*y-98*z+49
    let i := -12*x*y-128*x*z-90*y*z+66*x+44*y
    let k := 2*z-r*(z+121*x*z-60*x)
    let d := (1-r)*(x-z)*(y-z)
    let v := r*z*(1-r)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    (-x*h+i-k=f) ∧ -x*r^2*h+r*i-k=g ∧ -z^2*h+z*i-x*k=j ∧
      -x*(z-r*x)-(x^2*r^2-z^2)-(-x*r^2*z+r*z^2)=d ∧ a*b*c= -v*d ∧
      (IsUnit d → (h=0 ∧ i=0 ∧ k=0 ↔ f=0 ∧ g=0 ∧ j=0))) ∧
  (unit v0 ∧ unit (mul (mul (e-T) (X-Z)) (Y-Z)) ∧
      [s 1 0,s 1 2,s 1 3,s 1 4,s 2 0,s 2 3,s 2 4,s 3 0,s 3 4]=
      [-1/2,-1/2,-15/2,16,1,2,-9/2,30,49/2]) ∧
  (conserved=(0,0,0,0) ∧ isolated=true ∧
      pars=[-15/2,2,-49,49/2,-6,-64,-45,33,22,0,-121/2,30,1,-1/2]) ∧
  ((List.finRange 6).all (fun i => det (a i) (2,3) != 0 && det (b i) (2,3) != 0) = true ∧
    (([0,1,2] : List (Fin 6)).map fun i =>
      ((a i).1*(b i).1,(a i).1*(b i).2,(b i).1,(b i).2)).sum = (1,0,0,0) ∧
    s 0 2/2+s 1 2=0 ∧ detb P (mom 4)/2+s 3 4=0 ∧ jl=1/4 ∧ jr= -49/4 ∧
    (∀ i j : Bool, detb (pol M i) (pol P j) = if i=j then 0 else -1) ∧
    (∀ n : Fin 5, left n true=0 ∧ right n false=0 ∧
      left n false=ex n/8 ∧ right n true= -2401/8 ∧ grav n= -117649/64*(ex n)^2)) ∧
  (mul X T=Y ∧
    mul X N=0 ∧
    mul N N=0 ∧
    -(15:ℚ) • X + (4:ℚ) • Y - (98:ℚ) • Z + (49:ℚ) • e=0 ∧
    -(6:ℚ) • mul X Y - (64:ℚ) • mul X Z - (45:ℚ) • mul Y Z + (33:ℚ) • X + (22:ℚ) • Y=0 ∧
    (2:ℚ) • mul X Z=mul Y (Z+(121:ℚ) • mul X Z-(60:ℚ) • X) ∧
    mul T (Z+(121:ℚ) • mul X Z-(60:ℚ) • X)=(2:ℚ) • Z ∧
    mul N Z=(6:ℚ) • Y + (64:ℚ) • Z - (33:ℚ) • e+mul T ((45:ℚ) • Z-(22:ℚ) • e) ∧
    unit (Z+(121:ℚ) • mul X Z-(60:ℚ) • X) ∧
    mul p0 (mul (e-T) (mul (Y-Z) (Z-e)))=e ∧
    unit wt ∧
    (-(5445:ℚ)) • wt=(2:ℚ) • mul v0 (mul p0 p0) ∧
    (∀ i : Fin 6, top (bas i) = if i=5 then 1 else 0)) ∧
  (Function.Bijective (mat pw) ∧ Function.Bijective (mat bas) ∧
    (∀ g, lam g=top (mul wt g)) ∧ (∀ g, lam (mul N g)= -16/49*g 0) ∧
    (∀ g t : V, mat pw t=mul (mul ((49:ℚ) • e - (112:ℚ) • X - (2321:ℚ) • mul X X)
      (mul v0 (mul p0 p0))) g → 7187400*lam g=t 5)) ∧
  (∀ (D : Type) [CommRing D] [Algebra ℚ D] (x y z : D),
     (-15*x+4*y-98*z+49=0 ∧ -6*x*y-64*x*z-45*y*z+33*x+22*y=0 ∧
      -121*x*y*z+60*x*y+2*x*z-y*z=0) ↔
     ∃! L : V →ₗ[ℚ] D, L e=1 ∧ L X=x ∧ L Y=y ∧ L Z=z ∧
       ∀ u v : V, L (mul u v)=L u*L v) ∧
  (∀ g : V, (mul X g=0 ↔ ∃! a : ℚ, g=a • N) ∧ (g 0=0 ↔ ∃ h : V, g=mul X h)) ∧
  ∃ Bp Cp : Fin 6 → V,
  
  let q : V := ![1,-16/7,-688/49,-35024/343,0,0]
  ∃ (O : V → V) (R : V → V) (mass : V → V) (G : Fin 5 → V) (sq : Fin 5 → V),
    O = (fun g : V => fun i => lam (mul (Bp i) g)) ∧
    R = (fun b : V => mat Cp (kb b)) ∧
    mass = (fun g : V => fun i => lam (mul N (mul (Cp i) g))) ∧
    G = (fun j : Fin 5 => R (phys j)) ∧
    sq = (fun j : Fin 5 => mul (G j) (G j)) ∧
    (∀ i : Fin 6, path (0::(p i ++ [2])) 1 (Bp i) ∧ path (2::0::p i) 2 (Cp i)) ∧
    (∀ v w : V, O (R v)=v ∧ R (O v)=v ∧
        lam (mul N (mul (R v) (R w)))=dot (kb v) (mass (R w)) ∧
        dot (kb v) (mass (R w))= -16/49*R v 0*R w 0) ∧
    (∀ (n : Fin 5) (i : Fin 6),
       cswRow n false (2,13) i=(true,phys n i) ∧ cswRow n false (5,19) i=(true,phys n i) ∧
       cswRow n true (2,13) i=(true,mass (G n) i) ∧ cswRow n true (5,19) i=(true,mass (G n) i)) ∧
    (∀ n : Fin 5, mass (G n)=polecol n ∧ G n 0= -2*left n false*right n true ∧
       G n 4=0 ∧ G n 5=0 ∧ lam (mul N (sq n))=grav n) ∧
    (G 0=![2401/32,-30527/16,597457/32,-109648,0,0] ∧
      G 1=![2401/32,-33271/16,703297/32,-133196,0,0] ∧
      sq 1 1-sq 0 1= -823543/32 ∧ mul q (G 0)=G 1 ∧ mul (mul q q) (sq 0)=sq 1) ∧
    gen q ∧ gen (mul q q) ∧
      (∀ i : Fin 5, i=3 ∨ i=4 →
        Function.Bijective (cols ![G 0,G 1,G 2,G i]) ∧ Function.Bijective (cols ![sq 0,sq 1,sq 2,sq i]))

/-- The physical six-point quartic and its four exact orders at a centered triple cut Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.centeredCutQuartic : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (a s d : R) (X Y : Fin 3 → R),
    let u := s+d
    let v := s-d
    let cs := fun Z : Fin 3 → R => Z 0+Z 1+Z 2
    let pair := fun Z : Fin 3 → R => Z 0*Z 1+Z 1*Z 2+Z 2*Z 0
    let van := fun Z : Fin 3 → R => (Z 1-Z 0)*(Z 2-Z 0)*(Z 2-Z 1)
    let p := pair X
    let m := pair Y
    let q := -(X 0*X 1*X 2)
    let n := -(Y 0*Y 1*Y 2)
    let B := p-m+3*u*v
    let T := n*(u+v)+q*(u-v)-u*v*(u^2-v^2)
    let c := q+p*s+s^3
    let f := n-m*d-d^3
    let w := fun t l r : R => 1+t*(-l^2-u*l+(v-l)*r-a*r^2)
    let K := fun t : R => Matrix.of (fun i j : Fin 3 =>
      w t (X i) (Y (j+1))*w t (X i) (Y (j+2)))
    let N := fun t : R =>
      !![1+2*a*m*t+(a^2*m^2-a*n*v+m*v^2-2*q*u)*t^2,-v*t+(q-a^2*n)*t^2,a+(a^2*m+v^2)*t;
         -2*u+(-2*a*m*u+a*n-2*m*v-2*p*u-q)*t,1+(p+u*v)*t,-a*u-2*v;
         -2+(-2*a*m+m-p+u^2)*t,(v-u)*t,1-a]
    let G := fun t : R => t*(N t).det
    let Δ := fun (b : Fin 3 → Fin 3 → R) (t : R) (i j : Fin 3) =>
      b i j+b 0 2-b i 2-b 0 j+t*(b i j*b 0 2-b i 2*b 0 j)
    let D := fun (b : Fin 3 → Fin 3 → R) (t : R) =>
      Δ b t 1 0*Δ b t 2 1*(1+t*b 1 1)*(1+t*b 2 0) -
      Δ b t 1 1*Δ b t 2 0*(1+t*b 1 0)*(1+t*b 2 1)
    let b0 := fun i j : Fin 3 => -(X i)^2-u*X i+(v-X i)*Y j-a*Y j^2
    cs X=0 → cs Y=0 →
    (∀ (b : Fin 3 → Fin 3 → R) (t : R),
      (Matrix.of (fun i j : Fin 3 =>
        (1+t*b i (j+1))*(1+t*b i (j+2)))).det=t^2*D b t) ∧
    (∀ (l r : Fin 3 → R) (A B C E : R),
      D (fun i j : Fin 3 => l i+r j+X i*Y j*(A+Y j*B+X i*C+X i*Y j*E)) 0 =
        van X*van Y*(A*E-B*C)) ∧
    (∀ t : R, D b0 t = van X*van Y*G t) ∧
    (∀ t : R, (K t).det = van X*van Y*t^2*G t) ∧
    ∃ b h j : R,
      (∀ t : R, (N t).det = a+1+t*(b+t*(h+t*j))) ∧
      (a= -1 → b= -B ∧
        (B=0 → h= -3*T ∧
          (T=0 → j=2*(c-f)*(c+f-(p+3*s^2)*(3*s-3*d)) ∧
            ((∀ i k : Fin 3, IsUnit (X i-u-Y k) ∧ IsUnit (X i-v+Y k)) → IsUnit j)))) ∧
      ∀ t : R, IsNilpotent t →
        (IsUnit (a+1) → Ideal.span {G t}=Ideal.span {t}) ∧
        (a= -1 → IsUnit B → Ideal.span {G t}=Ideal.span {t^2}) ∧
        (a= -1 → B=0 → IsUnit T → Ideal.span {G t}=Ideal.span {t^3}) ∧
        (a= -1 → B=0 → T=0 →
          (∀ i k : Fin 3, IsUnit (X i-u-Y k) ∧ IsUnit (X i-v+Y k)) →
          Ideal.span {G t}=Ideal.span {t^4})

/-- The signed kernel on both regular six-point markings through a vanishing triple Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointTripleTensor : Prop :=
  ∀ (R : Type) [CommRing R] (x r z u s w A B C0 D E F G P Q S U V W H p q m n d t a b c e k : R),
    E+F+G+P+Q+S=2*(A+B+C0+D) →
    U=E+F+G-(A+B+C0) →
    V=E+P+Q-(A+B+D) →
    W=F+P+S-(A+C0+D) →
    H=G+Q+S-(B+C0+D) →
    A*u+B*(u*s)+C0*w+D=0 →
    E*(u*(u*s))+F*(u*w)+G*((u*s)*w)+P*u+Q*(u*s)+S*w=0 →
    s*(H*w+(U*w+V)*u)+W*w=0 →
    A*x+B*(x*r)+C0*z+D=0 →
    E*(x*(x*r))+F*(x*z)+G*((x*r)*z)+P*x+Q*(x*r)+S*z=0 →
    r*(H*z+(U*z+V)*x)+W*z=0 →
    IsUnit ((1-r)*z*(x-z)*(x-1)*(z-1)*(x*r-z)*(x*r-1)) →
    IsUnit (s*(1-s)*w*(u-w)*(u-1)*(w-1)*(u*s-w)*(u*s-1)) →
    IsUnit (B*G*C0) → IsUnit (A*B*U*F) →
    B*G*p= -A*F → B*G*q=C0*E-B*F-A*G → B*G*m=C0*P-D*F-A*S →
    B*G*n=C0*Q-D*G-B*S → B*G*d= -D*S → A*F*t=C0*E-B*F →
    A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F →
    A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)) →
    A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S) →
    A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S) → A*B*U*F*k= -B*H*D*S →
    let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
    let i3 : Fin 6 → ℕ := ![1,2,0,0,2,1]
    let i4 : Fin 6 → ℕ := ![2,1,2,1,0,0]
    let before := fun (j i : Fin 6) (l k : Fin 6 → ℕ) (v : R) =>
      if l j < k j ∧ l i < k i then v else 0
    let K := fun j i : Fin 6 =>
      -((H+before j i i3 i1 (F-A-C0)+before j i i4 i1 (P-A-D)) *
        (V+before j i i1 i3 (F-A-C0)+before j i i4 i3 (S-C0-D)) *
        (U+before j i i1 i4 (P-A-D)+before j i i3 i4 (S-C0-D)))
    let bl : Fin 6 → R :=
      ![z*(r-1)*(x-1)*(r*x-z), -z*(r-1)*(x-z)*(r*x-1), -x*(r-1)*(z-1)*(r*x-z),
      -(x-z)*(r*x-1)*(r*x-z), -x*z*(r-1)*(z-1)*(r*x-1), z*(x-1)*(r*x-1)*(r*x-z)]
    let cr : Fin 6 → R :=
      ![w*(u-1),-w*(u-w),-u*(w-1),-u*(u-w),-u*w*(w-1),u*w*(u-1)]
    let LB := (1-r)*z*(x-z)*(x-1)*(z-1)*(x*r-z)*(x*r-1)
    let LC := s*(w*(u-w)*(u-1)*(w-1))
    let l := (1-r)*(x*r-z)*(z-1)
    let j := (1-s)*(u*s-w)*(w-1)
    let Bp := fun i => (l*Ring.inverse LB)*bl i
    let Cp := fun i => (j*Ring.inverse LC)*cr i
    let bez := (x^2+x*u+u^2-a*(x+u)-c-(t*(x+u)+b)*(x*r))*(x*r+u*s-q*u-n) -
      (t*u^2+b*u+e)*(p*(x+u)+q*(x*r)+m)
    C0*((r*LB)*(Ring.inverse l)^2*(∑ i, ∑ j, Bp i*K j i*Cp j)) = A*B*U*F*bez

/-- The signed six-point inverse, two bases and the residual face over a ring with one unrestricted channel Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointTripleProduct : Prop :=
  ∀ (R : Type) [CommRing R] (A B C D E F G P M S U V W H : R),
    E+F+G+P+M+S=2*(A+B+C+D) → U=E+F+G-(A+B+C) → V=E+P+M-(A+B+D) →
    W=F+P+S-(A+C+D) → H=G+M+S-(B+C+D) →
    IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
    IsUnit P → IsUnit M → IsUnit U → IsUnit V → IsUnit W → IsUnit H →
    IsUnit (A+B+C+D) → IsUnit (E-A-B) → IsUnit (F-A-C) → IsUnit (G-B-C) →
    IsUnit (P-A-D) → IsUnit (M-B-D) → IsUnit (S-C-D) →
    IsUnit (U-A-B-C) → IsUnit (V-A-B-D) → IsUnit (W-A-C-D) → IsUnit (H-B-C-D) →
    let p := (-(A*F))*Ring.inverse (B*G)
    let q := (C*E-B*F-A*G)*Ring.inverse (B*G)
    let r := (C*P-D*F-A*S)*Ring.inverse (B*G)
    let s := (C*M-D*G-B*S)*Ring.inverse (B*G)
    let d := (-(D*S))*Ring.inverse (B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)*Ring.inverse J
    let a := (A*W+B*(U*r+H*p))*Ring.inverse J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))*Ring.inverse J
    let c := (D*W+B*(U*d+H*r))*Ring.inverse J
    let e := (H*D+B*H*s)*Ring.inverse J
    let k := (B*H*d)*Ring.inverse J
    let l := A*B*U*F
    let aa : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let bb : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
    let gg : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let ll : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C aa + Polynomial.C bb * Polynomial.X)
    let g : Polynomial (Polynomial R) := Polynomial.C gg + Polynomial.C ll * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial R)))
    ∀ (Q : Type) [CommRing Q] [Algebra R Q] (j : ((Polynomial (Polynomial R)) ⧸ I) ≃ₐ[R] Q),
    let x : Q := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : Q := j (Ideal.Quotient.mk I Polynomial.X)
    let z : Q := Ring.inverse C • (-(A • x + B • y + D • (1 : Q)))
    let m := algebraMap R Q
    let den := m H*z+(m U*z+m V)*x
    let o := -(m W*z*Ring.inverse den)
    let LB := (1-o)*z*(x-z)*(x-1)*(z-1)*(x*o-z)*(x*o-1)
    let LC := o*(z*(x-z)*(x-1)*(z-1))
    let J0 := (1-o)*(x*o-z)*(z-1)
    let vdm := (o*LB)*(Ring.inverse J0)^2
    let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
    let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
    let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
    let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
      if p j < q j ∧ p i < q i then a else 0
    let K := fun j i : Fin 6 =>
      -((H+before j i i2 i1 (F-A-C)+before j i i3 i1 (P-A-D)) *
        (V+before j i i1 i2 (F-A-C)+before j i i3 i2 (S-C-D)) *
        (U+before j i i1 i3 (P-A-D)+before j i i2 i3 (S-C-D)))
    let Bp : Fin 6 → Q := ![z*(o-1)*(x-1)*(o*x-z),-z*(o-1)*(x-z)*(o*x-1),-x*(o-1)*(z-1)*(o*x-z),
       -(x-z)*(o*x-1)*(o*x-z),-x*z*(o-1)*(z-1)*(o*x-1),z*(x-1)*(o*x-1)*(o*x-z)]
    let Cp : Fin 6 → Q := ![z*(x-1),-z*(x-z),-x*(z-1),-x*(x-z),-x*z*(z-1),x*z*(x-1)]
    let PB := fun i => (J0*Ring.inverse LB)*Bp i
    let PC := fun i => (J0*Ring.inverse LC)*Cp i
    let RB := fun b : Fin 6 → R => ∑ i, ∑ j, (b i*K j i) • PC j
    let RC := fun c : Fin 6 → R => ∑ i, ∑ j, (K j i*c j) • PB i
    A • x+B • y+C • z+D • (1:Q)=0 ∧
    E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0 ∧
    U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0 ∧
    IsUnit den ∧ y=x*o ∧ o*den+m W*z=0 ∧
    IsUnit LB ∧ IsUnit LC ∧ IsUnit J0 ∧ IsUnit vdm ∧
    let ι := algebraMap R (TensorProduct R Q Q)
    let L := (Algebra.TensorProduct.includeLeft : Q →ₐ[R] TensorProduct R Q Q)
    let J := (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R Q Q)
    let D0 := ((L x)^2+L x*J x+(J x)^2-ι a*(L x+J x)-ι c-(ι t*(L x+J x)+ι b)*L y) *
      (L y+J y-ι q*J x-ι s)-(ι t*(J x)^2+ι b*J x+ι e)*(ι p*(L x+J x)+ι q*L y+ι r)
    L ((C * Ring.inverse l) • vdm) *
      (∑ i, ∑ j, K j i • TensorProduct.tmul R (PB i) (PC j)) = D0 ∧
    ∃ nf : (Fin 6 → R) ≃ₗ[R] Q,
      (∀ w, nf w=w 0 • (1:Q)+w 1 • x+w 2 • x^2+w 3 • y+w 4 • (x*y)+w 5 • (x^2*y)) ∧
      let N := -((E • y+F • z+P • (1:Q)+G • (o*z)+M • o)*Ring.inverse z)
      let ρ := fun h => Ring.inverse (A*E*U)*nf.symm (vdm*h) 5
      let OB := fun g : Q => fun i => ρ (PB i*g)
      let OC := fun g : Q => fun j => ρ (PC j*g)
      (∀ φ : Q →ₗ[R] R, ∃! z : Q, ∀ w, ρ (z*w)=φ w) ∧
      (∀ g, RB (OB g)=g) ∧ (∀ g, RC (OC g)=g) ∧
      (∀ b, OB (RB b)=b) ∧ (∀ c, OC (RC c)=c) ∧
      (∀ b c, ρ (RB b * RC c)=∑ i, ∑ j, b i*K j i*c j) ∧
      (∀ b c, ρ (N*(RB b * RB c))=∑ i, ∑ j, b i*K j i*OC (N*RB c) j) ∧
      x*N=S • (1:Q) ∧ H*D*M*nf.symm o 5= -(A*E*U) ∧
      (∀ g, H*D^2*M*ρ (N*g)=(B*S-C*M)*nf.symm (vdm*g) 0-D*S*nf.symm (vdm*g) 3) ∧
      ∃ b : (Fin 6 → R) ≃ₗ[R] Q,
        (∀ w, b w=w 0 • N+w 1 • (1:Q)+w 2 • x+w 3 • o+w 4 • y+w 5 • (x*y)) ∧
        (∀ w, x*b w=nf ![S*w 0,w 1,w 2,w 3,w 4,w 5]) ∧
        (∀ w, N*nf w=b ![w 0,S*w 1,S*w 2,S*w 3,S*w 4,S*w 5]) ∧
        (S=0 → ∃ φ : Q →ₐ[R] R,
          (∀ h, φ h=nf.symm h 0) ∧ (∀ h, N*h=φ h • N) ∧
          (∀ h, φ h=0 ↔ ∃ j, h=x*j) ∧ (∀ h, x*h=0 ↔ ∃ t : R, h=t • N) ∧
          φ x=0 ∧ φ y=0 ∧ C*φ z= -D ∧ H*φ o= -W ∧
          ∀ h, D*H*(H+W)*(D+C)*ρ (N*h)=W*C*φ h)

/-- Every separated polar coefficient and the two cyclic measurements determining a ramified product Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.separatedPoleTrace : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (_ : 0 < e)
    (A : PowerSeries K →ₗ[K] PowerSeries K)
    (a : K) (_ : a ≠ 0) (d r : PowerSeries K) (_ : d * r = 1) (_ : PowerSeries.coeff 0 d = 1),
    let t : PowerSeries K := PowerSeries.X
    let x : PowerSeries K := t * d
    let N : PowerSeries K := PowerSeries.C a * t^(e-1) * r
    (∀ f : PowerSeries K, A (t^e * f) = t * A f) →
    PowerSeries.coeff 0 (A (t^(e-1))) ≠ 0 →
    ∃ w : PowerSeries K, IsUnit w ∧
      PowerSeries.coeff 0 w = a / (e : K) * PowerSeries.coeff 0 (A (t^(e-1))) ∧
      (∀ (j : ℕ), j < e → ∀ f : PowerSeries K,
        PowerSeries.coeff j (w * f) =
          a / (e : K) * PowerSeries.coeff 0 (A (x^(e-1-j) * r^(e-j) * f))) ∧
      (∀ ζ : K, IsPrimitiveRoot ζ e → ∀ v : PowerSeries K,
        (∀ f : PowerSeries K,
          ∑ i ∈ Finset.range e, PowerSeries.rescale (ζ^i) (v * f) =
            PowerSeries.mk (fun k : ℕ => if e ∣ k then PowerSeries.coeff (k/e) (A (N*f)) else 0))
          ↔ v = w) ∧
      (∀ c : PowerSeries K, IsUnit c → ∀ f g h : PowerSeries K,
        t^e ∣ h * (w * (c*c)) - (w * (c*f)) * (w * (c*g)) ↔ t^e ∣ h - w * (f*g)) ∧
      (∀ c b h : PowerSeries K, IsUnit c → IsUnit b →
        ∃ P : Polynomial K,
          t^e ∣ h - Polynomial.aeval (t * (b*c⁻¹)) P * c ∧
          ∀ σ : PowerSeries K →ₐ[K] PowerSeries K, t ∣ σ t →
            ∀ u g : PowerSeries K,
            (∃ z : PowerSeries K, u * (σ (t*b)*g) = z * (u * (σ c*g))) ∧
            ∀ z : PowerSeries K, t^e ∣ u * (σ (t*b)*g) - z * (u * (σ c*g)) →
              t^e ∣ u * (g*σ h) - Polynomial.aeval z P * (u * (σ c*g)))

/-- The prime ideal of the closure of the Laurent chart from a unimodular ray and divisor matrix Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.coxLaurentChart : Prop :=
  ∀ (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
      (M : Matrix (D ⊕ I) (D ⊕ I) ℤ) (J : I → Finset (D → ℤ)) (c : I → (D → ℤ) → ℂ),
    let E := D ⊕ I
    let w := fun (m : D → ℤ) (e : E) => ∑ d : D, m d * M (.inl d) e
    let p := fun (i : I) m e => (w m e + M (.inr i) e).toNat
    let H := fun i : I => ∑ m ∈ J i, MvPolynomial.C (c i m) *
      ∏ e : E, (MvPolynomial.X e : MvPolynomial E ℂ) ^ (p i m e)
    let L := Ideal.span (Set.range (fun i : I => H i - 1))
    let f := fun (t : D → ℂ) i => ∑ m ∈ J i, c i m * ∏ d : D, t d ^ (m d)
    let γ := fun t => Sum.elim t (fun i => (f t i)⁻¹)
    let φ := fun (t : D → ℂ) (e : E) => ∏ j : E, γ t j ^ (M⁻¹ e j)
    let pts : Set (E → ℂ) := φ '' {t | (∀ d, t d ≠ 0) ∧ ∀ i, f t i ≠ 0}
    let U := MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ pts)
    let P := fun i => convexHull ℝ ((fun m : D → ℤ => fun d => (m d : ℝ)) '' (↑(J i) : Set (D → ℤ)))
    (M.det = 1 ∨ M.det = -1) →
    (∀ i : I, ∀ m ∈ J i, c i m ≠ 0) →
    (∀ (i : I) (e : E), IsLeast ((fun x : D → ℝ => ∑ d : D, x d * M (.inl d) e) '' P i) (-(M (.inr i) e : ℝ))) →
    L.IsPrime ∧
    (∀ g : MvPolynomial E ℂ, (∃ n : ℕ, (∏ e : E, MvPolynomial.X e)^n * g ∈ L) ↔ g ∈ L) ∧
    MvPolynomial.vanishingIdeal ℂ U = L

/-- From arbitrary conserving six-point null matrices to the exact four possible marked lengths at a physical triple cut Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.physicalCutLength : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (P : Fin 6 → Matrix (Fin 2) (Fin 2) R),
    let S := fun i j : Fin 6 => (P i+P j).det
    let Q := fun i j : Fin 6 => (P i+P j+P 5).det
    let sol := fun (x : R) (h : R × R) =>
      let r := h.1
      let z := h.2
      let y := x*r
      S 1 5*x+S 2 5*y+S 3 5*z+S 4 5=0 ∧
      Q 1 2*x*y+Q 1 3*x*z+Q 2 3*y*z+Q 1 4*x+Q 2 4*y+Q 3 4*z=0 ∧
      r*(S 0 1*z+(S 0 4*z+S 0 3)*x)+S 0 2*z=0
    let lengthAt := fun e : ℕ => ∀ x : R, IsNilpotent x →
      ((∃ h, sol x h) ↔ x^e=0) ∧
      (∀ h, sol x h → IsUnit h.1 ∧ IsUnit (h.1-1) ∧ IsUnit h.2 ∧ IsUnit (h.2-1) ∧
        ∀ k, sol x k → k=h)
    let mom := fun k l h : R => !![k*l*h,k*l;k*h,k]
    let centered := fun (a u v : R) (X Y A B : Fin 3 → R) =>
      let L := fun i : Fin 3 => mom (A i) (X i) (X i)
      let U := fun i : Fin 3 => mom (B i) (u+Y i) (v+a*Y i)
      let D : Fin 6 → Matrix (Fin 2) (Fin 2) R := ![L 0,L 1,L 2,U 0,U 1,U 2]
      X 0+X 1+X 2=0 ∧ Y 0+Y 1+Y 2=0 ∧
      (∀ i, A i*(X i-X (i+1))*(X i-X (i+2))=1) ∧
      (∀ i, a*B i*(Y i-Y (i+1))*(Y i-Y (i+2))= -1) ∧
      ∃ M N : Matrix (Fin 2) (Fin 2) R, IsUnit (M.det*N.det) ∧
        ∀ i, D i=M*P i*Matrix.transpose N
    let pair := fun Z : Fin 3 → R => Z 0*Z 1+Z 1*Z 2+Z 2*Z 0
    let sep := fun (u v : R) (X Y : Fin 3 → R) =>
      ∀ i k, IsUnit (X i-u-Y k) ∧ IsUnit (X i-v+Y k)
    (∀ [IsLocalRing R], (∑ i, P i)=0 → (∀ i, (P i).det=0) →
      (P 0+P 1+P 2).det=0 → (∀ i j, i≠j → IsUnit (S i j)) →
      ∃ (a u v : R) (X Y A B : Fin 3 → R),
        centered a u v X Y A B ∧ IsUnit a ∧ (a= -1 → sep u v X Y)) ∧
    ∀ (a u v : R) (X Y A B : Fin 3 → R), centered a u v X Y A B →
      let b := pair X-pair Y+3*u*v
      let c := -(Y 0*Y 1*Y 2)*(u+v)+(-(X 0*X 1*X 2))*(u-v)-u*v*(u^2-v^2)
      (IsUnit (a+1) → lengthAt 1) ∧
      (a= -1 → IsUnit b → lengthAt 2) ∧
      (a= -1 → b=0 → IsUnit c → lengthAt 3) ∧
      (a= -1 → b=0 → c=0 → sep u v X Y → lengthAt 4)

/-- Direct six-gluon Pfaffians and pure-helicity contractions on the length-four marked factor Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.markedQuarticPfaffians : Prop :=
  let l : ℕ → ℚ := fun i => [-1,0,1,3/7,4/7,5/7].getD i 0
  let r : ℕ → ℚ := fun i => [-1,0,1,5/7,4/7,3/7].getD i 0
  let k : ℕ → ℚ := fun i => [1/2,-1,1/2,49/2,-49,49/2].getD i 0
  let p := fun i => ((l i,(1:ℚ)),k i*r i,k i)
  let P : (ℚ × ℚ) × ℚ × ℚ := ((1,0),1,0)
  let M : (ℚ × ℚ) × ℚ × ℚ := ((1,0),-1,0)
  let w : ℚ × ℚ := (2,1)
  let det := fun a b : ℚ × ℚ => a.1*b.2-a.2*b.1
  let b := fun u v : (ℚ × ℚ) × ℚ × ℚ => det u.1 v.1*det u.2 v.2
  let pol := fun u : (ℚ × ℚ) × ℚ × ℚ => fun neg : Bool =>
    if neg then (u.1,w.1/det u.2 w,w.2/det u.2 w)
    else ((w.1/det w u.1,w.2/det w u.1),u.2)
  let unit := fun q : ℚ => (q,(0:ℚ),(0:ℚ),(0:ℚ))
  let sc := fun q : ℚ => fun a : ℚ × ℚ × ℚ × ℚ =>
    (q*a.1,q*a.2.1,q*a.2.2.1,q*a.2.2.2)
  let m := fun a c : ℚ × ℚ × ℚ × ℚ =>
    (a.1*c.1,a.1*c.2.1+a.2.1*c.1,
     a.1*c.2.2.1+a.2.1*c.2.1+a.2.2.1*c.1,
     a.1*c.2.2.2+a.2.1*c.2.2.1+a.2.2.1*c.2.1+a.2.2.2*c.1)
  let inv := fun a : ℚ × ℚ × ℚ × ℚ =>
    let u := 1/a.1
    let v := -(a.2.1*u)/a.1
    let h := -(a.2.1*v+a.2.2.1*u)/a.1
    (u,v,h,-(a.2.1*h+a.2.2.1*v+a.2.2.2*u)/a.1)
  let sectionAt := fun (n : ℕ) (q e : ℕ → (ℚ × ℚ) × ℚ × ℚ)
      (Z : List (ℚ × ℚ × ℚ × ℚ)) (u x : ℚ × ℚ × ℚ × ℚ) =>
    let inside := fun i : ℕ => n == 6 && i < 3
    let z := fun i => Z.getD i 0
    let t := fun i => [0,unit 1,u].getD i 0
    let gap := fun i j =>
      if inside i && inside j then t i-t j else z i-z j
    let labels := List.range (n-1)
    let ok := labels.all fun i => labels.all fun j => i == j || (gap i j).1 != 0
    let lab := fun i : ℕ => if i<n-2 then i+1 else i-(n-2)
    let inner := fun i => inside (lab i)
    let V := fun i => if i<n-2 then q (lab i) else e (lab i)
    let K := fun i j =>
      let a := lab i
      let d := lab j
      if d == n-1 then unit (-b (V i) (V j))
      else if a != d then sc (b (V i) (V j)) (inv (gap a d))
      else ((labels.erase a).map fun f =>
        let o := sc (b (e a) (q f)) (inv (gap a f))
        if inside a && !(inside f) then m x o else o).sum
    let pf := Nat.rec (motive := fun _ => List ℕ → ℚ × ℚ × ℚ × ℚ) (fun _ => unit 1)
      (fun _ prev L =>
        let i := L.headD 0
        let R := L.drop 1
        let even := (L.filter inner).length%2 == 0
        (R.zipIdx.map fun (j,s) =>
          let a := K i j
          if a == 0 then 0 else
            let d := if even && inner i != inner j then m x a else a
            let c := m d (prev (R.eraseIdx s))
            if s%2=0 then c else -c).sum) (n-1)
    let D := (List.range (n-2)).foldl (fun y i => m y (gap i (i+1))) (unit 1)
    (ok,sc (if n=6 then -1/2 else 1/2) (m D (pf (List.range (2*n-2)))))
  let T : ℚ × ℚ × ℚ × ℚ := (0,1,0,0)
  let U : ℚ × ℚ × ℚ × ℚ := (2,-2,254/7,-1298/49)
  let Z : ℚ × ℚ × ℚ × ℚ := (1/2,-1/14,-4/49,508/343)
  let gauge := fun a : ℕ => fun i : ℕ => pol (p i) (i == 0 || i == 1 || i == a)
  let parent := fun a => sectionAt 6 p (gauge a) [0,T,m T U,Z,unit 1] U T
  let A := parent 3
  let B := parent 4
  let lower := fun a =>
    let L := fun n => sectionAt 4 (fun i => if i == 3 then M else p i)
      (fun i => if i == 3 then pol M n else gauge a i) [0,unit 1,unit 2] 0 0
    let R := fun n => sectionAt 4 (fun i => if i == 0 then P else p (i+2))
      (fun i => if i == 0 then pol P n else gauge a (i+2)) [0,unit (1/2),unit 1] 0 0
    let J := -b (p 0) (p 2)/4-b (p 1) (p 2)
    let K := -4*b P (p 3)-4*b (p 3) (p 4)
    let v := (L false).2.1
    let u := (R true).2.1
    L true=(true,0) ∧ R false=(true,0) ∧
    L false=(true,unit (1/8)) ∧ R true=(true,unit (-2401/8)) ∧
    J=1/4 ∧ K= -196 ∧ -2*v*u=(parent a).2.1 ∧
    -(v^2)/J= -1/16 ∧ -(16*u^2)/K=117649/16 ∧
    4*(-(v^2)/J)*(-(16*u^2)/K)= -117649/64 ∧
    16*(parent a).2.1^2/(J*K)= -117649/64
  (((List.range 6).map p ++ [P,M]).all fun v => det v.2 w * det w v.1 != 0) = true ∧
  b (pol M true) (pol P true)=0 ∧ b (pol M false) (pol P false)=0 ∧
  b (pol M true) (pol P false)/2= -1/2 ∧ b (pol M false) (pol P true)/2= -1/2 ∧
  A=(true,2401/32,-30527/16,597457/32,-109648) ∧
  B=(true,2401/32,-33271/16,703297/32,-133196) ∧
  lower 3 ∧ lower 4 ∧
  m B.2 (inv A.2)=(1,-16/7,-688/49,-35024/343) ∧
  (m B.2 B.2 - m A.2 A.2).2.1= -823543/32

/-- The physical channel determinant and exact loss of the alternating cyclic measurements Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.conicBlindMoment : Prop :=
  ∀ (R : Type) [CommRing R] (x y r s u v : Fin 3 → R) (z a b c : R),
  let q := fun i : Fin 3 => r (i+1)*s (i+2)-r (i+2)*s (i+1)
  let sq := fun h k : Fin 3 → R =>
    Matrix.of fun i : Fin 3 => ![h i^2,h i*k i,k i^2]
  let L := Matrix.of fun i : Fin 3 => ![q i*x i,q i*y i,q i^2]
  let F := (Matrix.fromBlocks L (sq x y) 0 (sq u v)).det
  let d := fun i j : Fin 3 => u i*v j-u j*v i
  let w := q 0*q 1*q 2*d 0 1*d 0 2*d 1 2
  let p := fun h k : Fin 3 → R => h 0*k 0+h 1*k 1+h 2*k 2
  let S := p x r*p y s-p x s*p y r
  let M := fun h : Fin 4 → R =>
    ![h 1,h 2,h 3,-(z*F*h 0+a*h 1+b*h 2+c*h 3)]
  let J := fun t : Fin 4 → R => t 3+a*t 0+b*t 1+c*t 2
  F=w*S ∧
  (IsUnit (z*w) →
    (∀ h k : Fin 4 → R, M h=M k ↔
      h 1=k 1 ∧ h 2=k 2 ∧ h 3=k 3 ∧ S*(h 0-k 0)=0) ∧
    (∀ t : Fin 4 → R, (∃ h : Fin 4 → R, M h=t) ↔ S ∣ J t) ∧
    (∀ h : Fin 4 → R, J (M h)= -(z*w)*S*h 0))

/-- The represented six-point marked scheme, signed ordered inverse and exact loss of ordinary products on the face Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointSignedMarkedProduct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (σ : Fin 6 → Fin 6 → K),
    (∀ i j : Fin 6, σ i j = σ j i) → (∀ i : Fin 6, σ i i = 0) →
    (∀ i : Fin 6, ∑ j : Fin 6, σ i j = 0) →
    (∀ i j : Fin 6, i < j → σ i j ≠ 0) →
    (∀ i j k : Fin 6, i < j → j < k → (i,j,k) ≠ (0,1,2) → (i,j,k) ≠ (3,4,5) → σ i j + σ i k + σ j k ≠ 0) →
    let A := σ 1 5
    let B := σ 2 5
    let C := σ 3 5
    let D := σ 4 5
    let E := σ 1 2 + σ 1 5 + σ 2 5
    let F := σ 1 3 + σ 1 5 + σ 3 5
    let G := σ 2 3 + σ 2 5 + σ 3 5
    let P := σ 1 4 + σ 1 5 + σ 4 5
    let Q := σ 2 4 + σ 2 5 + σ 4 5
    let S := σ 3 4 + σ 3 5 + σ 4 5
    let U := σ 0 4
    let V := σ 0 3
    let W := σ 0 2
    let H := σ 0 1
    let p := (-(A*F))/(B*G)
    let q := (C*E-B*F-A*G)/(B*G)
    let r := (C*P-D*F-A*S)/(B*G)
    let s := (C*Q-D*G-B*S)/(B*G)
    let d := (-(D*S))/(B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)/J
    let a := (A*W+B*(U*r+H*p))/J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))/J
    let c := (D*W+B*(U*d+H*r))/J
    let e := (H*D+B*H*s)/J
    let k := (B*H*d)/J
    let f0 : Polynomial K := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let f1 : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C s
    let g0 : Polynomial K := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let g1 : Polynomial K := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial K) := Polynomial.X^2 - (Polynomial.C f0 + Polynomial.C f1 * Polynomial.X)
    let g : Polynomial (Polynomial K) := Polynomial.C g0 + Polynomial.C g1 * Polynomial.X
    let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial K)))
    let T : Type := Polynomial (Polynomial K) ⧸ I
    let x : T := Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    let y : T := Ideal.Quotient.mk I Polynomial.X
    let z := -(C⁻¹ • (A • x+B • y+D • (1:T)))
    let ι : K →+* T := algebraMap K T
    let L := (ι U*z+ι V)*x+ι H*z
    let v := -(ι W*z*Ring.inverse L)
    let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
    let R := (1-v)*(y-z)*(z-1)
    let N := -((ι E*y+ι F*z+ι P+v*(ι G*z+ι Q))*Ring.inverse z)
    let Jreg := Z * Ring.inverse R ^ 2
    let db : Fin 6 → T := ![(x-z)*(z-1)*(1-y),(x-1)*(1-z)*(z-y),
      z*(z-x)*(x-1)*(1-y),z*(z-1)*(1-x)*(1-v),(1-x)*(x-z)*(z-y),(1-z)*(z-x)*(1-v)]
    let dc : Fin 6 → T := ![v*(x-z)*(z-1),v*(x-1)*(1-z),
      v*z*(z-x)*(x-1),v*z*(z-1)*(1-x),v*(1-x)*(x-z),v*(1-z)*(z-x)]
    let nb : Fin 6 → T := ![1,1,x,1,x,1]
    let nc : Fin 6 → T := ![1,1,x,x,x,x]
    let PB := fun i : Fin 6 => (nb i*R)*Ring.inverse (db i)
    let PC := fun i : Fin 6 => (nc i*R)*Ring.inverse (dc i)
    let rank : Fin 6 → Fin 3 → ℕ := ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]
    let pre := fun i j : Fin 6 => fun l h : Fin 3 => fun w : K =>
      if rank i l < rank i h ∧ rank j l < rank j h then w else 0
    let M := fun j i : Fin 6 =>
      -((H + pre i j 1 0 (σ 1 3) + pre i j 2 0 (σ 1 4)) *
        (V + pre i j 0 1 (σ 1 3) + pre i j 2 1 (σ 3 4)) *
        (U + pre i j 0 2 (σ 1 4) + pre i j 1 2 (σ 3 4)))
    (∀ (R : Type) [CommRing R] [Algebra K R] (x v z : R),
      let ι : K →+* R := algebraMap K R
      let y := x*v
      let L := (ι U*z+ι V)*x+ι H*z
      let Z := v*z*(1-v)*(x-z)*(y-z)*(x-1)*(y-1)*(z-1)
      let h1 := ι A*x+ι B*y+ι C*z+ι D
      let h2 := ι E*(x*y)+ι F*(x*z)+ι G*(y*z)+ι P*x+ι Q*y+ι S*z
      let h3 := L*v+ι W*z
      let d1 := (1-v)*(x-z)*(x-1)
      let d2 := v*(v-1)*(y-z)*(y-1)
      let d3 := z*(z-x)*(z-y)*(z-1)
      let F1 := -ι H-(ι E-ι A-ι B)*Ring.inverse (1-v)-
        x*((ι F-ι A-ι C)*Ring.inverse (x-z)+(ι P-ι A-ι D)*Ring.inverse (x-1))
      let F2 := -(ι W*Ring.inverse v)-(ι E-ι A-ι B)*Ring.inverse (v-1)-
        x*((ι G-ι B-ι C)*Ring.inverse (y-z)+(ι Q-ι B-ι D)*Ring.inverse (y-1))
      let F3 := -(ι V*Ring.inverse z)-(ι F-ι A-ι C)*Ring.inverse (z-x)-
        (ι G-ι B-ι C)*Ring.inverse (z-y)-(ι S-ι C-ι D)*Ring.inverse (z-1)
      let det := x*((-v)*x+z)+(x*v^2*x-z^2)+(v*z^2-x*v^2*z)
      IsUnit Z →
        d1*F1=x*h1-h2+h3 ∧ d2*F2=x*v^2*h1-v*h2+h3 ∧
        d3*F3=z^2*h1-z*h2+x*h3 ∧ Z*det=d1*d2*d3 ∧
        ((F1=0 ∧ F2=0 ∧ F3=0) ↔
          (h1=0 ∧ h2=0 ∧ h3=0 ∧ IsUnit L ∧ v= -(ι W*z*Ring.inverse L)))) ∧
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (u w l : Y),
      (A • u+B • w+C • l+D • (1:Y)=0 ∧
       E • (u*w)+F • (u*l)+G • (w*l)+P • u+Q • w+S • l=0 ∧
       U • (u*w*l)+V • (u*w)+W • (u*l)+H • (w*l)=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ y = w ∧ ψ z = l) ∧
    (∀ (Y : Type) [CommRing Y] [Algebra K Y] (u o l : Y),
      let m := algebraMap K Y
      (m A*u+m B*(u*o)+m C*l+m D = 0 ∧
       m E*(u*(u*o))+m F*(u*l)+m G*((u*o)*l)+m P*u+m Q*(u*o)+m S*l=0 ∧
       ((m U*l+m V)*u+m H*l)*o+m W*l=0) ↔
      ∃! ψ : T →ₐ[K] Y, ψ x = u ∧ ψ v = o ∧ ψ z = l) ∧
    IsUnit L ∧ y=x*v ∧ IsUnit Z ∧ IsUnit R ∧ IsUnit Jreg ∧ x*N=ι S ∧
    (∀ i : Fin 6, IsUnit (db i) ∧ IsUnit (dc i) ∧
      db i * PB i = nb i*R ∧ dc i * PC i = nc i*R) ∧
    ∃ nf : (Fin 6 → K) ≃ₗ[K] T,
      (∀ w : Fin 6 → K, nf w = w 0 • (1:T) + w 1 • x + w 2 • x^2 +
        (w 3 • (1:T) + w 4 • x + w 5 • x^2)*y) ∧
      let ρ := fun g : T => nf.symm (Jreg*g) 5 / (A*E*U)
      let ObsB := fun g : T => fun j : Fin 6 => ρ (PB j*g)
      let ObsC := fun g : T => fun j : Fin 6 => ρ (PC j*g)
      let GB := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w j) • PC k
      let GC := fun w : Fin 6 → K => ∑ j : Fin 6, ∑ k : Fin 6, (M k j * w k) • PB j
      let χ := (1/H+1/(E-A-B))*(1/D+1/(S-C-D))
      let pole := fun b : Fin 6 → K => fun j : Fin 6 => ρ (N*(PC j*GB b))
      (∀ g : T, (∀ f : T, ρ (g*f)=0) → g=0) ∧
      Function.Bijective ObsB ∧ Function.Bijective ObsC ∧
      (S = 0 →
        let B0 := (x^2-ι a*x-ι c-(ι t*x+ι b)*y)*(y-ι s)-ι e*(ι p*x+ι q*y+ι r)
        (ι C)^2 * (-(z*L)*N) = (ι A*ι B*ι U*ι F)*B0 ∧
        ∃ φ : T →ₐ[K] K,
        φ x = 0 ∧ φ y = 0 ∧ φ z = -D/C ∧ φ v = -W/H ∧
        (∀ h : T, φ h = 0 ↔ ∃ j : T, h = x*j) ∧
        χ ≠ 0 ∧ N ≠ 0 ∧ (∀ h : T, x*h = 0 ↔ ∃ a : K, h = a • N) ∧
        (∀ h j : T, ρ (N*(h*j)) = χ * φ h * φ j) ∧
        (N^2 = 0 ↔ φ N = 0) ∧
        (∀ g h : T, (ObsC (N*g) = ObsC (N*h) ↔ φ g = φ h)) ∧
        (∀ g h : T, ∃ a b : T, ObsC (N*a) = ObsC (N*g) ∧
          ObsC (N*b) = ObsC (N*h) ∧ a*b ≠ g*h)) ∧
      (∀ (Y : Type) [CommRing Y] [Algebra K Y] (l h : T →ₐ[K] Y),
        let i := algebraMap K Y
        let Bez := ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
          (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
          (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
        l Jreg * (∑ j : Fin 6, ∑ k : Fin 6, M k j • (l (PB j) * h (PC k))) =
          (A*B*U*F/C) • Bez) ∧
      ((∀ g : T, GB (ObsB g) = g ∧ GC (ObsC g) = g) ∧
        (∀ u v : Fin 6 → K, ObsB (GB u) = u ∧ ObsC (GC v) = v ∧
          ρ (GB u * GC v) = ∑ j : Fin 6, ∑ k : Fin 6, M k j * u j * v k) ∧
        (∀ u w : Fin 6 → K,
          ρ (N*(GB u * GB w)) = ∑ i : Fin 6, ∑ j : Fin 6, M j i * u i * pole w j))

/-- Directed six-gluon measurements and the parent Pfaffian give the same fourfold marked section Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticParentReadout : Prop :=
  let V := Fin 6 → ℚ
  let l : V := ![-1,0,1,3/7,4/7,5/7]
  let r : V := ![-1,0,1,5/7,4/7,3/7]
  let k : V := ![1/2,-1,1/2,49/2,-49,49/2]
  let a := fun i => (l i,(1:ℚ))
  let b := fun i => (k i*r i,k i)
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let p : Fin 6 → List (Fin 6) := ![[1,3,4],[1,4,3],[3,1,4],[3,4,1],[4,1,3],[4,3,1]]
  let neg : Fin 5 → List (Fin 6) := ![[0,1,3],[0,1,4],[0,1,5],[0,2,3],[1,2,3]]
  let dot := fun f g : V => f 0*g 0+f 1*g 1+f 2*g 2+f 3*g 3+f 4*g 4+f 5*g 5
  let e : V := ![1,0,0,0,1,1]
  let X : V := ![0,1,0,0,-7/33,7/55]
  let Y : V := ![0,2,-2,254/7,7/22,-7/11]
  let Z : V := ![1/2,-1/14,-4/49,508/343,6/11,5/11]
  let T : V := ![2,-2,254/7,-1298/49,-3/2,-5]
  let N : V := ![0,0,0,31680/49,0,0]
  let mul := fun u v : V =>
    ![u 0*v 0,u 0*v 1+u 1*v 0,u 0*v 2+u 1*v 1+u 2*v 0,
      u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0,u 4*v 4,u 5*v 5]
  let unit := fun v : V => v 0 ≠ 0 ∧ v 4 ≠ 0 ∧ v 5 ≠ 0
  let p0 : V := ![-4,-24,2292/49,144304/343,484/125,121/432]
  let lam := fun g : V => dot ![-281/56595,94/8085,-1/3465,-1/1980,48/3773,-5/3773] g
  let mark : Fin 6 → V := ![0,X,Y,Z,e,0]
  let inner : Fin 6 → V := ![0,e,T,0,0,0]
  let path := fun (w : List (Fin 6)) (d : ℕ) (b0 : V) =>
    let edges := List.zip w (w.drop 1)
    let inside := fun ij : Fin 6 × Fin 6 => ij.1 < 3 && ij.2 < 3
    let count := (edges.filter inside).length
    let gaps := edges.map fun ij =>
      let z := if inside ij then inner else mark
      z ij.1-z ij.2
    let h := gaps.foldl mul p0
    count ≤ d ∧ d ≤ count+1 ∧ unit h ∧ mul h b0= -(if d=count then e else X)
  let row := fun (n : Fin 5) (pole : Bool) (η : ℚ × ℚ) (i : Fin 6) =>
    let w := 0::(p i ++ if pole then [5,2] else [2,5])
    let red := fun L : List (Fin 6) => L.filter fun j => (neg n).contains j
    let cuts := ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun c => (red c.1).length == 1
    let terms := cuts.map fun c =>
      let I := c.1
      let J := c.2
      let col := fun e : ℚ × ℚ =>
        (I.map fun j => ((a j).1*((b j).1*e.1+(b j).2*e.2),(b j).1*e.1+(b j).2*e.2)).sum
      let v := col η
      let ch := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((red I).getD 0 0)) v * det (a ((red J).getD 0 0)) (a ((red J).getD 1 0))
      let den := cyc I*cyc J
      ((red J).length == 2 && den != 0 && (pole || ch != 0),
        if pole then (if ch=0 then num^4/den else 0) else num^4/(ch*den))
    (terms.all Prod.fst,-(terms.map Prod.snd).sum/2)
  let parent :=
    let l : ℕ → ℚ := fun i => [-1,0,1,3/7,4/7,5/7].getD i 0
    let r : ℕ → ℚ := fun i => [-1,0,1,5/7,4/7,3/7].getD i 0
    let k : ℕ → ℚ := fun i => [1/2,-1,1/2,49/2,-49,49/2].getD i 0
    let p := fun i => ((l i,(1:ℚ)),k i*r i,k i)
    let w : ℚ × ℚ := (2,1)
    let det := fun a b : ℚ × ℚ => a.1*b.2-a.2*b.1
    let b := fun u v : (ℚ × ℚ) × ℚ × ℚ => det u.1 v.1*det u.2 v.2
    let pol := fun u : (ℚ × ℚ) × ℚ × ℚ => fun neg : Bool =>
      if neg then (u.1,w.1/det u.2 w,w.2/det u.2 w)
      else ((w.1/det w u.1,w.2/det w u.1),u.2)
    let unit := fun q : ℚ => (q,(0:ℚ),(0:ℚ),(0:ℚ))
    let sc := fun q : ℚ => fun a : ℚ × ℚ × ℚ × ℚ =>
      (q*a.1,q*a.2.1,q*a.2.2.1,q*a.2.2.2)
    let m := fun a c : ℚ × ℚ × ℚ × ℚ =>
      (a.1*c.1,a.1*c.2.1+a.2.1*c.1,
       a.1*c.2.2.1+a.2.1*c.2.1+a.2.2.1*c.1,
       a.1*c.2.2.2+a.2.1*c.2.2.1+a.2.2.1*c.2.1+a.2.2.2*c.1)
    let inv := fun a : ℚ × ℚ × ℚ × ℚ =>
      let u := 1/a.1
      let v := -(a.2.1*u)/a.1
      let h := -(a.2.1*v+a.2.2.1*u)/a.1
      (u,v,h,-(a.2.1*h+a.2.2.1*v+a.2.2.2*u)/a.1)
    let sectionAt := fun (n : ℕ) (q e : ℕ → (ℚ × ℚ) × ℚ × ℚ)
        (Z : List (ℚ × ℚ × ℚ × ℚ)) (u x : ℚ × ℚ × ℚ × ℚ) =>
      let inside := fun i : ℕ => n == 6 && i < 3
      let z := fun i => Z.getD i 0
      let t := fun i => [0,unit 1,u].getD i 0
      let gap := fun i j =>
        if inside i && inside j then t i-t j else z i-z j
      let labels := List.range (n-1)
      let ok := labels.all fun i => labels.all fun j => i == j || (gap i j).1 != 0
      let lab := fun i : ℕ => if i<n-2 then i+1 else i-(n-2)
      let inner := fun i => inside (lab i)
      let V := fun i => if i<n-2 then q (lab i) else e (lab i)
      let K := fun i j =>
        let a := lab i
        let d := lab j
        if d == n-1 then unit (-b (V i) (V j))
        else if a != d then sc (b (V i) (V j)) (inv (gap a d))
        else ((labels.erase a).map fun f =>
          let o := sc (b (e a) (q f)) (inv (gap a f))
          if inside a && !(inside f) then m x o else o).sum
      let pf := Nat.rec (motive := fun _ => List ℕ → ℚ × ℚ × ℚ × ℚ) (fun _ => unit 1)
        (fun _ prev L =>
          let i := L.headD 0
          let R := L.drop 1
          let even := (L.filter inner).length%2 == 0
          (R.zipIdx.map fun (j,s) =>
            let a := K i j
            if a == 0 then 0 else
              let d := if even && inner i != inner j then m x a else a
              let c := m d (prev (R.eraseIdx s))
              if s%2=0 then c else -c).sum) (n-1)
      let D := (List.range (n-2)).foldl (fun y i => m y (gap i (i+1))) (unit 1)
      (ok,sc (if n=6 then -1/2 else 1/2) (m D (pf (List.range (2*n-2)))))
    let T : ℚ × ℚ × ℚ × ℚ := (0,1,0,0)
    let U : ℚ × ℚ × ℚ × ℚ := (2,-2,254/7,-1298/49)
    let Z : ℚ × ℚ × ℚ × ℚ := (1/2,-1/14,-4/49,508/343)
    let gauge := fun a : ℕ => fun i : ℕ => pol (p i) (i == 0 || i == 1 || i == a)
    fun a => sectionAt 6 p (gauge a) [0,T,m T U,Z,unit 1] U T
  let lift := fun u : ℚ × ℚ × ℚ × ℚ => (![u.1,u.2.1,u.2.2.1,u.2.2.2,0,0] : V)
  let d := fun n : Fin 2 => lift (parent (3+n.val)).2
  let frame := fun B : Fin 6 → V => ∀ i, path (0::(p i ++ [2])) 1 (B i)
  ∃ B : Fin 6 → V, frame B ∧ (∀ D, frame D → D=B) ∧
    (∀ (n : Fin 2) (η : ℚ × ℚ), η=(2,13) ∨ η=(5,19) →
      (parent (3+n.val)).1=true ∧
      (∀ g : V, (∀ i, row n.castSucc.castSucc.castSucc false η i =
        (true,lam (mul (B i) g))) ↔ g=d n) ∧
      (∀ i, row n.castSucc.castSucc.castSucc true η i =
        (true,(![49/4,-49/8,0,0,0,0] : V) i))) ∧
    (∀ i j, lam (mul N (mul (d i) (d j)))= -117649/64 ∧
      lam (mul (d i) (d j)) =
        if i=j then (if i=0 then 1563051/40 else 1064504959/21120) else 1126724473/25344) ∧
    mul (d 1) (d 1) 1 - mul (d 0) (d 0) 1 = -823543/32

/-- Identifying the direct parent Pfaffian and its square by the six ordered measurements at the double point Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.ramifiedParentReadout : Prop :=
  let ordered := fun q : (ℚ × ℚ → List (Bool × ℚ)) → (Fin 6 → ℚ) → Prop =>
    let l : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
    let r : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
    let k : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
    let ar := fun i => (l i,(1:ℚ))
    let br := fun i => (k i*r i,k i)
    let words : List (List (Fin 6)) := [[0,1,3,4,2,5],[0,1,4,3,2,5],
      [0,3,1,4,2,5],[0,3,4,1,2,5],[0,4,1,3,2,5],[0,4,3,1,2,5]]
    let neg := fun i : Fin 6 => i == 0 || i == 1 || i == 3
    let cuts := fun w : List (Fin 6) =>
      ((List.range 6).flatMap fun j =>
        let h := w.drop j ++ w.take j
        [2,3,4].map fun d => (h.take d,h.drop d)).filter fun uv =>
        (uv.1.filter neg).length == 1
    let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
    let row := fun (a b : Fin 6 → ℚ × ℚ) (η : ℚ × ℚ) (c : ℚ) (w : List (Fin 6)) =>
      let terms := (cuts w).map fun uv =>
        let I := uv.1
        let J := uv.2
        let col := fun (e : ℚ × ℚ) =>
          (I.map fun i => ((a i).1*((b i).1*e.1+(b i).2*e.2),
            (a i).2*((b i).1*e.1+(b i).2*e.2))).sum
        let v := col η
        let s := det (col (1,0)) (col (0,1))
        let cyc := fun L : List (Fin 6) =>
          let z := L.map a
          (List.zipWith det (v::z) (z++[v])).prod
        let num := det (a ((I.filter neg).getD 0 0)) v *
          det (a ((J.filter neg).getD 0 0)) (a ((J.filter neg).getD 1 0))
        let den := s*cyc I*cyc J
        ((J.filter neg).length == 2 && den != 0, num^4 / den)
      (terms.all Prod.fst,c*(terms.map Prod.snd).sum)
    let out := fun η => words.map (row ar br η (-1/2))
    let input := fun i : Fin 6 => ((out (2,13)).getD i.val (false,0)).2
    q out input
  let parent := fun q : (Bool × ℚ × ℚ) → (Bool × ℚ × ℚ) → (Bool × ℚ × ℚ) → (Bool × ℚ × ℚ) → (Bool × ℚ × ℚ) → Prop =>
    let l : ℕ → ℚ := fun i => [0,1,2,4,7/2,3].getD i 0
    let r : ℕ → ℚ := fun i => [0,1,2,4,9/2,5].getD i 0
    let k : ℕ → ℚ := fun i => [1/2,-1,1/2,2,-4,2].getD i 0
    let p := fun i => ((l i,(1:ℚ)),k i*r i,k i)
    let e := fun i => if i=0 ∨ i=1 ∨ i=3 then
        ((p i).1,-1/(k i*(r i+1)),1/(k i*(r i+1)))
      else ((1/(1+l i),-1/(1+l i)),(p i).2)
    let det := fun a b : ℚ × ℚ => a.1*b.2-a.2*b.1
    let ip := fun a b : (ℚ × ℚ) × ℚ × ℚ => det a.1 b.1*det a.2 b.2
    let F := List.range 5
    let inner := fun i : ℕ => i != 0 && i < 6
    let sectionAt := fun (u v : ℚ) (t x y h : ℚ × ℚ) =>
      let one : ℚ × ℚ := (1,0)
      let m := fun a b : ℚ × ℚ =>
        (a.1*b.1+u*a.2*b.2,a.1*b.2+a.2*b.1+v*a.2*b.2)
      let mul := fun c : ℚ => fun a : ℚ × ℚ => (c*a.1,c*a.2)
      let norm := fun a : ℚ × ℚ => a.1*(a.1+v*a.2)-u*a.2^2
      let inv := fun a : ℚ × ℚ => ((a.1+v*a.2)/norm a,-a.2/norm a)
      let z := fun i : ℕ => [0,t,m t x,one,y].getD i 0
      let w := fun i : ℕ => [0,one,x].getD i 0
      let gap := fun i j => if i<3 ∧ j<3 then w i-w j else z i-z j
      let K := fun i j : ℕ =>
        let a := i/2
        let b := j/2
        let term := fun (c : ℚ) d f =>
          let q := mul c (inv (gap d f))
          if inner i && inner j && !(d<3 && f<3) then m t q else q
        if i=0 then
          if j%2=1 then (ip (e 5) (e b),0)
          else (((F.drop b).map fun f => ip (e 5) (p f)).sum,0)
        else if i%2=1 then
          if j%2=1 then term (ip (e a) (e b)) a b
          else ((F.drop b).map fun f => term (ip (e a) (p f)) a f).sum
        else if j%2=1 then
          ((F.take a).map fun d => term (ip (e b) (p d)) b d).sum
        else
          ((F.take a).flatMap fun d =>
            (F.drop b).map fun f => term (-ip (p d) (p f)) d f).sum
      let pf := Nat.rec (motive := fun _ => List ℕ → ℚ × ℚ) (fun _ => one)
        (fun _ prev L =>
          let i := L.headD 0
          let R := L.drop 1
          let even := (L.filter inner).length%2 == 0
          (R.zipIdx.map fun (j,s) =>
            let a := K i j
            let b := if even && inner i != inner j then m h a else a
            let c := m b (prev (R.eraseIdx s))
            if s%2=0 then c else -c).sum) 5
      let d := m (x-one) (m (m t x-one) (one-y))
      let P := m (m (mul 8 t+one) (mul 16 t-one)) (mul 8064 (m t t)+mul 184 t+(17,0))
      let Q := mul 4320 (m t t)+mul 72 t+(9,0)
      let ok := (F.all fun i => F.all fun j => i == j || norm (gap i j) != 0) &&
        norm Q != 0 && m (m t t) P == 0 &&
        m Q x == mul 16128 (m t t)+(18,0)-mul 9 (m t P) &&
        mul 2 y == (4,0)+mul 16 t-mul 3 (m t x)
      (ok,mul (1/2) (m d (pf (List.range 10))))
    let T : ℚ × ℚ := (0,1)
    let A := sectionAt 0 0 T (2,1) (2,5) T
    let B := sectionAt 0 0 (-1/8,0) (4,0) (7/4,0) (-1/8,0)
    let C := sectionAt 0 0 (1/16,0) (8/3,0) (9/4,0) (1/16,0)
    let D := sectionAt (-17/8064) (-184/8064) T (44/5,-1344/5) (23/20,-72/5) T
    let al : Fin 6 → ℚ := ![0,1,2,4,7/2,3]
    let br₀ : Fin 6 → ℚ := ![0,1,2,4,9/2,5]
    let kw : Fin 6 → ℚ := ![1/2,-1,1/2,2,-4,2]
    let ar := fun i => (al i,(1:ℚ))
    let br := fun i => (kw i*br₀ i,kw i)
    ((List.range 6).all fun i => (1+l i)*(r i+1)*k i != 0) = true ∧
    (∀ i : Fin 6, (ar i,br i) = p i.val) ∧
    q A B C D (sectionAt 0 0 T (2,1) (2,5) 0)
  parent fun A B C D adverse => ordered fun out input =>
    let T : ℚ × ℚ := (0,1)
    let ev := fun (u v : ℚ) (z : ℚ × ℚ) (g : Fin 6 → ℚ) =>
      let step := fun i => fun a : ℚ × ℚ =>
        (g i+z.1*a.1+u*z.2*a.2,z.1*a.2+z.2*a.1+v*z.2*a.2)
      step 0 (step 1 (step 2 (step 3 (step 4 (g 5,0)))))
    let direct := fun g : Fin 6 → ℚ =>
      ev 0 0 T g=A.2 ∧ ev 0 0 (-1/8,0) g=B.2 ∧ ev 0 0 (1/16,0) g=C.2 ∧
        ev (-17/8064) (-184/8064) T g=D.2
    let sq := fun (u v : ℚ) (a : ℚ × ℚ) => (a.1^2+u*a.2^2,2*a.1*a.2+v*a.2^2)
    let square := fun h : Fin 6 → ℚ =>
      ev 0 0 T h=sq 0 0 A.2 ∧ ev 0 0 (-1/8,0) h=sq 0 0 B.2 ∧
      ev 0 0 (1/16,0) h=sq 0 0 C.2 ∧
      ev (-17/8064) (-184/8064) T h=sq (-17/8064) (-184/8064) D.2
    let V := Fin 6 → ℚ
    let S := fun v : Fin 6 → ℚ =>
      ![0, v 0, v 1+17*v 5/1032192, v 2+48*v 5/1032192,
        v 3+4416*v 5/1032192, v 4-88064*v 5/1032192]
    let mul := fun u v : Fin 6 → ℚ =>
      u 0 • v + u 1 • S v + u 2 • S (S v) + u 3 • S (S (S v)) +
      u 4 • S (S (S (S v))) + u 5 • S (S (S (S (S v))))
    let cut : V := ![0,68,192,17664,-352256,-4128768]
    let obs := fun (W : Fin 6 → V) (g : V) (i : Fin 6) => (mul g (W i)) 5 / 1032192
    let X : Polynomial ℚ := Polynomial.X
    let F := X^2*((8*X+1)*(16*X-1)*(8064*X^2+184*X+17))
    let t := AdjoinRoot.root F
    let scalar := algebraMap ℚ (AdjoinRoot F)
    let E := fun g : Fin 6 → ℚ => scalar (g 0) + scalar (g 1)*t + scalar (g 2)*t^2 +
      scalar (g 3)*t^3 + scalar (g 4)*t^4 + scalar (g 5)*t^5
    let P := (8*t+1)*(16*t-1)*(8064*t^2+184*t+17)
    let Q := 4320*t^2+72*t+9
    let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
    let frame := fun W : Fin 6 → V =>
      ∀ x y : AdjoinRoot F, Q*x=16128*t^2+18-9*t*P → -3*t*x+16*t-2*y+4=0 →
        let z : Fin 3 → AdjoinRoot F := ![t,1,y]
        let u : Fin 3 → AdjoinRoot F := ![1,1,y]
        let v : Fin 3 → AdjoinRoot F := ![1-x,1-t*x,y-t*x]
        ∀ i : Fin 6,
          let a := perm i 0
          let b := perm i 1
          let c := perm i 2
          let den := -(u a)*((z a-z b)*(z b-z c))*v c
          54*den*E (W i) = Q*x*y*(y-t)*(t-1)*(y-t*x)*(if b=0 then t else 1)
    A.1=true ∧ B.1=true ∧ C.1=true ∧ D.1=true ∧
    adverse=(true,1/2,31/16) ∧
    out (2,13)=List.ofFn (fun i => (true,input i)) ∧
    out (5,19)=List.ofFn (fun i => (true,input i)) ∧
    (∃! W : Fin 6 → V, frame W) ∧
    ∀ W : Fin 6 → V, frame W →
      Function.Bijective (obs W) ∧
      (∀ g : V, obs W g = input ↔ direct g) ∧
      ∃! g : V, obs W g = input ∧ direct g ∧ square (mul g g) ∧
        ev 0 0 T g=(1/2,-9) ∧ ev 0 0 T (mul g g)=(1/4,-9) ∧
        (mul (mul g g) cut) 5 / 1032192 = -1

/-- The moving physical link equations, actual normal adjoint and monic residue duality Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingLinkAdjoint : Prop :=
  (∀ (R : Type) [CommRing R] (a b c d m n k l t w r z : R),
     let P : Fin 6 → Matrix (Fin 2) (Fin 2) R :=
       ![!![-c,-d;-c,-d], !![m-a,n-a;0,0], !![0,0;k-b,l-b],
         !![0,d-n;0,d-l], !![c-m,0;c-k,0], !![a,a;b,b]]
     let s := fun i j : Fin 6 => (P i+P j).det
     let q := fun i j : Fin 6 => (P i+P j+P 5).det
     let x := t*w
     let y := x*r
     let H := s 1 5*x+s 2 5*y+s 3 5*z+s 4 5
     let G := q 1 2*x*y+q 1 3*x*z+q 2 3*y*z+q 1 4*x+q 2 4*y+q 3 4*z
     let J := r*(s 0 1*z+(s 0 4*z+s 0 3)*x)+s 0 2*z
     let M := m-a-c-t*a*c
     let N := n-a-d-t*a*d
     let K := k-b-c-t*b*c
     let L := l-b-d-t*b*d
     let F := fun h : R => 1+t*h
     let D := N*K*F m*F l-M*L*F n*F k
     let Φ := q 1 2*y+q 1 3*z+q 2 3*r*z+q 1 4+q 2 4*r
     let Y := w*F n-z*N
     let U := r*w*F k-K
     let T := r*w*F l-z*L
     let A := !![-b,-a,a;r*w+t*b*c-U,w+t*a*d*z,-(w+t*a*c);-r*c,-d*z,c]
     let ex := w*m+a*c
     let ey := w*n+z*a*d
     let eu := r*w*k+b*c
     let ev := r*w*l+z*b*d
     let inc := fun (i j Z h : R) => (i*F j+j)*Z-h
     let dD := (n-a-d)*(ev-eu)+(l-b-d)*(ex-ey)
        +inc m k N (a*d)*T-inc m l N (a*d)*U
        -inc k m L (b*d)*Y+inc k n L (b*d)*(w*F m-M)
     t*dD=D+q 3 4 ∧
     (w*F m=M →
       A.mulVec ![Y,U,T]= ![H,G,J] ∧
       F k*F m*N*T=D+F m*N*F l*U+L*F k*F m*Y ∧
       (U=0 → A.det=(c-d*z)*(b-r*a)*(t*a*c-w)) ∧
       (Y=0 → U=0 → T=0 → w*Φ+z*dD=0))) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R] (s : R) (q B Z : Polynomial R) (hq : q.Monic),
      let p := ((Polynomial.X : Polynomial R)-Polynomial.C s)*q
      let π := AdjoinRoot.mk p
      let rep := AdjoinRoot.modByMonicHom ((Polynomial.monic_X_sub_C s).mul hq)
      let atS := fun f : AdjoinRoot p => (rep f).eval s
      let top := fun f : AdjoinRoot p => (rep f).coeff q.natDegree
      ((Polynomial.X : Polynomial R)-Polynomial.C s)*Z=p*B → IsUnit (π B) →
      (∀ w n : AdjoinRoot p, IsUnit w → w*n=π Z →
        (∀ g : AdjoinRoot p, π ((Polynomial.X : Polynomial R)-Polynomial.C s)*w*g=0 ↔ ∃ h : AdjoinRoot p, n*h=g) ∧
        (∀ U g : AdjoinRoot p, atS w * top (U*n*g)=atS (π B*U*g))) ∧
      (∀ U : AdjoinRoot p, IsUnit U →
        ∃! n : AdjoinRoot p, (π B*U)*n=π Z ∧ ∀ g : AdjoinRoot p, top (U*n*g)=atS g)

/-- The normalized five-helicity obstruction from static ordered readings on the fourfold cut Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticStaticObstruction : Prop :=
  let V := Fin 6 → ℚ
  let l : V := ![-1,0,1,3/7,4/7,5/7]
  let r : V := ![-1,0,1,5/7,4/7,3/7]
  let k : V := ![1/2,-1,1/2,49/2,-49,49/2]
  let a := fun i => (l i,(1:ℚ))
  let b := fun i => (k i*r i,k i)
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let p : Fin 6 → List (Fin 6) := ![[1,3,4],[1,4,3],[3,1,4],[3,4,1],[4,1,3],[4,3,1]]
  let neg : Fin 5 → List (Fin 6) := ![[0,1,3],[0,1,4],[0,1,5],[0,2,3],[1,2,3]]
  let dot := fun f g : V => f 0*g 0+f 1*g 1+f 2*g 2+f 3*g 3+f 4*g 4+f 5*g 5
  let e : V := ![1,0,0,0,1,1]
  let X : V := ![0,1,0,0,-7/33,7/55]
  let Y : V := ![0,2,-2,254/7,7/22,-7/11]
  let Z : V := ![1/2,-1/14,-4/49,508/343,6/11,5/11]
  let T : V := ![2,-2,254/7,-1298/49,-3/2,-5]
  let N : V := ![0,0,0,31680/49,0,0]
  let mul := fun u v : V =>
    ![u 0*v 0,u 0*v 1+u 1*v 0,u 0*v 2+u 1*v 1+u 2*v 0,
      u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0,u 4*v 4,u 5*v 5]
  let unit := fun v : V => v 0 ≠ 0 ∧ v 4 ≠ 0 ∧ v 5 ≠ 0
  let p0 : V := ![-4,-24,2292/49,144304/343,484/125,121/432]
  let lam := fun g : V => dot ![-281/56595,94/8085,-1/3465,-1/1980,48/3773,-5/3773] g
  let mark : Fin 6 → V := ![0,X,Y,Z,e,0]
  let inner : Fin 6 → V := ![0,e,T,0,0,0]
  let path := fun (w : List (Fin 6)) (d : ℕ) (b0 : V) =>
    let edges := List.zip w (w.drop 1)
    let inside := fun ij : Fin 6 × Fin 6 => ij.1 < 3 && ij.2 < 3
    let count := (edges.filter inside).length
    let gaps := edges.map fun ij =>
      let z := if inside ij then inner else mark
      z ij.1-z ij.2
    let h := gaps.foldl mul p0
    count ≤ d ∧ d ≤ count+1 ∧ unit h ∧ mul h b0= -(if d=count then e else X)
  let row := fun (n : Fin 5) (pole : Bool) (η : ℚ × ℚ) (i : Fin 6) =>
    let w := 0::(p i ++ if pole then [5,2] else [2,5])
    let red := fun L : List (Fin 6) => L.filter fun j => (neg n).contains j
    let cuts := ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun c => (red c.1).length == 1
    let terms := cuts.map fun c =>
      let I := c.1
      let J := c.2
      let col := fun e : ℚ × ℚ =>
        (I.map fun j => ((a j).1*((b j).1*e.1+(b j).2*e.2),(b j).1*e.1+(b j).2*e.2)).sum
      let v := col η
      let ch := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((red I).getD 0 0)) v * det (a ((red J).getD 0 0)) (a ((red J).getD 1 0))
      let den := cyc I*cyc J
      ((red J).length == 2 && den != 0 && (pole || ch != 0),
        if pole then (if ch=0 then num^4/den else 0) else num^4/(ch*den))
    (terms.all Prod.fst,-(terms.map Prod.snd).sum/2)
  let F := Fin 5 → ℚ
  let G : Fin 5 → V :=
    ![![49/8,-623/4,12193/8,-62656/7,0,0],![49/8,-679/4,14353/8,-76112/7,0,0],
      ![49/8,-707/4,15505/8,-83620/7,0,0],![49/8,357/4,5473/8,32964/7,0,0],
      ![49/8,-35/4,1105/8,-580/7,0,0]]
  let J : Fin 5 → V :=
    ![0,![-14,270,-13456/7,-148112/49,0,0],![-21,414,-20964/7,-232836/49,0,0],
      ![245,-840,13660,190460/7,0,0],![147,-1386,8868,89412/7,0,0]]
  let C : V := ![-1/2,3/2,-66/7,2094/49,-1/2,-4]
  let P : F := ![49/4,49/4,49/4,196,49/4]
  let w : F := ![-129352,335160,-208495,-828,3515]
  let q := fun i => lam (mul X (mul (J i) (J i)))
  let df := fun i => 2*lam (mul (G 0) (J i))+q i
  let W := fun z : F => ∑ i, w i*z i
  ∃ B : Fin 6 → V,
    (∀ k, path (0::(p k ++ [2])) 1 (B k)) ∧ path [2,0,1,3,4] 2 C ∧
    (∀ i, P i ≠ 0 ∧ ∀ η : ℚ × ℚ, η=(2,13) ∨ η=(5,19) →
      row i true η 0=(true,P i) ∧
      ∀ u : V, (∀ k, row i false η k=(true,P i*lam (mul (B k) u))) ↔ u=G i) ∧
    (lam (mul C N)=8/49 ∧ ∀ i,
      mul X (J i)=G i-G 0 ∧ lam (mul C (J i))=0 ∧ J i 4=0 ∧ J i 5=0 ∧
      ∀ u : V, mul X u=G i-G 0 →
        (lam (mul C u)=0 ↔ u=J i) ∧ lam (mul X (mul u u))=q i) ∧
    (q=(![0,-29473/495,-7697/55,-289100/99,-105497/55] : F) ∧
      (∀ i, w i ≠ 0) ∧ W q=53875108/11 ∧ W df=53875108/11 ∧
      (∀ (L : V →ₗ[ℚ] ℚ) (r : ℚ), W (fun i => r+L (J i))=0)) ∧
    let A := fun k i => lam (mul (B k) (G i))
    let H := fun z : F => Matrix.of (fun i : Fin 5 =>
      (![1,A 0 i,A 1 i,A 3 i,z i] : F))
    (∀ k, W (A k)=0) ∧
    (∀ z, (H z).det=113/26952750*W z) ∧
    (H df).det=3043943602/148240125 ∧
    (H (fun i => A 0 i ^ 2)).det= -55737421082/73378861875

/-- Two complementary ordering determinants generate the chiral coincidence ideal Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixPointChiralMinors : Prop :=
  ∀ (R : Type) [CommRing R] (t A B C a f : R),
    let r := fun z : R => f+a*(z-C)
    let J := fun u v : R =>
      let d := r u
      let e := r v
      let p := d*(1-t)*(t-C*e)*(d-e)
      let q := e*(d-t)*(t*(1-e)-C*(d-e))
      let s := e*(1-t)*(t-C*d)*(d-e)
      let x := u*(1-t)*(t-f*v)*(u-v)
      let y := v*(u-t)*(t*(1-v)-f*(u-v))
      let z := v*(1-t)*(t-f*u)*(u-v)
      let l := u*d*(t-1)*(t-v*e)
      let m := v*e*(u-t)*(d-t)
      let n := v*e*(t-1)*(t-u*d)
      p*(y*n-z*m)-q*(x*n-z*l)+s*(x*m-y*l)
    let K := fun u v : R =>
      -(t^2*(t-1)^2*(r u-r v)*(u-v)*v*r v*
         (t-u*r u+(u-C)*(r u-r v))*(t-C*f+(u-C)*(r v-f)))
    (∀ u v : R, J u v = K u v * (r u-u)) ∧
    (IsUnit (A-B) → IsUnit (K A B) → IsUnit (K B A) →
      ∀ I : Ideal R, (J A B ∈ I ∧ J B A ∈ I) ↔ (a-1 ∈ I ∧ f-C ∈ I))

/-- The exact recoverable weights of five normalized mass-cleared assignments Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fiveStateClearedWeights : Prop :=
  ∀ (R : Type) [CommRing R] (ι : Type) (o a b c : ι) (S : R)
      (P : ι → Fin 5 → R) (p X Y Z F : Fin 5 → R)
      (w : (Fin 5 → R) →ₗ[R] R) (k : R),
    IsUnit p → P o=1 → P a=S • X → P b=S • Y → P c=S • Z →
    w 1=0 → (∀ i, ∃ (r : R) (v : Fin 5 → R), P i=r • (1 : Fin 5 → R)+S • v ∧ w v=0) →
    IsUnit (w F) →
    (∀ g : Fin 5 → R, ∃ d e f h l : R,
      g=d • (1 : Fin 5 → R)+e • X+f • Y+h • Z+l • (X*X)) →
    let q := k • (1 : Fin 5 → R)+S • F
    let B := Submodule.span R (Set.range (fun ij : ι × ι => (p*P ij.1)*(p*P ij.2)))
    ∀ d : R,
      (d • q ∈ Algebra.adjoin R (Set.range P) ↔ ∃ t : R, d*S=t*S^2) ∧
      (d • (p*p*q) ∈ B ↔ ∃ t : R, d*S=t*S^2)

/-- The five normalized physical measurements obstruct regular gravity readout over arbitrary local mass thickenings Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticNormalizedReadout : Prop :=
  let V := Fin 6 → ℚ
  let l : V := ![-1,0,1,3/7,4/7,5/7]
  let r : V := ![-1,0,1,5/7,4/7,3/7]
  let k : V := ![1/2,-1,1/2,49/2,-49,49/2]
  let a := fun i => (l i,(1:ℚ))
  let b := fun i => (k i*r i,k i)
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let p : Fin 6 → List (Fin 6) := ![[1,3,4],[1,4,3],[3,1,4],[3,4,1],[4,1,3],[4,3,1]]
  let neg : Fin 5 → List (Fin 6) := ![[0,1,3],[0,1,4],[0,1,5],[0,2,3],[1,2,3]]
  let dot := fun f g : V => f 0*g 0+f 1*g 1+f 2*g 2+f 3*g 3+f 4*g 4+f 5*g 5
  let e : V := ![1,0,0,0,1,1]
  let X : V := ![0,1,0,0,-7/33,7/55]
  let Y : V := ![0,2,-2,254/7,7/22,-7/11]
  let Z : V := ![1/2,-1/14,-4/49,508/343,6/11,5/11]
  let T : V := ![2,-2,254/7,-1298/49,-3/2,-5]
  let N : V := ![0,0,0,31680/49,0,0]
  let mul := fun u v : V =>
    ![u 0*v 0,u 0*v 1+u 1*v 0,u 0*v 2+u 1*v 1+u 2*v 0,
      u 0*v 3+u 1*v 2+u 2*v 1+u 3*v 0,u 4*v 4,u 5*v 5]
  let unit := fun v : V => v 0 ≠ 0 ∧ v 4 ≠ 0 ∧ v 5 ≠ 0
  let p0 : V := ![-4,-24,2292/49,144304/343,484/125,121/432]
  let lam := fun g : V => dot ![-281/56595,94/8085,-1/3465,-1/1980,48/3773,-5/3773] g
  let mark : Fin 6 → V := ![0,X,Y,Z,e,0]
  let inner : Fin 6 → V := ![0,e,T,0,0,0]
  let path := fun (w : List (Fin 6)) (d : ℕ) (b0 : V) =>
    let edges := List.zip w (w.drop 1)
    let inside := fun ij : Fin 6 × Fin 6 => ij.1 < 3 && ij.2 < 3
    let count := (edges.filter inside).length
    let gaps := edges.map fun ij =>
      let z := if inside ij then inner else mark
      z ij.1-z ij.2
    let h := gaps.foldl mul p0
    count ≤ d ∧ d ≤ count+1 ∧ unit h ∧ mul h b0= -(if d=count then e else X)
  let row := fun (n : Fin 5) (pole : Bool) (η : ℚ × ℚ) (i : Fin 6) =>
    let w := 0::(p i ++ if pole then [5,2] else [2,5])
    let red := fun L : List (Fin 6) => L.filter fun j => (neg n).contains j
    let cuts := ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun c => (red c.1).length == 1
    let terms := cuts.map fun c =>
      let I := c.1
      let J := c.2
      let col := fun e : ℚ × ℚ =>
        (I.map fun j => ((a j).1*((b j).1*e.1+(b j).2*e.2),(b j).1*e.1+(b j).2*e.2)).sum
      let v := col η
      let ch := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map a
        (List.zipWith det (v::z) (z++[v])).prod
      let num := det (a ((red I).getD 0 0)) v * det (a ((red J).getD 0 0)) (a ((red J).getD 1 0))
      let den := cyc I*cyc J
      ((red J).length == 2 && den != 0 && (pole || ch != 0),
        if pole then (if ch=0 then num^4/den else 0) else num^4/(ch*den))
    (terms.all Prod.fst,-(terms.map Prod.snd).sum/2)
  let C : V := ![-1/2,3/2,-66/7,2094/49,-1/2,-4]
  ∃ B : Fin 6 → V,
    (∀ k, path (0::(p k ++ [2])) 1 (B k)) ∧ path [2,0,1,3,4] 2 C ∧
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
      (σ : R →+* ℚ) (E : A ≃ₗ[R] (Fin 6 → R)) (tr : A →ₗ[R] R)
      (S : R) (x n c : A) (b : Fin 6 → A),
      let red := fun u : A => fun i => σ (E u i)
      (∀ t, σ t ≠ 0 → IsUnit t) → σ S=0 → x*n=algebraMap R A S →
      (∀ u v, red (u*v)=mul (red u) (red v)) →
      (∀ u, σ (tr u)=lam (red u)) →
      red x=X → red n=N → red c=C → (∀ k, red (b k)=B k) →
      let O := fun u : A => fun k => tr (b k*u)
      Function.Bijective O ∧
      ∀ (η : ℚ × ℚ) (v : Fin 5 → Fin 6 → R),
        (η=(2,13) ∨ η=(5,19)) →
        (∀ i k, row i false η k=(true,σ (v i k))) →
        ∃ u : Fin 5 → A, (∀ i, O (u i)=v i) ∧
        let t := fun i => tr (n*c*u i)
        (∀ i, IsUnit (t i) ∧ row i true η 0=(true,σ (t i))) ∧
        let g := fun i => Ring.inverse (t i) • u i
        let obs := fun z : A => fun i => tr (n*z*g i)
        let f := fun i => tr (n*g i*g i)
        let a := fun i => tr (b 0*g i)
        let H := Algebra.adjoin R (Set.range obs)
        let L := Algebra.adjoin R ({obs (x*b 0),obs (x*b 1),obs (x*b 3)} : Set (Fin 5 → R))
        (∀ d : Fin 5 → R, d ∈ H → IsUnit (d 0) → (d*f ∈ H ↔ S=0)) ∧
        S • f ∈ L ∧
        obs (x*b 0)^2=S • (S • a^2) ∧
        f ∈ Algebra.adjoin R (insert (S • a^2) (L : Set (Fin 5 → R))) ∧
        S • a^2 ∈ Algebra.adjoin R (insert f (L : Set (Fin 5 → R)))

/-- Exact weight ideal after adjoining a moving pole coordinate to a normalized gauge image Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.clearedPoleAugmentation : Prop :=
  ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
      (w : A →ₗ[R] R) (s y : R) (a b c f : A),
    let q := a + y • c
    let z := y • q + s • b
    let G := Algebra.adjoin R {x : A | x = z ∨ (∃ h : A, w h = 0 ∧ x = s • h) ∨
      (∃ h : A, x = (s^2) • h)}
    w 1 = 0 → w a = 0 → IsUnit (w (a*a)) → IsUnit (w (a*q)) →
    IsUnit (w (q*q)) → IsUnit (w b) → IsUnit (w f) →
    (∀ d : R, (d*s) • f ∈ G ↔
      ∃ r t l m n : R, r*y = s*t ∧ d = r + y*l + m ∧ m*s = y^2*n) ∧
    (IsLocalRing R → (s • f ∈ G ↔ s ∣ y ∨ y^2 ∣ s))

/-- Six distinct surviving minor slopes at every centered fourfold physical cut Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.physicalLinkSlopes : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (X Y : Fin 3 → K) (s d : K),
    let u := s+d
    let v := s-d
    let pair := fun Z : Fin 3 → K => Z 0*Z 1+Z 1*Z 2+Z 2*Z 0
    let B := fun i j : Fin 3 => -(X i)^2-u*X i+(v-X i)*Y j-(-1)*Y j^2
    let c := B 1 1+B 0 2-B 1 2-B 0 1
    let slope := fun i j : Fin 3 => (B i j-B 2 0)/c
    X 0+X 1+X 2=0 → Y 0+Y 1+Y 2=0 →
    Function.Injective X → Function.Injective Y →
    (∀ i j, X i-u-Y j ≠ 0 ∧ X i-v+Y j ≠ 0) →
    pair X-pair Y+3*u*v=0 →
    (-(Y 0*Y 1*Y 2))*(u+v)+(-(X 0*X 1*X 2))*(u-v)-u*v*(u^2-v^2)=0 →
    c ≠ 0 ∧
    6 ≤ (Finset.univ.image (fun p : Fin 3 × Fin 3 => slope p.1 p.2)).card ∧
    ∀ (R : Type) [CommRing R] (f : K →+* R) (t : R), IsNilpotent t →
      let F := fun i j => 1+t*f (B i j)
      let L : Fin 3 → Fin 3 → R := ![![-1,-1,t], ![1,0,0], ![0,1,0]]
      let P := fun j => ![f (B 0 j)-f (B 1 j), f (B 0 j)-f (B 2 j), -F 0 j]
      let D := fun i j : Fin 3 => (Matrix.of ![L (i+1),L (i+2),P j]).det
      (Matrix.of L).det=t ∧ (∀ i j, D i j= -F i j) ∧
        ∃ x τ α β : R, IsUnit α ∧ x=t*α ∧ τ=x*(1+t*β) ∧
          x*(F 1 1*F 0 2)=F 1 1*F 0 2-F 1 2*F 0 1 ∧
          τ*F 2 0=t*f c ∧ ∀ i j, D i j=D 2 0*(1+τ*f (slope i j))

/-- Regular scalar recovery and the fourth power of the moving slope over arbitrary local restrictions Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.movingSlopeCriterion : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ι σ : Type) [Fintype ι] [Nonempty ι] (S u : R)
    (β F : ι → R) (P : σ → ι → R),
    let v := fun n : ℕ => S • β^n
    let M := Submodule.span R (Set.range v)
    let A := Submodule.span R (v '' Set.Iio 4)
    let B := IsLocalRing.maximalIdeal R • M
    let C := Submodule.span R (insert (1 : ι → R) (Set.range P))
    S ∈ IsLocalRing.maximalIdeal R → IsUnit u →
    (∀ i, P i ∈ A ⊔ B) → A ≤ C ⊔ B → F-u • v 4 ∈ A ⊔ B →
    (F ∈ Algebra.adjoin R (Set.range P) ↔ v 4 ∈ A) ∧
    (v 4 ∈ A ↔ M ≤ C) ∧ (F ∈ Algebra.adjoin R (Set.range P) → F ∈ C)

/-- Normalizing the moving physical poles gives the quartic discrepancy and its exact scalar obstruction Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticPoleNormalization : Prop :=
  ∀ (R A I : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype I]
      (S c e r : R) (t a v g : A) (l : A →ₗ[R] R) (w b : I → R),
    let M := e • (t^3 + S • a)
    let N := v*M
    let U := N*g
    let V := N*g^2
    let G := fun i => g*(1+b i • t)^4
    let p := fun i => l (N*G i)
    let z := fun i => 2*r-r^2*p i
    let H := fun i => z i • (N*G i)
    let Q := fun i => z i^2 • (N*(G i)^2)
    let m := ∑ i, w i*b i^4
    S^2=0 → e*c=1 → t^4=S • (algebraMap R A c-t*a) →
    r*l U=1 → (∀ j : ℕ, j<4 → ∑ i, w i*b i^j=0) →
    t*M=algebraMap R A S ∧
    (∀ i, z i*p i=1) ∧
    (∑ i, w i • H i)=0 ∧
    (∑ i, w i • Q i)=(68*c*m*r^2*S) • V ∧
    ∀ (ι : Type) (W : ι → A →ₗ[R] R) (L : A →ₗ[R] R),
      IsUnit (68*c*m*L V) →
      ∀ d : R,
        d • (fun i => L (Q i)) ∈
          Algebra.adjoin R (Set.range (fun j i => W j (H i))) ↔ d*S=0

/-- A bordered matrix of regular scalar readings reconstructs the gauge section and its mass-weighted product Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.borderedBlindCalibration : Prop :=
  ∀ (R A I : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype I]
      (x N c : A) (S d : R) (l : A →ₗ[R] R) (b : I → A),
    let L := fun g : A => fun i => l (b i*g)
    let F := fun y : I → R => ∑ i, y i • b i
    let D := fun y : (I → R) × R =>
      ((fun i => (∑ j, l (x*b i*b j)*y.1 j)+l (b i*c)*y.2),
       ∑ j, l (b j*c)*y.1 j)
    let k := l (N*c*c)
    Function.Bijective F → Function.Bijective L →
    (∀ g : A, ∃ j : A, ∃ a : R, g=x*j+a • c) →
    x*N=algebraMap R A S → d*k=1 →
    Function.Bijective D ∧
    ∀ (g h : A) (y r : (I → R) × R),
      D y=(L g,0) → D r=(0,1) →
      g=x*F y.1+y.2 • c ∧
      F r.1=d • (N*c) ∧ r.2= -(S*d) ∧
      y.2=(∑ i, L g i*r.1 i) ∧ l (N*c*g)=k*y.2 ∧
      (∀ q : A, l (N*q*g)=
        k*y.2*(∑ i, L q i*r.1 i)+S*(∑ i, L q i*y.1 i)) ∧
      l (N*g*h)=y.2*l (N*c*h)+S*(∑ i, L h i*y.1 i)

/-- Calibrated division in the marked algebra and the static quadratic discrepancy Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.markedQuadraticDivision : Prop :=
  ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
      (x N c : T) (s r : R) (L : T →ₗ[R] R),
    x*N=s • (1:T) → r*L (N*(c*c))=1 →
    (∀ y : T, ∃ (b : R) (v : T), y=b • c+x*v) →
    (∀ f : T →ₗ[R] R, ∃! y : T, ∀ z : T, L (y*z)=f z) →
    let p := fun y : T => L (N*(c*y))
    let e := r • c
    ∃ J : T →ₗ[R] T,
      (∀ y v : T, (L (c*v)=0 ∧ y=p y • e+x*v) ↔ v=J y) ∧
      (∀ f : T →ₗ[R] R, ∃! v : T, L (c*v)=0 ∧
        ∀ w : T, L (c*w)=0 → L (x*(v*w))=f w) ∧
      (∀ y z q : T,
        L (N*(q*y))=p y*L (N*(q*e))+s*L (q*J y) ∧
        L (N*(y*z))=r*p y*p z+s*L (x*(J y*J z))) ∧
      (∀ (g : Fin 5 → T) (W : (Fin 5 → R) →ₗ[R] R),
        (∀ i : Fin 5, p (g i)=1) → W 1=0 →
        ((∀ q : T, W (fun i => L (q*J (g i)))=0) ↔
         (∀ q : T, W (fun i => L (q*g i))=0)) ∧
        ((∀ q : T, W (fun i => L (q*g i))=0) →
          ∀ (a : Fin 5) (v : Fin 5 → T), (∀ i : Fin 5, x*v i=g i-g a) →
            let Q := fun i => L (x*(v i*v i))
            W (fun i => L (x*(J (g i)*J (g i))))=W Q ∧
            W (fun i => L (N*(g i*g i)))=s*W Q ∧
            ∀ q : T, W (fun i => L (N*(q*g i)))=0))

/-- Four-state interpolation and the first enlargement of the normalized five-state gauge algebra Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fiveStateFirstEnlargement : Prop :=
  ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
      (x N c : T) (s r : R) (L : T →ₗ[R] R)
      (ι : Type) (o a b d : ι) (q : ι → T) (h k l : T)
      (g v : Fin 5 → T) (p : Fin 5 → R) (W : (Fin 5 → R) →ₗ[R] R),
    x*N=s • (1:T) → r*L (N*(c*c))=1 →
    (∀ y : T, ∃ (b : R) (u : T), y=b • c+x*u) →
    (∀ f : T →ₗ[R] R, ∃! y : T, ∀ z : T, L (y*z)=f z) →
    q o=c → q a=x*h → q b=x*k → q d=x*l → IsUnit p →
    (∀ i : Fin 5, L (N*(c*g i))=1) →
    (∀ i : Fin 5, x*v i=g i-g 0) →
    (∀ u : T, W (fun i => L (u*g i))=0) →
    (∀ i : Fin 5, IsUnit (W (Pi.single i 1))) →
    let Q := fun i => L (x*(v i*v i))
    IsUnit (W Q) →
    let X := fun i => L (h*g i)
    let Y := fun i => L (k*g i)
    let Z := fun i => L (l*g i)
    (∀ y : Fin 5 → R, ∃ i j m n t : R,
      y=i • (1:Fin 5 → R)+j • X+m • Y+n • Z+t • (X*X)) →
    let P := fun (w : ι) i => L (N*(q w*g i))
    let f := fun i => L (N*(g i*g i))
    let G := Algebra.adjoin R (Set.range P)
    let E := Algebra.adjoin R (insert f (Set.range P))
    let pair := Submodule.span R (Set.range (fun ij : ι × ι => (p*P ij.1)*(p*P ij.2)))
    let common := fun y : Fin 5 → R => ∃ (u : R) (z : Fin 5 → R), y=u • (1:Fin 5 → R)+s • z
    (∀ t : R, (t • f ∈ G ↔ ∃ u : R, t*s=u*s^2) ∧
      (t • (p*p*f) ∈ pair ↔ ∃ u : R, t*s=u*s^2)) ∧
    W f=s*W Q ∧ IsUnit (W (X*X)) ∧
    (∀ y : Fin 5 → R, y ∈ G ↔ common y ∧ s^2 ∣ W y) ∧
    (∀ y : Fin 5 → R, (∀ z : Fin 5 → R, y*z ∈ G) ↔ ∃ z : Fin 5 → R, y=(s^2) • z) ∧
    E=Algebra.adjoin R (insert (s • (X*X)) (Set.range P)) ∧
    (∀ y : Fin 5 → R, y ∈ E ↔ common y) ∧
    (∀ (i : Fin 5) (y : Fin 5 → R), common y →
      ∃ α β γ δ : R, ∀ j : Fin 5, j ≠ i →
        y j=α+β*P a j+γ*P b j+δ*P d j) ∧
    (∀ y : Fin 5 → R,
      (∀ z ∈ G, (∃ t : Fin 5 → R, z=s • t) → y*z ∈ G) ↔
        ∀ i : Fin 5, s^2 ∣ s*(y i-y 0)) ∧
    (¬ s^2 ∣ s → (∀ u : R, ¬ s ∣ u → IsUnit u) →
      G < E ∧ ∀ B : Subalgebra R (Fin 5 → R), G < B → E ≤ B)

/-- The normalized obstruction from conserving six-point spinors, directed gluon sums and every cyclic path Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quarticClearedProduct : Prop :=
  let l : Fin 6 → ℚ := ![-1,0,1,3/7,4/7,5/7]
  let r : Fin 6 → ℚ := ![-1,0,1,5/7,4/7,3/7]
  let k : Fin 6 → ℚ := ![1/2,-1,1/2,49/2,-49,49/2]
  let perm : Fin 6 → List (Fin 6) := ![[1,3,4],[1,4,3],[3,1,4],[3,4,1],[4,1,3],[4,3,1]]
  let neg : Fin 5 → List (Fin 6) := ![[0,1,3],[0,1,4],[0,1,5],[0,2,3],[1,2,3]]
  let red := fun (n : Fin 5) (I : List (Fin 6)) => I.filter fun j => (neg n).contains j
  let cuts := fun (n : Fin 5) (i : Fin 6) =>
    let w := 0::(perm i ++ [2,5])
    ((List.range 6).flatMap fun j =>
      let h := w.drop j ++ w.take j
      [2,3,4].map fun d => (h.take d,h.drop d)).filter fun c => (red n c.1).length == 1
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (σ : R →ₐ[ℚ] ℚ) (u v : Fin 6 → R × R),
    (∀ t : R, σ t ≠ 0 → IsUnit t) →
    (∀ i, (σ (u i).1,σ (u i).2)=(l i,1)) →
    (∀ i, (σ (v i).1,σ (v i).2)=(k i*r i,k i)) →
    (∑ i, (u i).1*(v i).1)=0 → (∑ i, (u i).1*(v i).2)=0 →
    (∑ i, (u i).2*(v i).1)=0 → (∑ i, (u i).2*(v i).2)=0 →
    let det := fun a b : R × R => a.1*b.2-a.2*b.1
    let dg := fun (n : Fin 5) (η : R × R) (c : List (Fin 6) × List (Fin 6)) =>
      let I := c.1
      let J := c.2
      let col := fun e : R × R =>
        (I.map fun j =>
          let w := (v j).1*e.1+(v j).2*e.2
          ((u j).1*w,(u j).2*w)).sum
      let t := col η
      let h := det (col (1,0)) (col (0,1))
      let cyc := fun L : List (Fin 6) =>
        let z := L.map u
        (List.zipWith det (t::z) (z++[t])).prod
      let w := det (u ((red n I).getD 0 0)) t * det (u ((red n J).getD 0 0)) (u ((red n J).getD 1 0))
      (w^4,h*(cyc I*cyc J))
    let s := fun i j => det (u i) (u j)*det (v i) (v j)
    let trip := fun i j => s i j+s i 5+s j 5
    let A := s 1 5
    let B := s 2 5
    let C := s 3 5
    let D := s 4 5
    let E := trip 1 2
    let F := trip 1 3
    let G := trip 2 3
    let P := trip 1 4
    let M := trip 2 4
    let S := trip 3 4
    let U := s 0 4
    let V := s 0 3
    let W := s 0 2
    let H := s 0 1
    let p := (-(A*F))*Ring.inverse (B*G)
    let q := (C*E-B*F-A*G)*Ring.inverse (B*G)
    let r := (C*P-D*F-A*S)*Ring.inverse (B*G)
    let s := (C*M-D*G-B*S)*Ring.inverse (B*G)
    let d := (-(D*S))*Ring.inverse (B*G)
    let J := -(B*U*p)
    let t := (A*U+B*U*q)*Ring.inverse J
    let a := (A*W+B*(U*r+H*p))*Ring.inverse J
    let b := (B*W+H*A+U*D-C*V+B*(U*s+H*q))*Ring.inverse J
    let c := (D*W+B*(U*d+H*r))*Ring.inverse J
    let e := (H*D+B*H*s)*Ring.inverse J
    let k := (B*H*d)*Ring.inverse J
    let aa : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
    let bb : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
    let gg : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
    let ll : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
    let f : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C aa + Polynomial.C bb * Polynomial.X)
    let g : Polynomial (Polynomial R) := Polynomial.C gg + Polynomial.C ll * Polynomial.X
    let I : Ideal (Polynomial (Polynomial R)) := Ideal.span ({f,g} : Set (Polynomial (Polynomial R)))
    ∀ (Q : Type) [CommRing Q] [Algebra R Q] (j : ((Polynomial (Polynomial R)) ⧸ I) ≃ₐ[R] Q),
    let x : Q := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : Q := j (Ideal.Quotient.mk I Polynomial.X)
    let z : Q := Ring.inverse C • (-(A • x + B • y + D • (1 : Q)))
    let m := algebraMap R Q
    let den := m H*z+(m U*z+m V)*x
    let o := -(m W*z*Ring.inverse den)
    let LB := (1-o)*z*(x-z)*(x-1)*(z-1)*(x*o-z)*(x*o-1)
    let LC := o*(z*(x-z)*(x-1)*(z-1))
    let J0 := (1-o)*(x*o-z)*(z-1)
    let vdm := (o*LB)*(Ring.inverse J0)^2
    let Bp : Fin 6 → Q := ![z*(o-1)*(x-1)*(o*x-z),-z*(o-1)*(x-z)*(o*x-1),-x*(o-1)*(z-1)*(o*x-z),
       -(x-z)*(o*x-1)*(o*x-z),-x*z*(o-1)*(z-1)*(o*x-1),z*(x-1)*(o*x-1)*(o*x-z)]
    let PB := fun i => (J0*Ring.inverse LB)*Bp i
    let c0 := (J0*Ring.inverse LC)*(z*(x-1))
    let N := -((E • y+F • z+P • (1:Q)+G • (o*z)+M • o)*Ring.inverse z)
  let paths := ([0,1,2,3,4] : List (Fin 5)).permutations'
    let mark : Fin 5 → Q := ![0,x,x*o,z,1]
    let inner : Fin 5 → Q := ![0,1,o,0,0]
    let ed := fun w : List (Fin 5) => w.zip (w.drop 1)
    let ig := fun e : Fin 5 × Fin 5 => e.1 < 3 && e.2 < 3
    let n := fun w => ((ed w).filter ig).length
    let prod := fun (v : Fin 5 → Q) w => ((ed w).map fun e =>
      let t := if ig e then v else mark
      t e.1-t e.2).prod
    let ρ := fun w => -(J0*x^(2-n w)*Ring.inverse (prod inner w))
    (∀ w ∈ paths, n w ≤ 2 ∧ IsUnit (prod inner w) ∧ ρ w*prod mark w= -(J0*x^2)) ∧
    ρ [2,0,1,3,4]=c0 ∧ ρ [0,1,3,4,2]=x*PB 0 ∧ ρ [0,1,4,3,2]=x*PB 1 ∧ ρ [0,3,4,1,2]=x*PB 3 ∧
    A • x+B • y+C • z+D • (1:Q)=0 ∧
    E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0 ∧
    IsUnit den ∧ y=x*o ∧ o*den+m W*z=0 ∧
    IsUnit LB ∧ IsUnit LC ∧ IsUnit J0 ∧ x*N=m S ∧
    ∃ nf : (Fin 6 → R) ≃ₗ[R] Q,
      (∀ w, nf w=w 0 • (1:Q)+w 1 • x+w 2 • x^2+w 3 • y+w 4 • (x*y)+w 5 • (x^2*y)) ∧
      let tr := fun h => Ring.inverse (A*E*U)*nf.symm (vdm*h) 5
      let O := fun h : Q => fun i => tr (PB i*h)
      Function.Bijective O ∧
      ∀ η : R × R,
        ((σ η.1,σ η.2)=(2,13) ∨ (σ η.1,σ η.2)=(5,19)) →
        (∀ n i, ∀ c ∈ cuts n i, IsUnit (dg n η c).2) ∧
        let Bobs := fun n i => -((cuts n i).map fun c =>
          let d := dg n η c
          d.1*Ring.inverse d.2).sum*Ring.inverse (2:R)
        ∀ b : Fin 5 → Fin 6 → R, (∀ i j, σ (b i j)=σ (Bobs i j)) →
        ∃ u : Fin 5 → Q, (∀ i, O (u i)=b i) ∧
        let t := fun i => tr (N*c0*u i)
        (∀ i, IsUnit (t i) ∧ σ (t i)=(![49/4,49/4,49/4,196,49/4] : Fin 5 → ℚ) i) ∧
        let g := fun i => Ring.inverse (t i) • u i
        let obs := fun z : Q => fun i => tr (N*z*g i)
        let f := fun i => tr (N*g i*g i)
        let a := fun i => tr (PB 0*g i)
        let H := Algebra.adjoin R (Set.range obs)
        let L := Algebra.adjoin R ({obs (x*PB 0),obs (x*PB 1),obs (x*PB 3)} : Set (Fin 5 → R))
        let G := Algebra.adjoin R ((fun w => obs (ρ w)) '' {w | w ∈ paths})
        L ≤ G ∧ G ≤ H ∧
        (∀ d : Fin 5 → R, d ∈ G → IsUnit (d 0) → (d*f ∈ G ↔ S=0)) ∧
        (∀ d : Fin 5 → R, d ∈ H → IsUnit (d 0) → (d*f ∈ H ↔ S=0)) ∧
        S • f ∈ L ∧
        obs (x*PB 0)^2=S • (S • a^2) ∧
        f ∈ Algebra.adjoin R (insert (S • a^2) (L : Set (Fin 5 → R))) ∧
        S • a^2 ∈ Algebra.adjoin R (insert f (L : Set (Fin 5 → R)))

/-- Complementary physical helicities and exact scalar recovery on the residual cubic Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.cubicDiagonalDescent : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R) (s a b c p q : R) (d : Fin 10 → R)
      (τ : Fin 10 → Fin 10),
      IsUnit (2:R) → IsUnit (7:R) → q ∈ I →
      (∀ i j, i ≠ j → IsUnit (d i - d j)) → (∀ i, d (τ i)+d i ∈ I) →
      let X := d^4 + (4*q) • d
      let Z := d^2
      let V := d^3 + p • d
      let G := Algebra.adjoin R ({s • X, s • Z} ∪ ((fun r : R => (s*r) • V) '' (I : Set R)))
      let F := a • (X*X) + (8*b) • (X*V) + (12*c) • (X*Z) + (16*c) • (V*V) +
        (48*(p*b+q*a)) • (Z*V) + (36*(p*c+q*b)) • (Z*Z)
      s • F ∈ G ↔ (∃ x, s*a=s^2*x) ∧ (∃ x ∈ I, s*b=s^2*x) ∧ (∃ x, s*c=s^2*x)

/-- The exact channel annihilator for a scalar readout at coincident physical slopes Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.collidingSlopeReadout : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R) (S : R) (ι κ J : Type)
      (P : ι → κ → R) (u v : J → κ) (δ : J → R)
      (w : J → (κ → R) →ₗ[R] R) (F : κ → R),
    S ∈ I → (∀ t ∈ I, ∀ b : R, IsUnit b → IsUnit (b-t)) →
    (∀ j, w j 1=0) →
    (∀ i, ∃ (c : R) (g : κ → R), P i=c • (1 : κ → R)+S • g ∧
      ∀ j, ∃ e ∈ I, g (u j)-g (v j)=δ j*(w j g+e)) →
    (∀ j, ∃ e : R, IsUnit e ∧ F (u j)-F (v j)=δ j*(w j F+e)) →
    (∀ k, F k ∈ Ideal.span (Set.range δ)) →
    let G := Algebra.adjoin R (Set.range P)
    (S • F ∈ G ↔ ∀ j, S*δ j=0) ∧
    (∀ d : R, d • (S • F) ∈ G → ∀ j, ∃ t ∈ I, d*(S*δ j)=t*(S*δ j))

/-- The six-point logarithmic scattering algebra, blind inverse and signed gravity product at three disjoint pair cuts Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.threeCherryProduct : Prop :=
  let X : Fin 6 → ℚ := ![29/23,-13/5,2/5,-5,0,0]
  let Y : Fin 6 → ℚ := ![-8/23,-2/15,1/5,0,-5/18,0]
  let Z : Fin 6 → ℚ := ![3/5,25/91,0,1/7,2/13,0]
  let L := fun j : Fin 6 =>
    let x := X j
    let y := Y j
    let z := Z j
    let a := 1-5*y-7*z-7*y*z
    let b₀ := -x*(5+7*z)
    let c := -7*x*(1+y)
    let u := 23*y*z+8*z-1
    let v := 23*x*z+5*z+2
    let w := 23*x*y+8*x+5*y+5
    let k := -x-18*y-5
    (x-1)*(x-1-y)*(1-x*z)*(1+y)*(1-z)*(1-(1+y)*z) /
      (a*(v*k+18*z*w)-b₀*(u*k+z*w)+c*(-18*z*u+z*v))
  let Q := X*Y*Z
  let d := fun (f g : Fin 6 → ℚ) => f 0*g 0+f 1*g 1+f 2*g 2+f 3*g 3+f 4*g 4+f 5*g 5
  let paths : Fin 6 → List (Fin 6) := ![[3,5,0,2,1],[0,2,1,5,3],[1,3,5,0,2],[2,1,3,5,0],[2,5,0,3,1],[0,3,1,5,2]]
  let prod := fun (a : Fin 6 → Fin 6 → ℚ) (w : List (Fin 6)) => ((w.zip w.tail).map fun p => a p.1 p.2).prod
  let B := fun (i j : Fin 6) =>
    let u : Fin 6 → ℚ := ![0,X j,1,1+Y j,0,0]
    (prod (fun k l => if k=5 then 1-Z j*u l else if l=5 then Z j*u k-1 else u k-u l) (paths i))⁻¹
  let b : Fin 6 → ℚ × ℚ := ![(1,0),(1,0),(0,1),(0,1),(-1,-1),(-1,-1)]
  let br := fun (i j : Fin 6) => (b i).1*(b j).2-(b i).2*(b j).1
  let A := fun i : Fin 6 => br 3 5 ^ 4 / prod br ([4] ++ paths i ++ [4])
  let O := fun g : Fin 6 → ℚ => fun i : Fin 6 => d L (B i*g)
  let N := fun j : Fin 6 =>
    let x := X j
    let w := 1+Y j
    let z := Z j
    (3/(x-1)-4/(x-w)-2*z/(1-x*z))*(6/w+4/(x-w)-16*z/(1-w*z))*
      (-2*x/(1-x*z)+11/(1-z)-16*w/(1-w*z))
  (∀ (D : Type) [CommRing D] [Algebra ℚ D] (x y z : D),
    IsUnit ((x-1-y)*(1-x*z)*(1-(1+y)*z)) →
    (let w := 1+y
    let a := 1-x*z
    let m := 1-w*z
    (x*(-3*(x-w)*a+4*(x-1)*a+2*z*(x-1)*(x-w))=0 ∧
     y*(-6*(x-w)*m-4*w*m+16*z*w*(x-w))=0 ∧
     z*(2*x*(1-z)*m-11*a*m+16*w*a*(1-z))=0) ↔
    ∃! e : Fin 6 → D, (∑ i, e i)=1 ∧ ∀ i, x*e i=algebraMap ℚ D (X i)*e i ∧
      y*e i=algebraMap ℚ D (Y i)*e i ∧ z*e i=algebraMap ℚ D (Z i)*e i)) ∧
  (∀ i j, B i j ≠ 0 ∧ L j ≠ 0) ∧
  (∀ g : Fin 6 → ℚ, O (Q*g)=0 ↔ g 0=0 ∧ g 1=0) ∧
  (∃ R : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ),
    (∀ g, R (O g)=g ∧ O (R g)=g) ∧ R A=![0,0,0,0,0,10] ∧
    R A*R A=![0,0,0,0,0,100] ∧ d L (N*(R A*R A))=100 ∧
    ∀ v w, d L (N*(R v*R w))=R v 5*R w 5)

/-- Regular recovery and the exact scale ambiguity from single-tree exchanges and conservation Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindScalarExchange : Prop :=
  ∀ (R ι σ τ ρ : Type) [CommRing R] [DecidableEq ι] [DecidableEq σ]
    (L : σ → Finset ι) (C : ι → σ) (B : ρ → Finset ι)
    (T : τ → Finset σ) (r : ℕ) (a : τ) (p : ι)
    (s : ι → R) (m : τ → R) (z : R),
    let P := fun (x : ι → R) (b : τ) => ∏ h ∈ T b, ∑ i ∈ L h, x i
    let cons := fun x : ι → R => ∀ v, ∑ i ∈ B v, x i = 0
    let edge := fun i j : ι => ∃ (b c : τ) (D : Finset σ),
      C i ∉ D ∧ C j ∉ D ∧ T b = insert (C i) D ∧ T c = insert (C j) D
    0 < r → (∀ i, L (C i) = {i}) → (∀ b, (T b).card = r) →
    (∀ X : ι → Prop, X p → (∀ i j, X i → edge i j → X j) →
      (∀ v i, i ∈ B v → (∀ j ∈ B v, j ≠ i → X j) → X i) → ∀ i, X i) →
    cons s → z * s p = 1 → (∀ b, P s b * m b = 1) →
    (∀ A : Subring R, (∀ b, P s b ∈ A ∧ m b ∈ A) →
      (∀ i, z * s i ∈ A) ∧ z ^ r ∈ A) ∧
    ∀ (t : ι → R) (k : τ → R), cons t → (∀ b, P t b * k b = 1) →
      (m = k ↔ ∃ u : R, IsUnit u ∧ u ^ r = 1 ∧ ∀ i, t i = u * s i)

/-- Complete fibers of the five-label signed scalar matrix missing one channel Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fiveBlindFibres : Prop :=
  ∀ (R : Type) [CommRing R] (t T : R)
    (x y z X Y Z : Fin 3 → Rˣ),
    let good := fun (s : R) (a b d : Fin 3 → Rˣ) =>
      (∑ i, (a i : R)) = -s ∧ (∑ i, (b i : R)) = -s ∧
      ∀ i, (d i : R) = s + (a i : R) + (b i : R)
    let M := fun (a b d : Fin 3 → Rˣ) =>
      let u := fun i j => (↑((a i * b j)⁻¹) : R)
      let w := fun i => ((↑((a i)⁻¹) : R) + ↑((b i)⁻¹)) * ↑((d i)⁻¹)
      [u 0 1+u 2 0+u 2 1+w 0,
       -w 0,u 0 2+u 1 0+u 1 2+w 0,
       -u 0 1-u 2 1,-u 0 2,u 0 1+u 0 2+u 2 1+w 2,
       -u 0 1,-u 0 2-u 1 2,u 0 1+u 0 2,u 0 1+u 0 2+u 1 2+w 1,
       u 2 0+u 2 1,u 1 0,-u 2 1,w 1,u 1 0+u 2 0+u 2 1+w 1,
       -u 2 0,-u 1 0-u 1 2,-w 2,u 1 2,-u 1 0-u 2 0,u 1 0+u 1 2+u 2 0+w 2]
    good t x y z → good T X Y Z →
    (M x y z = M X Y Z ↔ ∃ c : Rˣ, T = (c : R) * t ∧
      ((c : R)^2 - 1) * t = 0 ∧ ∀ i, X i = c * x i ∧ Y i = c⁻¹ * y i)

/-- The exact image of simultaneous regular gauge probes and the ambiguity in the scalar inverse Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindProbeAssembly : Prop :=
  ∀ (R A W I : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Fintype W] [Fintype I] (l : A →ₗ[R] R) (p : W → A)
    (x y : I → A) (b : I → W → R) (Q H : A) (s : R),
    let syn := fun c : W → R => ∑ w, c w • p w
    let obs := fun g : A => fun w => l (p w * g)
    let recover := fun u : W → R => ∑ i, (∑ w, b i w * u w) • y i
    let scalar := fun w v => l (p w * (Q * p v))
    (∀ g : A, (∑ i, l (x i * g) • y i) = g) →
    (∀ i, syn (b i) = x i) → Q * H = algebraMap R A s →
    (∀ g, recover (obs g) = g) ∧
    (∀ u, (∃ g, obs g = u) ↔
      ∀ c : W → R, syn c = 0 → (∑ w, c w * u w) = 0) ∧
    (∀ c : W → R, (∀ w, (∑ v, scalar w v * c v) = 0) ↔ Q * syn c = 0) ∧
    (∀ g (c : W → R), (∀ w, (∑ v, scalar w v * c v) = s * obs g w) ↔
      Q * (syn c - H * g) = 0) ∧
    (∀ g (c : W → R), (∀ h, (∑ w, c w * obs h w) = l (H * (g * h))) ↔
      syn c = H * g) ∧
    (∀ g h (c : W → R), syn c = H * g →
      (∑ w, c w * obs h w) = l (H * (g * h)) ∧
      (∀ w, (∑ v, scalar w v * c v) = s * obs g w))

/-- A one-sided restriction of the inverse residue tensor identifies the full marked adjoint Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.severalFaceAdjoint : Prop :=
  ∀ (R A B I J : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Fintype I] [Fintype J]
    (p : A →ₐ[R] B) (l : A →ₗ[R] R) (d : B →ₗ[R] R)
    (x y : I → A) (a b : J → A) (N : A),
    (∀ g, (∑ i, l (x i * g) • y i) = g) →
    (∀ z, (∑ j, d (p (b j) * z) • p (a j)) = z) →
    (∀ g, p g = 0 → N * g = 0) →
    (∀ g, (∑ i, l (x i * g) • p (y i)) =
            ∑ j, l (N * a j * g) • p (b j)) →
    (∀ g h, l (N * g * h) = d (p g * p h)) ∧
    (∀ g, N * g = 0 ↔ p g = 0) ∧
    (∀ v, (∀ g, p g = 0 → v * g = 0) ↔ ∃ z, v = N * z) ∧
    (∀ H, (∀ g, l (H * g) = d (p g)) → H = N)

/-- Prescribing the gradient and Hessian at one scattering marking and separating two distinct markings Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.scatteringInteriorJets : Prop :=
  ∀ (F ι : Type) [Field F] [Fintype ι] [DecidableEq ι],
    let good := fun z : ι → F => Function.Injective z ∧ ∀ i, z i ≠ 0 ∧ z i ≠ 1
    let G := fun (z u v : ι → F) (w : ι → ι → F) (i : ι) =>
      u i / z i + v i / (z i - 1) + ∑ j ∈ Finset.univ.erase i, w i j / (z i - z j)
    let H := fun (z u v : ι → F) (w : ι → ι → F) (i j : ι) =>
      if i = j then
        -(u i / (z i)^2 + v i / (z i - 1)^2) -
          ∑ k ∈ Finset.univ.erase i, w i k / (z i - z k)^2
      else w i j / (z i - z j)^2
    ∀ (x : ι → F), good x →
      (∀ (g : ι → F) (h : ι → ι → F), (∀ i j, h i j = h j i) →
        ∃! p : (ι → F) × (ι → F) × (ι → ι → F),
          (∀ i, p.2.2 i i = 0) ∧ (∀ i j, p.2.2 i j = p.2.2 j i) ∧
          G x p.1 p.2.1 p.2.2 = g ∧ H x p.1 p.2.1 p.2.2 = h) ∧
      (∀ (y : ι → F), good y → x ≠ y → ∀ (a b : ι → F),
        (∀ (u v : ι → F) (w : ι → ι → F), (∀ i, w i i = 0) →
          (∀ i j, w i j = w j i) →
          (∑ i, (a i * G x u v w i + b i * G y u v w i)) = 0) →
        a = 0 ∧ b = 0)

/-- Signed soft determinant for independently ordered insertion paths at all multiplicities Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softPathGram : Prop :=
  ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (M : Matrix ι ι F) (x : Fin (n+1) → F) (_hx : ∀ i, x i ≠ 0)
    (σ : ι → Equiv.Perm (Fin (n+1))),
    let D := fun (b : ι) (j : Fin n) (i : Fin (n+1)) =>
      (if σ b j.succ = i then (1:F) else 0) -
      (if σ b j.castSucc = i then (1:F) else 0)
    let G : Matrix (Fin n × ι) (Fin n × ι) F := Matrix.of fun p q =>
      M p.2 q.2 * ∑ i, D p.2 p.1 i * D q.2 q.1 i / x i
    G.det = ((∑ i, x i) / ∏ i, x i) ^ Fintype.card ι * M.det ^ n

/-- Nine signed scalar readings in two first words recover the six-point Mandelstam table Proposed by Kernel I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoCyclicCalibration : Prop :=
  let A : Fin 9 → List (Fin 6) := fun i => if i.val < 7 then [0,2,4,1,3,5] else [0,2,1,4,3,5]
  let B : Fin 9 → List (Fin 6) := ![[0,2,1,5,3,4],
    [0,3,1,5,2,4],
    [0,3,4,2,1,5],
    [0,2,5,1,4,3],
    [0,4,3,1,2,5],
    [0,2,5,1,3,4],
    [0,2,4,3,1,5],
    [0,2,5,1,3,4],
    [0,2,4,3,1,5]]
  let trees : List (List ℕ) := [[0, 2, 4], [1, 3, 5], [0, 3, 6], [0, 4, 6], [1, 3, 6], [1, 4, 6], [1, 4, 7], [1, 5, 7], [2, 4, 7], [2, 5, 7], [2, 5, 8], [2, 0, 8], [3, 5, 8], [3, 0, 8]]
  let hit : Fin 9 → List (List ℕ) := ![[[0, 4, 6]],
    [[1, 3, 6]],
    [[1, 5, 7]],
    [[2, 0, 8]],
    [[3, 5, 8]],
    [[0, 3, 6], [3, 0, 8]],
    [[1, 3, 5], [0, 3, 6], [1, 3, 6], [3, 5, 8], [3, 0, 8]],
    [[3, 0, 8]],
    [[3, 5, 8], [3, 0, 8]]]
  let code := fun l : List (Fin 6) =>
    let u := (l.map fun j => 2^j.val).sum
    min u (63-u)
  let chan := fun l : List (Fin 6) =>
    ((List.range 6).map fun i => code (((l++l).drop i).take 2)) ++
    ((List.range 3).map fun i => code (((l++l).drop i).take 3))
  let gaps := fun a b : List (Fin 6) =>
    ((List.range 6).filter fun i => a.idxOf (b[i]!) > a.idxOf ((b++b)[i+1]!)).length
  let miss := fun l : List (Fin 6) =>
    l.eraseDups.length=6 ∧ l.length=6 ∧ (chan l).all (fun j => !([3,12,15,19].contains j))=true
  let neg := fun i : Fin 9 => i.val == 6 || i.val == 8
  (∀ i : Fin 9, miss (A i) ∧ miss (B i) ∧
    gaps (A i) (B i) = (if neg i then 2 else 3) ∧
    (trees.filter fun t => t.all (fun j => (chan (B i)).contains ((chan (A i))[j]!))) = hit i) ∧
  ∀ (R : Type) [CommRing R] (h2 : IsUnit (2:R)) (s : Fin 6 → Fin 6 → R) (m : Fin 9 → R),
  let P := s 0 2 + s 0 4 + s 2 4
  let T := s 1 2 + s 1 4 + s 2 4
  let J := s 1 3 + s 1 4 + s 3 4
  let L := fun i : Fin 9 => if i.val < 7 then
      [s 0 2,s 2 4,s 1 4,s 1 3,s 3 5,s 0 5,P,T,J]
    else [s 0 2,s 1 2,s 1 4,s 3 4,s 3 5,s 0 5,s 0 1+s 0 2+s 1 2,T,J]
  (∀ i, s i i = 0) → (∀ i j, s i j = s j i) → (∀ i, ∑ j, s i j = 0) →
  (∀ i, ∀ z ∈ L i, IsUnit z) →
  (∀ i, m i = (if neg i then (-1:R) else 1) *
    ((hit i).map fun t => Ring.inverse (((L i).getD (t[0]!) 0) * ((L i).getD (t[1]!) 0) * ((L i).getD (t[2]!) 0))).sum) →
  let div := fun v w : R => v * Ring.inverse w
  let v := div (m 7) (-m 8-m 7)
  let Y := v*m 4
  let X := m 5-Y
  let Z := -m 6-m 5-m 1-m 4
  let W := Z*v
  let b := div X (m 1)
  let p := div W (m 1)
  let j := b * div W Y
  let g' := div Y (m 3)
  let u' := div Y (m 7)
  let f := div j (1+g'+u')
  let g := g'*f
  let u := u'*f
  let e := div X (m 0)*f
  let t := div Z (m 2)*f
  let r := W*b*f
  let n := t-e-v
  let c := p-1-b
  let l := t-g-b
  let d := p-f-e
  let h := j-1-v
  IsUnit (-m 8-m 7) ∧ IsUnit Y ∧ IsUnit (1+g'+u') ∧
  r*(s 0 2)^3=1 ∧
  (∀ i : Fin 15,
    (![ -(1+n+c+v),1,n,c,v,l,f,g,d,-(1+l+b+h),b,h,u,e,-(c+g+b+u)] : Fin 15 → R) i * s 0 2 =
    (![s 0 1,s 0 2,s 0 3,s 0 4,s 0 5,s 1 2,s 1 3,s 1 4,s 1 5,s 2 3,s 2 4,s 2 5,s 3 4,s 3 5,s 4 5] : Fin 15 → R) i)

/-- Path residues and the inverse of a cyclic insertion matrix over rings Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindInsertionResidues : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (p q : I → Equiv.Perm (Fin (n+1)))
      (M N : Matrix I I R) (u b : Fin (n+1) → R) (c : R),
      let D := fun (s : Equiv.Perm (Fin (n+1))) =>
        Matrix.of (fun (i : Fin n) (k : Fin (n+1)) =>
          (if s i.castSucc = k then (1:R) else 0) - (if s i.succ = k then (1:R) else 0))
      let T := fun (s : Equiv.Perm (Fin (n+1))) =>
        Matrix.of (fun (i : Fin n) (k : Fin (n+1)) =>
          if (s.symm k).val ≤ i.val then (1:R) else 0)
      let U := Matrix.of (fun i j => (if i = j then u i else 0) - c * u i * u j)
      let S := Matrix.of (fun (i j : I × Fin n) =>
        M i.1 j.1 * (D (p i.1) * Matrix.diagonal b * (D (q j.1)).transpose) i.2 j.2)
      let K := Matrix.of (fun (i j : I × Fin n) =>
        N i.1 j.1 * (T (q i.1) * U * (T (p j.1)).transpose) i.2 j.2)
      (∀ (s : Equiv.Perm (Fin (n+1))), D s * (T s).transpose = 1 ∧
        ∀ v : Fin (n+1) → R, (∑ i, v i) = 0 →
          (D s).transpose.mulVec ((T s).mulVec v) = v) ∧
      (M * N = 1 → (∀ i, b i * u i = 1) → c * (∑ i, u i) = 1 → S * K = 1 ∧ K * S = 1)

/-- Inserting a leaf beside a fixed label preserves exactly the old common intervals Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.blindGraftIntervals : Prop :=
  ∀ {ι : Type} {n : ℕ} (_hn : 2 ≤ n)
      (p q : ι → Fin n) (a b : ι),
      let free := fun (r : ι → Fin n) (c : ι) =>
        0 < (r c).val ∧ (r c).val + 1 < n
      let gap := fun (r : ι → Fin n) (c : ι) (u : Bool) =>
        if u then 0 < (r c).val else (r c).val + 1 < n
      let pos := fun (r : ι → Fin n) (u : Bool) (i : Option ι) =>
        match i with
        | none => if u then 0 else n
        | some k => if u then (r k).val + 1 else (r k).val
      let intv := fun (f : Option ι → ℕ) (S : Set (Option ι)) =>
        ∀ i j k : Option ι, i ∈ S → k ∈ S → f i ≤ f j → f j ≤ f k → j ∈ S
      let old := fun (r : ι → Fin n) (S : Set (Option ι)) =>
        ∀ i j k : ι, some i ∈ S → some k ∈ S → r i ≤ r j → r j ≤ r k → some j ∈ S
      free p a ∨ free q b →
      ∃ u v : Bool, gap p a u ∧ gap q b v ∧
        ∀ S : Set (Option ι), (intv (pos p u) S ∧ intv (pos q v) S) ↔
          (S = Set.univ ∨ S = {none} ∨ (none ∉ S ∧ old p S ∧ old q S))

/-- Two conserving six-gluon inputs with identical standard scalar matrices and different signed double-cut squares Proposed by Lemma I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoCutScalarLoss : Prop :=
  let L : ℕ → ℚ × ℚ := fun i =>
    ([(1,0),(1,0),(0,1),(1/4,1),(1/2,1),(1/2,1)] : List (ℚ × ℚ)).getD i (0,0)
  let R := fun (d : ℚ) (i : ℕ) =>
    ([(1,0),(0,1),(4/3,1),(4/3,2),(-d,1),(d-8/3,-4)] : List (ℚ × ℚ)).getD i (0,0)
  let det := fun u v : ℚ × ℚ => u.1*v.2-u.2*v.1
  let a := fun i j : ℕ => det (L i) (L j)
  let b := fun (d : ℚ) (i j : ℕ) => det (R d i) (R d j)
  let s := fun (d : ℚ) (i j : ℕ) => a i j*b d i j
  let t := fun (d : ℚ) (i j k : ℕ) => s d i j+s d i k+s d j k
  let cut := fun i j : ℕ =>
    (i == 0 && j == 1) || (i == 1 && j == 0) || (i == 4 && j == 5) || (i == 5 && j == 4)
  let ids := List.range 6
  let ok := fun d : ℚ =>
    (ids.map fun i => (L i).1 * (R d i).1).sum = 0 ∧
    (ids.map fun i => (L i).1 * (R d i).2).sum = 0 ∧
    (ids.map fun i => (L i).2 * (R d i).1).sum = 0 ∧
    (ids.map fun i => (L i).2 * (R d i).2).sum = 0 ∧
    s d 0 2 = 1 ∧ t d 0 1 2 = -1/3 ∧
    (ids.all fun i => ids.all fun j =>
      (i ≥ j || ((s d i j == 0) == cut i j)) &&
      (ids.all fun k => i ≥ j || j ≥ k || t d i j k != 0)) = true
  let edges := fun w : List ℕ => w.zip (w.drop 1 ++ w.take 1)
  let free := fun w : List ℕ => (edges w).all (fun v => !(cut v.1 v.2))
  let gluon := fun w : List ℕ => a 0 2 ^ 4 / ((edges w).map fun v => a v.1 v.2).prod
  let residue := fun (d : ℚ) (w : List ℕ) =>
    let q := edges w
    if (q.filter (fun v => cut v.1 v.2)).length == 2 then
      a 0 2 ^ 4 * (q.map fun v => if cut v.1 v.2 then b d v.1 v.2 else (a v.1 v.2)⁻¹).prod
    else 0
  let ps : List (List ℕ) := [[3,2,0],[0,2,3],[2,0,3],[3,0,2],[2,3,0],[0,3,2]]
  let B := fun p : List ℕ => [4] ++ p ++ [5,1]
  let C := fun p : List ℕ => [4] ++ p ++ [1,5]
  let K := fun (d : ℚ) (q p : List ℕ) =>
    - (p.map fun i => s d 4 i + ((p.filter fun j =>
      (p.idxOf j < p.idxOf i) && (q.idxOf j < q.idxOf i)).map (fun j => s d i j)).sum).prod
  let square := fun d : ℚ => (ps.map fun q =>
    residue d (C q) * (ps.map fun p => K d q p * gluon (B p)).sum).sum
  let scalar := fun (d : ℚ) (p q : List ℕ) =>
    let leaf := fun i : ℕ => ((B q).idxOf i,(B q).idxOf i,(1 : ℚ))
    let join := fun (r : ℚ) (u v : ℕ × ℕ × ℚ) =>
      (min u.1 v.1,max u.2.1 v.2.1,
        if u.2.1+1 == v.1 then u.2.2*v.2.2/r else
        if v.2.1+1 == u.1 then -(u.2.2*v.2.2)/r else 0)
    let plus := fun u v : ℕ × ℕ × ℚ => (u.1,u.2.1,u.2.2+v.2.2)
    let i := p.getD 0 0
    let j := p.getD 1 0
    let k := p.getD 2 0
    let A := leaf 4
    let X := leaf i
    let Y := leaf j
    let Z := leaf k
    let H := leaf 5
    let AX := join (s d 4 i) A X
    let XY := join (s d i j) X Y
    let YZ := join (s d j k) Y Z
    let ZH := join (s d k 5) Z H
    let U := join (t d 4 i j)
    let V := join (t d i j k)
    let W := join (t d j k 5)
    let AXY := plus (U A XY) (U AX Y)
    let XYZ := plus (V X YZ) (V XY Z)
    let YZH := plus (W Y ZH) (W YZ H)
    let J := join (s d 5 1)
    let G := join (s d 4 1)
    let AXYZ := plus (J A XYZ) (plus (J AX YZ) (J AXY Z))
    let XYZH := plus (G X YZH) (plus (G XY ZH) (G XYZ H))
    (join 1 A XYZH).2.2 + (join 1 AX YZH).2.2 +
      (join 1 AXY ZH).2.2 + (join 1 AXYZ H).2.2
  let matrix := fun d : ℚ => ps.map fun p => ps.map (scalar d p)
  ok 1 ∧ ok (5/3) ∧
    (ids.all fun i => ids.all fun j => i ≥ j || ((a i j == 0) == cut i j)) = true ∧
    (ps.all (fun p => free (B p))) = true ∧
    ps.map (fun p => gluon (B p)) = [16,16,-8,-8,-8,-8] ∧
    matrix 1 = matrix (5/3) ∧
    square 1 = -36992/27 ∧ square (5/3) = -67712/27 ∧ square 1 ≠ square (5/3)

/-- Nine normalized reciprocal scalar readings recover the six-label mass table Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.nineBlindMeasurements : Prop :=
  ∀ (R : Type) [CommRing R] (K : Subring R)
    (a b c d e f u v q l w : R),
    let measured := fun x : R => ∃ r ∈ K, x * r = 1
    (∀ x y : R, x ∈ K → x * y = 1 → y ∈ K) →
    a + b + c = 1 → d + e + f = 1 →
    measured (w*a*e) → measured (w*b*d) → measured (w*b*f) →
    measured (w*c*d) → measured (w*c*e) → measured (w*a*q*v) →
    measured (w*d*q*u) → measured (w*v*q*u) → measured (w*(q-a-u)*l*c) →
    a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ d ∈ K ∧ e ∈ K ∧ f ∈ K ∧
    u ∈ K ∧ v ∈ K ∧ q ∈ K ∧ l ∈ K ∧ measured w ∧ w ∈ K ∧
    q-a-u ∈ K ∧ q-d-v ∈ K ∧ l-(q-a-u)-f ∈ K ∧ l-c-v ∈ K ∧
    c-d-e-l ∈ K ∧ a-e-f-q ∈ K ∧ -a-l+v-u ∈ K ∧ a-d-e-v ∈ K

/-- A family of quotient pencils determines the full multiplication algebra Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.quartetPencilAlgebra : Prop :=
  ∀ (R A V X Y I : Type) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (F : V ≃ₗ[R] A)
    (q d : I → A) (P : I → Y →ₗ[R] A) (K : I → X →ₗ[R] Y)
    (L H : I → V →ₗ[R] Y),
    (∀ (i : I) (y : Y), P i y = 0 ↔ ∃ x : X, K i x = y) →
    (∀ i : I, IsUnit (d i)) →
    (∀ (i : I) (v : V), P i (L i v) = d i * F v) →
    (∀ (i : I) (v : V), P i (H i v) = d i * (q i * F v)) →
    Algebra.adjoin R (Set.range q) = ⊤ →
    let solves := fun T : I → V →ₗ[R] V =>
      ∀ (i : I) (v : V), ∃ x : X, K i x = H i v - L i (T i v)
    (∃! T : I → V →ₗ[R] V, solves T) ∧
    ∀ T : I → V →ₗ[R] V, solves T →
      (∀ (i : I) (v : V), F (T i v) = q i * F v) ∧
      (∀ (i j : I) (v : V), T i (T j v) = T j (T i v)) ∧
      (∀ U : V →ₗ[R] V,
        (∀ (i : I) (v : V), U (T i v) = T i (U v)) ↔
        ∃! a : A, ∀ v : V, F (U v) = a * F v) ∧
      (∀ w : V, ∃! U : V →ₗ[R] V,
        (∀ (i : I) (v : V), U (T i v) = T i (U v)) ∧ U (F.symm 1) = w)

/-- Two complementary pivot equations give unique six-word scalar calibration over rings Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixSquareCalibration : Prop :=
  ∀ (R : Type) [CommRing R]
    (m05 U24 U03 U23 U15 U13 U04 U01 U44 U14 U34 U45 : R),
    let fit := fun (P w a b c d u v ρ : R) =>
      a * U24 = 1 ∧ u * (U03 - 1) = 1 ∧ b * (U23 - 1) = 1 ∧
      c * (b * U15) = 1 ∧ v * (b*c*U13 - 1) = 1 ∧
      d * (a*u*(U04-U01-U24*U03)) = 1 ∧
      w = u*d*v*(U44-U14-U34-U04+U01) ∧
      c*U45*(P-(1+a)*w) = P+c*w ∧
      a*d*U01*((1+a+c)*w-(1+b)*P) = 1+d*P ∧ ρ = m05*P*w
    ∀ P w a b c d u v ρ : R, fit P w a b c d u v ρ →
      let D := c*U45-1
      let E := -d*(1+a*U01*(1+b))
      E*P + a*d*U01*D*(P-(1+a)*w) = 1 ∧
      (∀ X y h i j k r s σ : R, fit X y h i j k r s σ →
        X = P ∧ y = w ∧ h = a ∧ i = b ∧ j = c ∧ k = d ∧ r = u ∧ s = v ∧ σ = ρ)

/-- An explicit corank-one scattering Hessian and its nonzero cubic at every size Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.scatteringCubicFold : Prop :=
  ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]
      (x : ι → F) (p q : ι), Function.Injective x →
      (∀ i, x i ≠ 0 ∧ x i ≠ 1) → p ≠ q → x p + x q ≠ 1 →
    let u := fun i => if i = p then (x q - x p) * x p ^ 2 else
      if i = q then (x p - x q) * x q ^ 2 else x i ^ 2 * (x i - 1)
    let v := fun i => if i = p then (x p - x q) * (x p - 1) ^ 2 else
      if i = q then (x q - x p) * (x q - 1) ^ 2 else -x i * (x i - 1) ^ 2
    let w := fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (x p - x q)^2 else 0
    let k := fun i => if i = p ∨ i = q then (1:F) else 0
    let H := fun (a : ι → F) i =>
      -(u i / (x i)^2 + v i / (x i - 1)^2) * a i -
        ∑ j ∈ Finset.univ.erase i, w i j * (a i - a j) / (x i - x j)^2
    let T := ∑ i, (2 * (u i / (x i)^3 + v i / (x i - 1)^3) * (k i)^3 +
        ∑ j ∈ Finset.univ.erase i, w i j * (k i - k j)^3 / (x i - x j)^3)
    (∀ i, u i / x i + v i / (x i - 1) + ∑ j ∈ Finset.univ.erase i, w i j / (x i - x j) = 0) ∧
    (∀ a, H a = 0 ↔ ∃ t : F, ∀ i, a i = t * k i) ∧ k p = 1 ∧
    T = -2 * (x p - x q)^2 * (x p + x q - 1) / (x p * (x p - 1) * x q * (x q - 1)) ∧
    T ≠ 0

/-- Ordinary trace determinant of all cyclic insertions over the soft scattering roots Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.softTraceFrame : Prop :=
  ∀ (F ι : Type) [Field F] [Fintype ι] [DecidableEq ι] (n : ℕ)
    (H : Matrix ι ι F) (a : ι → Fin (n+1) → F) (y : ι → Fin n → F)
    (v : Fin (n+1) → F) (σ : ι → Equiv.Perm (Fin (n+1))),
    (∀ x j i, y x j ≠ a x i) →
    (∀ x j, ∑ i, v i / (y x j - a x i) = 0) →
    let Q := fun x j i => (y x j - a x 0) / (y x j - a x i)
    let M : Matrix (Fin n × ι) (Fin n × ι) F := Matrix.of fun p q =>
      H p.2 q.2 * (Q q.2 q.1 (σ p.2 p.1.succ) - Q q.2 q.1 (σ p.2 p.1.castSucc))
    (M * M.transpose).det *
        (∏ x, ((∏ i : Fin n, v i.succ) * (Matrix.vandermonde (fun i : Fin n => a x i.succ)).det)^2) =
      (H * H.transpose).det ^ n *
        ∏ x, ((-(∑ i, v i)) ^ n * (Matrix.vandermonde (y x)).det)^2

/-- The exact conserving phase schemes and cyclic gauge invariants of both physical controls Proposed by Kernel II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.chiralControlPhases : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (i : R), i^2 = -1 →
    let x : Fin 7 → R := ![1,0,1,1,1,1,1]
    let y : Fin 7 → R := ![0,1,1,-1,0,2,-2]
    let u : Fin 7 → R := ![-4-4*i,0,4,4,4,-4+2*i,-4+2*i]
    let v : Fin 7 → R := ![0,-4-4*i,4,-4,8,-5+i,-3-i]
    let admissible := fun a : Fin 7 → R =>
      a 0 = 1 ∧ (∀ j, a j ^ 4 = 1) ∧
      (∑ j, a j * x j * u j) = 0 ∧ (∑ j, a j * x j * v j) = 0 ∧
      (∑ j, a j * y j * u j) = 0 ∧ (∑ j, a j * y j * v j) = 0
    let phase := fun e : R =>
      ![1,1,1+(i-1)*e,1+(i-1)*e,1-2*e,1-2*e,1-2*e]
    let b := fun (a : Fin 7 → R) (j k : Fin 7) =>
      (a j*u j)*(a k*v k) - (a k*u k)*(a j*v j)
    let s := fun (a : Fin 7 → R) (j k : Fin 7) =>
      (x j*y k-x k*y j)*b a j k
    (∀ a, admissible a ↔ ∃ e : R, e^2 = e ∧ a = phase e) ∧
    (∀ e : R, e^2 = e →
      s (phase e) 0 1 = 32*i ∧ s (phase e) 0 2 = -16-16*i+32*e ∧
      (∀ j k, b (phase e) j k ^ 4 = b 1 j k ^ 4) ∧
      (∀ σ : Equiv.Perm (Fin 7), (∏ j, b (phase e) j (σ j)) = ∏ j, b 1 j (σ j))) ∧
    (∀ d : Fin 6 → R, d 0 = 1 → (∀ j, d j ^ 4 = 1) →
      2*d 0 - d 1 = 4*d 4 - 3*d 5 →
      -d 2 + 2*d 3 = 4*d 4 - 3*d 5 →
      d 0 - d 1 = 5*d 4 - 5*d 5 →
      2*d 2 - 2*d 3 = 5*d 4 - 5*d 5 →
      d = 1)

/-- A cyclic parity arrangement keeps every short tree interval separated after one adjacent swap Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.evenOddAllowedSwaps : Prop :=
  ∀ (n : ℕ), 7 ≤ n →
    let p := fun i : ℕ => if i % 2 = 0 then i / 2 else (n+1)/2 + i/2
    let edge := fun i j : ℕ => i+1 = j ∨ (i+1 = n ∧ j = 0)
    let move := fun s t i : ℕ => if i = s then t else if i = t then s else i
    (∀ i : ℕ, i < n → p i < n) ∧
    (∀ i j : ℕ, i < n → j < n → p i = p j → i = j) ∧
    ∀ a k : ℕ, 2 ≤ k → k ≤ n/2 → a+k ≤ n → (2*k = n → a = 0) →
      let inside := fun i : ℕ => a ≤ i ∧ i < a+k
      let consecutive := fun f : ℕ → ℕ => ∃ z : ℕ → ℕ,
        (∀ i : ℕ, i < k → inside (z i)) ∧
        (∀ j : ℕ, inside j → ∃ i : ℕ, i < k ∧ z i = j) ∧
        (∀ i : ℕ, i+1 < k → edge (f (z i)) (f (z (i+1))))
      (∀ i j : ℕ, inside i → inside j → i % 2 = 0 → j % 2 = 1 →
        p i + 3 ≤ p j ∧ p j + 3 ≤ p i + n) ∧
      ¬consecutive p ∧
      ∀ s t : ℕ, s < n → t < n → edge s t →
        ¬consecutive (fun i => move s t (p i))

/-- A polynomial variation of two attached momentum subtrees preserves compatible cuts and detects unequal weights Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.subtreeMomentumTransfer : Prop :=
  ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι]
      (p : ι → Matrix (Fin 2) (Fin 2) R) (A B : Finset ι)
      (C : Matrix (Fin 2) (Fin 2) R) (η : ι → R) (α β : R),
    Disjoint A B → (∀ i ∈ A, η i = α) → (∀ i ∈ B, η i = β) →
    let P := ∑ i ∈ A, p i
    let Q := ∑ i ∈ B, p i
    let u := fun i => p i + (if i ∈ A then p i * C * Q else 0)
                           - (if i ∈ B then P * C * p i else 0)
    (∑ i, u i) = ∑ i, p i ∧
    (∑ i, η i • u i) = (∑ i, η i • p i) + (α-β) • (P * C * Q) ∧
    ∀ S : Finset ι,
      S ⊆ A ∨ S ⊆ B ∨ (Disjoint S A ∧ Disjoint S B) ∨ A ∪ B ⊆ S →
      (∑ i ∈ S, u i).det = (∑ i ∈ S, p i).det *
         (if S ⊆ A then (1+C*Q).det else if S ⊆ B then (1-P*C).det else 1)

/-- Exact fourth-root ambiguity of paired chiral observations after alignment of the projective spinors Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.pairedPhaseFibres : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (o u : ι)
    (E F : ι → ι → Prop) (p : ι → Fin 4 → R) (s t : ι → ι → R),
    let M := Fintype.card ι - 4
    let obs := fun (A : Rˣ) (a : ι → Rˣ) => ∀ i j, E i j →
      a i ^ 4 * a j ^ 4 = A ^ M * (∏ k, a k) ^ 2
    let cons := fun (d : ι → Rˣ) => ∀ k, ∑ i, (d i : R) * p i k = 0
    let tab := fun (z : Rˣ) (d : ι → Rˣ) =>
      ∀ i j, t i j = ((z * d i * d j : Rˣ) : R) * s i j
    6 ≤ Fintype.card ι → E o u →
    (∀ i, Relation.ReflTransGen (fun j k => ∃ l, E j l ∧ E k l) o i) →
    (∀ i j, F i j → IsUnit (s i j)) →
    ((∃ (A B : Rˣ) (a b : ι → Rˣ), a o = 1 ∧ b o = 1 ∧
        obs A a ∧ obs B b ∧ cons (a*b) ∧ tab (A*B) (a*b) ∧
        ∀ i j, F i j → t i j = s i j) ↔
     ∃ (z : Rˣ) (d : ι → Rˣ), d o = 1 ∧ (∀ i, d i ^ 4 = 1) ∧
        z ^ M * (∏ i, d i) ^ 2 = 1 ∧ cons d ∧ tab z d ∧
        ∀ i j, F i j → z * d i * d j = 1)

/-- The exact bounded coefficient ideals of observations under the residual helicity-frame rotations Proposed by Kernel II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.helicityFrameImage : Prop :=
  ∀ (R : Type) [CommRing R] (m : ℕ), 0 < m → IsUnit (m : R) →
    ∀ (w : R), IsUnit w → w^m = 1 →
    (∀ i j : ℕ, i % m ≠ j % m → IsUnit (w^i - w^j)) →
    ∀ (ι : Type) (c : ι → R) (h : ι → ℕ) (b : R) (k : ℕ),
    let reading := fun (i : ι) (j : Fin m) => c i * (w^(h i))^j.val
    let words := {z : R | ∃ l : List ι, l.length < m ∧ (l.map h).sum % m = k % m ∧ (l.map c).prod = z}
    (fun j : Fin m => b * (w^k)^j.val) ∈ Algebra.adjoin R (Set.range reading) ↔
      b ∈ Ideal.span words

/-- Regular recovery by finite fourth-root averaging on the separated conservation locus Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.fourthPowerCalibration : Prop :=
  ∀ (R ι σ : Type) [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ]
    (K : Subring R) (χ : ZMod 4 → R) (d : ι → R)
    (c : σ → R) (v : σ → ι → ℕ),
    let G := ι → ZMod 4
    let T := fun (g : G) (i : ι) => χ (g i) * d i
    let f := fun g : G => ∑ j, c j * ∏ i, (T g i) ^ (v j i)
    let D := ∏ g ∈ (Finset.univ : Finset G).erase 0, f g
    χ 0 = 1 → (∀ a b : ZMod 4, χ (a+b) = χ a * χ b) →
    (∀ a : ZMod 4, χ a ∈ K ∧ χ a ^ 4 = 1) →
    (∀ k : ℕ, ¬ 4 ∣ k → IsUnit (1 - χ 1 ^ k)) →
    (∀ i, d i ^ 4 ∈ K) → (∀ j, c j ∈ K) → f 0 = 0 →
    D ∈ K ∧ (∀ i, D * d i ∈ K) ∧
    ((∀ g : G, g ≠ 0 → IsUnit (f g)) →
      (∀ x y : R, x ∈ K → x * y = 1 → y ∈ K) →
      ∀ i, d i ∈ K)

/-- Twelve signed common-tree readings determine the six-label mass table up to its exact cubic scale Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixSignedTreeRecovery : Prop :=
  ∀ (R : Type) [CommRing R],
    let chart := fun (p : Fin 15 → R) (s : ℕ → Rˣ) =>
      p 0 + p 1 + p 2 + p 3 + p 4 = 0 ∧
      p 0 + p 5 + p 6 + p 7 + p 8 = 0 ∧
      p 1 + p 5 + p 9 + p 10 + p 11 = 0 ∧
      p 2 + p 6 + p 9 + p 12 + p 13 = 0 ∧
      p 3 + p 7 + p 10 + p 12 + p 14 = 0 ∧
      p 4 + p 8 + p 11 + p 13 + p 14 = 0 ∧
      p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10 + p 11 + p 12 + p 13 + p 14 = 0 ∧
      (s 58 : R) = p 1 ∧
      (s 42 : R) = p 1 + p 3 + p 10 ∧
      (s 40 : R) = p 13 ∧
      (s 34 : R) = p 8 ∧
      (s 20 : R) = p 10 ∧
      (s 18 : R) = p 7 ∧
      (s 26 : R) = p 1 + p 4 + p 11 ∧
      (s 30 : R) = p 4 ∧
      (s 24 : R) = p 12 ∧
      (s 28 : R) = p 0 + p 4 + p 8 ∧
      (s 10 : R) = p 6
    let words : Fin 6 → List ℕ := ![[1, 5, 3, 4, 2], [2, 3, 4, 1, 5], [2, 3, 5, 1, 4], [2, 4, 1, 3, 5], [2, 4, 3, 1, 5], [2, 5, 3, 1, 4]]
    let pairs : Fin 12 → Fin 6 × Fin 6 := ![(0,5), (2,4), (0,3), (2,3), (1,5), (1,3), (0,4), (0,1), (4,4), (1,4), (3,4), (4,5)]
    let mask := fun (x : List ℕ) => (x.map (fun i => (2 : ℕ)^i)).sum
    let leaf := fun (x y : List ℕ) => if x = y ∧ x.length = 1 then [(false, ([] : List ℕ))] else []
    let step := fun (f : List ℕ → List ℕ → List (Bool × List ℕ)) (x y : List ℕ) =>
      if x.length = 1 then leaf x y else
      (List.range (x.length - 1)).flatMap fun j =>
        let k := j + 1
        [false,true].flatMap fun rev =>
          let a := if rev then y.drop (y.length - k) else y.take k
          let b := if rev then y.take (y.length - k) else y.drop k
          if mask (x.take k) = mask a then
            (f (x.take k) a).flatMap fun l =>
              (f (x.drop k) b).map fun r =>
                ((rev != l.1) != r.1, (if x.length = 5 then [] else [mask x]) ++ l.2 ++ r.2)
          else []
    let trees := fun (i : Fin 12) =>
      step (step (step (step leaf))) (words (pairs i).1) (words (pairs i).2)
    let obs := fun (s : ℕ → Rˣ) (i : Fin 12) =>
      ((trees i).map (fun t =>
        let w := (t.2.map (fun a => (↑((s a)⁻¹) : R))).prod
        if t.1 then -w else w)).sum
    ∀ (p q : Fin 15 → R) (s t : ℕ → Rˣ),
      chart p s → chart q t →
      (obs s = obs t ↔ ∃ ζ : Rˣ, ζ ^ 3 = 1 ∧ ∀ i, q i = (ζ : R) * p i)

/-- The full characteristic polynomial of the weighted scattering Hessian on the Jacobi family Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.jacobiScatteringHessian : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (x : Fin n → F) (a b c : F),
    Function.Injective x → (∀ i, x i ≠ 0 ∧ x i ≠ 1) →
    (∀ i, a / x i + b / (x i - 1) +
      ∑ j ∈ Finset.univ.erase i, 2 * c / (x i - x j) = 0) →
    let H : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
      if i = j then -(a / (x i)^2 + b / (x i - 1)^2 +
        ∑ l ∈ Finset.univ.erase i, 2 * c / (x i - x l)^2)
      else 2 * c / (x i - x j)^2
    ∀ u : F, (H * Matrix.diagonal (fun i => x i * (x i - 1)) +
      Matrix.diagonal (fun _ => u)).det =
      ∏ k : Fin n, (u + ((k.val : F) + 1) * (a + b + c * (2 * ((n : F) - 1) - k.val)))

/-- Both endpoint products and the cleared scattering determinant at arbitrary Jacobi critical tuples Proposed by Axiom II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.jacobiScatteringDeterminant : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (x : Fin n → F) (a b c : F),
    Function.Injective x → (∀ i, x i ≠ 0 ∧ x i ≠ 1) →
    (∀ i, a / x i + b / (x i - 1) +
      ∑ j ∈ Finset.univ.erase i, 2 * c / (x i - x j) = 0) →
    let H : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
      if i = j then -(a / (x i)^2 + b / (x i - 1)^2 +
        ∑ l ∈ Finset.univ.erase i, 2 * c / (x i - x l)^2)
      else 2 * c / (x i - x j)^2
    let D := ∏ i : Fin n, (a + b + c * ((n : F) - 1 + i.val))
    let A := ∏ i : Fin n, (a + c * i.val)
    let B := ∏ i : Fin n, (b + c * i.val)
    (∏ i, x i) * D = A ∧ (∏ i, (1 - x i)) * D = B ∧
      H.det * (A * B) = (-1 : F)^n * (n.factorial : F) * D^3

/-- The exact measurement algebra and recoverable weights on two intersecting branches Proposed by Kernel II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.twoBranchReadout : Prop :=
  ∀ (R S D : Type) [CommRing R] [CommRing S] [CommRing D]
    (f : R →+* D) (g : S →+* D), Function.Surjective f → Function.Surjective g →
    ∀ (ι : Type) (p : ι → R × S),
    let δ := fun z : R × S => f z.1 - g z.2
    let M := Subring.closure ({z : R × S | δ z = 0} ∪ Set.range p)
    let J := Ideal.span (Set.range fun i : ι => δ (p i))
    (∀ z : R × S, z ∈ M ↔ δ z ∈ J) ∧
    (∀ w : R × S, (∀ z : R × S, w*z ∈ M) ↔ f w.1 ∈ J ∧ g w.2 ∈ J) ∧
    (∀ y : R × S, IsUnit (δ y) →
      (∀ z : R × S, ∃ a ∈ M, ∃ b ∈ M, z = a + b*y) ∧
      (∀ w ∈ M, w*y ∈ M ↔ ∀ z : R × S, w*z ∈ M))

/-- One conserving polynomial arc detects every specified nonconstant momentum weight Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.compatiblePhaseArc : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (p : ι → Matrix (Fin 2) (Fin 2) K)
      (H : Finset (Finset ι)) (W : Finset (ι → K)),
    Finset.univ ∈ H → (∀ i, {i} ∈ H) →
    (∀ S ∈ H, ∀ T ∈ H, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) →
    (∑ i, p i) = 0 →
    (∀ S ∈ H, (∑ i ∈ S, p i).det = 0) →
    (∀ S ∈ H, S.Nonempty → S ≠ Finset.univ → (∑ i ∈ S, p i) ≠ 0) →
    (∀ η ∈ W, ∃ i j, η i ≠ η j) →
    ∃ q : ι → Matrix (Fin 2) (Fin 2) (Polynomial K),
      (∀ i a b, (q i a b).coeff 0 = p i a b) ∧ (∑ i, q i) = 0 ∧
      (∀ S ∈ H, (∑ i ∈ S, q i).det = 0) ∧
      ∀ η ∈ W, (∑ i, η i • (q i).map (fun f => f.coeff 1)) ≠ 0

/-- A triangle of absolute masses and three conservation equations recover the remaining projective weights Proposed by Lattice I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.chiralAnchorRecovery : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
      (ι : Type) [Fintype ι] [DecidableEq ι] (a b c : ι) (j : ι → ι)
      (h : ι ⊕ Fin 3 → ι ⊕ Fin 3 → R) (m : ι → ι → R)
      (q : S) (d : ι ⊕ Fin 3 → S),
    let pair := fun i k => h (Sum.inl i) (Sum.inl k)
    let edge := fun i k => (i = a ∧ k = b) ∨ (i = a ∧ k = c) ∨
      (i = b ∧ k = c) ∨ k = j i
    let L := fun i k => h (Sum.inr i) (Sum.inr k)
    let u := L 0 1
    let v := L 0 2
    let w := L 1 2
    (∀ i, j i = a ∨ j i = b ∨ j i = c) →
    (∀ i k, edge i k → IsUnit (pair i k) ∧ IsUnit (m i k) ∧
      f (m i k) = q * d (Sum.inl i) * d (Sum.inl k) * f (pair i k)) →
    d (Sum.inl a) = 1 →
    (∀ i k, L i k = L k i) → (∀ i, L i i = 0) →
    IsUnit (2:R) → IsUnit u → IsUnit v → IsUnit w →
    (∀ i : Fin 3, (∑ k, d k * f (h (Sum.inr i) k)) = 0) →
    let div := fun x y : R => x * Ring.inverse y
    let g := fun i k => div (m i k) (pair i k)
    let B := div (g b c) (g a c)
    let C := div (g b c) (g a b)
    let Q := div (g a b) B
    let A := fun i => if i = a then (1:R) else if i = b then B else C
    let D := fun i => div (g i (j i)) (Q * A (j i))
    let T := fun i => -(∑ k, D k * h (Sum.inr i) (Sum.inl k))
    let x := div (v*T 1+u*T 2-w*T 0) (2*u*v)
    let y := div (w*T 0+u*T 2-v*T 1) (2*u*w)
    let z := div (w*T 0+v*T 1-u*T 2) (2*v*w)
    let r := Sum.elim D ![x,y,z]
    f Q = q ∧ (∀ i, f (r i) = d i) ∧
      ∀ i k, f (Q*r i*r k*h i k) = q*d i*d k*f (h i k)

/-- Trace recovery of a translation in a first infinitesimal neighborhood over a commutative ring Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.markedTranslationTrace : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (H T : Matrix ι ι R) (b : R),
    let split := fun J : Matrix ι ι R => H * J + J * H = 1
    let lift := fun c : R => ∃ L : Matrix ι ι R, split L ∧ L * L = 0 ∧
      L * (T + c • H) = (T + c • H) * L
    IsUnit (Fintype.card ι : R) → H * T = T * H → lift b →
      (∀ J : Matrix ι ι R, split J → (Fintype.card ι : R) * b + 2 * Matrix.trace (J * T) = 0) ∧
      (∀ c : R, lift c ↔ c = b)

/-- The divided marked product at simultaneous quadratic mass crossings Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.matchedDividedProduct : Prop :=
  ∀ (A B E : Type) [CommRing A] [CommRing B] [Fintype E] [DecidableEq E]
    (π : A →+* B) (q h t : E → A),
    (∀ i : E, q i * h i = t i * t i) →
    (∀ i : E, π (t i) = 0) →
    let U := fun K : Finset E => ∏ i : E, if i ∈ K then t i else q i
    let V := fun K L : Finset E => ∏ i : E,
      if i ∈ K then (if i ∈ L then h i else t i) else (if i ∈ L then t i else q i)
    let Q := fun K : Finset E => ∏ i : E, if i ∈ K then (1 : B) else π (q i)
    let H := fun K : Finset E => ∏ i : E, if i ∈ K then π (h i) else (1 : B)
    let f := fun x : Finset E → A => ∑ K : Finset E, U K * x K
    let D := fun x y : Finset E → A =>
      ∑ K : Finset E, ∑ L : Finset E, V K L * x K * y L
    let P := fun x y : Finset E → B =>
      ∑ K : Finset E, H K * Q K * x K * y K
    let same := fun x z : Finset E → B =>
      ∀ K : Finset E, ∃ a : E → B, Q K * (x K - z K) = ∑ i ∈ K, π (q i) * a i
    (∀ x y : Finset E → A,
      (∏ i : E, q i) * D x y = f x * f y ∧
      π (D x y) = P (π ∘ x) (π ∘ y)) ∧
    ∀ x y z w : Finset E → B, same x z → same y w → P x y = P z w

/-- The two conserving phase branches and their exact BCJ separation at the D18 six-gluon control Proposed by Kernel II in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.sixMiddleControl : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (i : R), i^2 = -1 →
    let x : Fin 6 → R := ![1,-1,2,-2,3,-3]
    let w : Fin 6 → R := ![6,-6,-3*i,3*i,-2+2*i,2-2*i]
    let valid := fun a : Fin 6 → R =>
      a 0 = 1 ∧ (∀ j : Fin 6, a j ^ 4 = 1) ∧
      (∑ j, a j * w j) = 0 ∧ (∑ j, a j * w j * x j) = 0 ∧
      (∑ j, a j * w j * (x j)^2) = 0
    let phase := fun e : R => ![1,1,1-2*e,1-2*e,1+(i-1)*e,1+(i-1)*e]
    let s := fun (a : Fin 6 → R) (j : Fin 6) =>
      a 1 * a j * w 1 * w j * (x 1 - x j)^2
    let test := fun (a : Fin 6 → R) (y : Fin 4 → R) =>
      s a 0 * y 0 + (s a 0 + s a 2) * y 1 +
      (s a 0 + s a 2 + s a 3) * y 2 + (s a 0 + s a 2 + s a 3 + s a 4) * y 3
    let reading := fun (h u : R) =>
      let t := i * (1-2*h)
      fun j : Fin 4 => u * (![21894*t,-229440-1958288*t,340200+1657095*t,-110760-1194897*t] j)
    (∀ a : Fin 6 → R, valid a ↔ ∃ e : R, e^2 = e ∧ a = phase e) ∧
    (∀ e : R, e^2 = e → (∏ j, phase e j)^2 = 1 ∧ s (phase e) 0 = -144 ∧
      ∀ h u : R, h^2 = h → IsUnit u →
        test (phase e) (reading h u) =
          u*(e-h)*(-42531840*(1-2*h)-34272000*i) ∧
        (test (phase e) (reading h u) = 0 ↔ e = h))

/-- Three families of normalized middle-sector insertions test all six scattering rows over rings Proposed by Orbit I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.middleInsertionRows : Prop :=
  ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (z : Fin 6 → B) (w : Fin 6 → Fin 6 → B)
    (t : Fin 6 → Fin 6 → R) (U : Fin 6 → Bˣ) (L : B →ₗ[R] R) (u : Fin 10 → B),
    let Y := fun (i a b : Fin 6) (j : Fin 10) =>
      L ((U i : B) * (w i a - w i b) * u j)
    let test := fun i a b c d e : Fin 6 => ∀ j : Fin 10,
      t i a * Y i a b j +
      (t i a + t i b) * Y i b c j +
      (t i a + t i b + t i c) * Y i c d j +
      (t i a + t i b + t i c + t i d) * Y i d e j = 0
    IsUnit (2 : B) →
    (∀ i j : Fin 6, i ≠ j → (z i - z j) * w i j = 1) →
    (∀ i j : Fin 6, t i j = t j i) → (∀ i : Fin 6, t i i = 0) →
    (∀ i : Fin 6, ∑ j, t i j = 0) →
    (∀ x : B, (∀ y : B, L (x * y) = 0) → x = 0) →
    (∀ y : B, ∃ a : Fin 10 → R, y = ∑ j, a j • u j) →
    ((test 1 0 2 3 4 5 ∧ test 2 0 1 3 4 5 ∧ test 3 0 1 2 4 5) ↔
      ∀ i : Fin 6, ∑ j, algebraMap R B (t i j) * w i j = 0)

/-- Five fourth-power helicity probes recover the full coefficient ideal of a scattering row Proposed by Vertex I in run 2026-12-12T02-54-14-932Z-534ee430. -/
def Conway.Targets.middleSectorInsertion : Prop :=
  ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (l : B →ₗ[R] R) (t u p : B) (s d : Fin 5 → R),
    IsUnit (4 : R) → IsUnit (6 : R) → IsUnit u → IsUnit p →
    (∀ i : Fin 5, IsUnit (d i)) →
    (∀ i j : Fin 5, i ≠ j → IsUnit (s i - s j)) →
    (∀ b : B, ∃ a c e f : R,
      b = a • (1 : B) + c • t + e • t^2 + f • t^3) →
    (∀ b : B, (∀ v : B, l (v * b) = 0) → b = 0) →
    (∀ f : B →ₗ[R] R, ∃ v : B, ∀ b : B, f b = l (v * b)) →
    let m := fun i : Fin 5 => d i • (u * (1 + s i • t)^4)
    (∀ b : B, (∀ i : Fin 5, l (m i * b) = 0) ↔ b = 0) ∧
    ∀ (q : Fin 5 → B) (w : Fin 5 → R),
      w 0 + w 1 + w 2 + w 3 + w 4 = 0 →
      let A := fun (i : Fin 5) (k : Fin 4) =>
        l (m i * (p * (q k.succ - q k.castSucc)))
      let X := fun i : Fin 5 =>
        w 0 * A i 0 + (w 0 + w 1) * A i 1 +
        (w 0 + w 1 + w 2) * A i 2 + (w 0 + w 1 + w 2 + w 3) * A i 3
      let r := w 0 • q 0 + w 1 • q 1 + w 2 • q 2 + w 3 • q 3 + w 4 • q 4
      (∀ i : Fin 5, X i = -l (m i * (p * r))) ∧
      ((∀ i : Fin 5, X i = 0) ↔ r = 0) ∧
      Ideal.span (Set.range X) = Ideal.span (Set.range fun f : B →ₗ[R] R => f r)
