import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 500000
open scoped BigOperators
namespace LemmaObjective

def Clause01 : Prop :=
(∀ (R : ℕ)
      (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
        (Fin (R + 1) × ℕ × ℕ × ℕ))))
      (input output : List Bool) (steps : ℕ),
    Conway.Shared.convexBitRuns R program input output steps → output.length ≤ input.length + steps)

def Clause02 : Prop :=
(∀ (K H : ℕ) (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
    header.length ≤ K → integers.length ≤ K → rationals.length ≤ K →
    (∀ n : ℕ, n ∈ header → n ≤ 2 ^ H) →
    (∀ n : ℤ, n ∈ integers → n.natAbs ≤ 2 ^ H) →
    (∀ r : ℚ, r ∈ rationals → r.num.natAbs ≤ 2 ^ H ∧ r.den ≤ 2 ^ H) →
    (Conway.Shared.convexBinaryCodec header integers rationals).length ≤
      (3 * K + 3) * (4 * H + 10))

def Clause03 : Prop :=
(∀ (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
    rationals.length ≤ (Conway.Shared.convexBinaryCodec header integers rationals).length)

def Clause04 : Prop :=
(∀ (header : List ℕ) (integers : List ℤ) (rationals : List ℚ),
    let L : ℕ := (Conway.Shared.convexBinaryCodec header integers rationals).length
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ 2 ^ L ∧
      ∀ r : ℚ, r ∈ rationals → ∃ a : ℤ,
        a.natAbs ≤ 2 ^ (2 * L) ∧ r = (a : ℚ) / (Q : ℚ))

def Clause05 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (L rho : ℝ),
    0 < N → 0 < rho →
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rho ⊆
      convexHull ℝ (Set.range h) →
    (∀ i : Fin N, L ≤ ell i) →
    ∀ z : EuclideanSpace ℝ (Fin d),
      L + rho * ‖z‖ ≤ Real.log (Finset.sum Finset.univ
        (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z))))

def Clause06 : Prop :=
(∀ (N d : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (M : ℝ),
    0 < N → 0 ≤ M →
    (∀ i : Fin N, ‖h i‖ ≤ M) →
    ∀ z z' : EuclideanSpace ℝ (Fin d),
      abs (Real.log (Finset.sum Finset.univ
        (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z))) -
        Real.log (Finset.sum Finset.univ
        (fun i : Fin N => Real.exp (ell i + inner ℝ (h i) z')))) ≤
      M * ‖z - z'‖)

def Clause07 : Prop :=
(∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
      (M R Fzero U : ℝ),
    0 ≤ M → 1 ≤ R → F 0 ≤ Fzero → Fzero + 2 ≤ U →
    (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
    ∀ (z : EuclideanSpace ℝ (Fin q)) (t : ℝ),
      ‖z‖ ≤ 1 / (2 * (M + 1)) →
      abs (t - (U - 1)) ≤ 1 / (2 * (M + 1)) →
      (∀ i : Fin q, abs (z i) ≤ 2 * R) ∧ F z ≤ t ∧ t ≤ U)

def Clause08 : Prop :=
(∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
      (M R Fzero : ℝ),
    0 ≤ M → 0 ≤ R → F 0 ≤ Fzero →
    (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
    ∀ z : EuclideanSpace ℝ (Fin q),
      (∀ i : Fin q, abs (z i) ≤ 2 * R) →
      F z ≤ Fzero + 2 * (q : ℝ) * M * R)

def Clause09 : Prop :=
(∀ (q : ℕ) (x y center g approximate : EuclideanSpace ℝ (Fin q))
      (Fx Fy t ty eta R : ℝ),
    0 < eta → 0 < R →
    ‖x - center‖ ≤ R → ‖y - center‖ ≤ R →
    ‖approximate - g‖ ≤ eta / (16 * R) →
    t + 3 * eta / 16 ≤ Fx →
    Fx + inner ℝ g (y - x) ≤ Fy → Fy ≤ ty →
    inner ℝ approximate (y - x) - (ty - t) ≤ -(eta / 16))

def Clause10 : Prop :=
(∀ (Fx approximate t U eta : ℝ),
    0 ≤ eta → abs (approximate - Fx) ≤ eta / 16 →
    approximate ≤ t + eta / 4 → t ≤ U → Fx ≤ U →
    ∃ t' : ℝ, t ≤ t' ∧ t' ≤ t + 5 * eta / 16 ∧ Fx ≤ t' ∧ t' ≤ U)

def Clause11 : Prop :=
(∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
      (M gamma delta fstar t tE : ℝ)
      (z zE zround : EuclideanSpace ℝ (Fin q)),
    0 ≤ M → 0 < gamma → 0 ≤ delta →
    delta ≤ gamma / (16 * ((q : ℝ) + 1) * (M + 1)) →
    (∀ x y, abs (F x - F y) ≤ M * ‖x - y‖) →
    F zE ≤ tE → ‖z - zE‖ ≤ delta → abs (t - tE) ≤ delta →
    t ≤ fstar + delta →
    ‖zround - z‖ ≤ gamma / (16 * (M + 1)) →
    F zround ≤ fstar + gamma)

def Clause12 : Prop :=
(∀ (q : ℕ) (F : EuclideanSpace ℝ (Fin q) → ℝ)
      (L Fzero rho epsilon : ℝ) (z : EuclideanSpace ℝ (Fin q)),
    0 < rho → 0 ≤ epsilon → F 0 ≤ Fzero →
    (∀ y : EuclideanSpace ℝ (Fin q), L + rho * ‖y‖ ≤ F y) →
    F z ≤ F 0 + epsilon →
    ‖z‖ ≤ (Fzero - L + epsilon) / rho)

def Clause13 : Prop :=
(∀ (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
      (ell : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) (A L : ℝ),
    0 ≤ A → 0 ≤ L →
    (∀ i : Fin N, ‖v i‖ ≤ A) →
    (∀ i : Fin N, abs (ell i) ≤ L) →
    ∀ i j : Fin N,
      (ell i + inner ℝ (v i) x) - (ell j + inner ℝ (v j) x) ≤
        2 * L + 2 * A * ‖x‖)

lemma realInnerBound {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    abs (inner ℝ x y) ≤ ‖x‖ * ‖y‖ := by
  simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) x y)

lemma coordinateBound (q : ℕ) (z : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    abs (z i) ≤ ‖z‖ := by
  have hs : (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (z i), norm_nonneg z, sq_abs (z i)]

lemma dimensionNormBound (q : ℕ) (z : EuclideanSpace ℝ (Fin q))
    (R : ℝ) (hR : 0 ≤ R) (hz : ∀ i : Fin q, abs (z i) ≤ R) :
    ‖z‖ ≤ (q : ℝ) * R := by
  have hs : ‖z‖ ^ 2 ≤ (q : ℝ) * R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin q, R ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).2 (hz i)
      _ = _ := by simp
  by_cases hq : q = 0
  · simp only [hq, Nat.cast_zero, zero_mul] at hs ⊢
    nlinarith [norm_nonneg z]
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
    have hp : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) * R ^ 2 := by positivity
    apply (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (Nat.cast_nonneg q) hR)).mp
    nlinarith

lemma epigraphInnerNeighborhood : Clause07 := by
  intro q F M R Fzero U hM hR hF0 hU hLip z t hz ht
  let radius : ℝ := 1 / (2 * (M + 1))
  have hden : 0 < 2 * (M + 1) := by positivity
  have hr : radius ≤ 1 / 2 := by
    dsimp [radius]
    apply (div_le_iff₀ hden).2
    linarith
  have heq : M * radius + radius = 1 / 2 := by dsimp [radius]; field_simp <;> ring
  have hf : F z ≤ Fzero + M * radius := by
    have h := (abs_le.mp (hLip z 0)).2
    simp only [sub_zero] at h
    nlinarith
  have htlo := (abs_le.mp ht).1
  have hthi := (abs_le.mp ht).2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hzi := coordinateBound q z i
    change ‖z‖ ≤ radius at hz
    linarith
  · change -radius ≤ t - (U - 1) at htlo
    linarith
  · change t - (U - 1) ≤ radius at hthi
    linarith

lemma epigraphBoxUpper : Clause08 := by
  intro q F M R Fzero hM hR hF0 hLip z hz
  have hn := dimensionNormBound q z (2 * R) (by positivity) hz
  have hf := (abs_le.mp (hLip z 0)).2
  simp only [sub_zero] at hf
  nlinarith

lemma supportingCutMargin : Clause09 := by
  intro q x y center g approximate Fx Fy t ty eta R heta hR hx hy hg hFx hconv hFy
  have hcx : ‖center - x‖ ≤ R := by simpa only [norm_sub_rev] using hx
  have hd : ‖y - x‖ ≤ 2 * R := by
    have hh := dist_triangle y center x
    simp only [dist_eq_norm] at hh
    linarith
  have hi : inner ℝ (approximate - g) (y - x) ≤
      ‖approximate - g‖ * ‖y - x‖ :=
    (le_abs_self _).trans (realInnerBound (approximate - g) (y - x))
  have hp : ‖approximate - g‖ * ‖y - x‖ ≤ eta / 8 := by
    calc
      _ ≤ (eta / (16 * R)) * (2 * R) :=
        mul_le_mul hg hd (norm_nonneg _) (by positivity)
      _ = _ := by field_simp <;> ring
  rw [inner_sub_left] at hi
  linarith

lemma verticalAcceptance : Clause10 := by
  intro Fx approximate t U eta heta herr haccept htU hFxU
  refine ⟨max t Fx, le_max_left _ _, ?_, le_max_right _ _, max_le htU hFxU⟩
  apply max_le
  · linarith
  · linarith [(abs_le.mp herr).1]

lemma weakOutputRounding : Clause11 := by
  intro q F M gamma delta fstar t tE z zE zround hM hgamma hdelta hbudget
    hLip hFE hz ht hopt hround
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hbig : 16 * ((q : ℝ) + 1) * (M + 1) * delta ≤ gamma :=
    by simpa only [mul_comm] using
      (le_div_iff₀ (by positivity : 0 < 16 * ((q : ℝ) + 1) * (M + 1))).mp hbudget
  have hsmall : 16 * (M + 1) * delta ≤ gamma := by
    nlinarith [mul_nonneg hq (mul_nonneg (by positivity : 0 ≤ M + 1) hdelta)]
  have hradius : 16 * (M + 1) * ‖zround - z‖ ≤ gamma :=
    by simpa only [mul_comm] using
      (le_div_iff₀ (by positivity : 0 < 16 * (M + 1))).mp hround
  have hzF := (abs_le.mp (hLip z zE)).2
  have hrF := (abs_le.mp (hLip zround z)).2
  have ht' := (abs_le.mp ht).1
  have hmnorm : M * ‖z - zE‖ ≤ M * delta := mul_le_mul_of_nonneg_left hz hM
  nlinarith [norm_nonneg (zround - z)]

lemma objectiveGapRadius : Clause12 := by
  intro q F L Fzero rho epsilon z hrho hepsilon hF0 hcoercive hz
  apply (le_div_iff₀ hrho).2
  linarith [hcoercive z]

lemma logCoefficientSpread : Clause13 := by
  intro N d v ell x A L hA hL hv hell i j
  have hi : abs (inner ℝ (v i) x) ≤ A * ‖x‖ := by
    calc
      _ ≤ ‖v i‖ * ‖x‖ := realInnerBound (v i) x
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)
  have hj : abs (inner ℝ (v j) x) ≤ A * ‖x‖ := by
    calc
      _ ≤ ‖v j‖ * ‖x‖ := realInnerBound (v j) x
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)
  linarith [(abs_le.mp hi).2, (abs_le.mp hj).1,
    (abs_le.mp (hell i)).2, (abs_le.mp (hell j)).1]

#print axioms epigraphInnerNeighborhood
#print axioms epigraphBoxUpper
#print axioms supportingCutMargin
#print axioms verticalAcceptance
#print axioms weakOutputRounding
#print axioms objectiveGapRadius
#print axioms logCoefficientSpread

lemma expMassPositive {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    0 < ∑ i : Fin N, Real.exp (f i) := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos (f i)) Finset.univ_nonempty

lemma scoreBelowLogMass {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    f i ≤ Real.log (∑ j : Fin N, Real.exp (f j)) := by
  have hm : Real.exp (f i) ≤ ∑ j : Fin N, Real.exp (f j) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos (f j)).le) (Finset.mem_univ i)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (f i)) hm

lemma logMassShiftUpper {N : ℕ} (hN : 0 < N) (f g : Fin N → ℝ) (K : ℝ)
    (h : ∀ i : Fin N, f i ≤ g i + K) :
    Real.log (∑ i : Fin N, Real.exp (f i)) ≤
      Real.log (∑ i : Fin N, Real.exp (g i)) + K := by
  have hm : (∑ i : Fin N, Real.exp (f i)) ≤
      (∑ i : Fin N, Real.exp (g i)) * Real.exp K := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Real.exp_le_exp.mpr (h i))
    simpa only [Real.exp_add, Finset.sum_mul] using hh
  have hl := Real.log_le_log (expMassPositive hN f) hm
  rw [Real.log_mul (ne_of_gt (expMassPositive hN g)) (Real.exp_ne_zero K), Real.log_exp] at hl
  exact hl

lemma logSumExpLipschitz : Clause06 := by
  intro N d h ell M hN hM hh z z'
  have upper (z z' : EuclideanSpace ℝ (Fin d)) :
      Real.log (∑ i : Fin N, Real.exp (ell i + inner ℝ (h i) z)) ≤
        Real.log (∑ i : Fin N, Real.exp (ell i + inner ℝ (h i) z')) + M * ‖z - z'‖ := by
    apply logMassShiftUpper hN
    intro i
    have hi : inner ℝ (h i) (z - z') ≤ M * ‖z - z'‖ := by
      calc
        _ ≤ abs (inner ℝ (h i) (z - z')) := le_abs_self _
        _ ≤ ‖h i‖ * ‖z - z'‖ := realInnerBound (h i) (z - z')
        _ ≤ _ := mul_le_mul_of_nonneg_right (hh i) (norm_nonneg _)
    rw [inner_sub_right] at hi
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hu := upper z' z
    rw [norm_sub_rev z' z] at hu
    linarith
  · have hu := upper z z'
    linarith

lemma logSumExpCoercivity : Clause05 := by
  intro N d h ell L rho hN hrho hball hell z
  let K : ℝ := Real.log (∑ i : Fin N, Real.exp (ell i + inner ℝ (h i) z)) - L
  have hvertices (i : Fin N) : inner ℝ (h i) z ≤ K := by
    have ht := scoreBelowLogMass (fun i => ell i + inner ℝ (h i) z) i
    dsimp [K]
    linarith [hell i]
  have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin d) | inner ℝ w z ≤ K} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ (a • x + b • y) z ≤ K
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    have hh := add_le_add hax hby
    have heq : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
    rw [heq] at hh
    exact hh
  have hcontain : convexHull ℝ (Set.range h) ⊆
      {w : EuclideanSpace ℝ (Fin d) | inner ℝ w z ≤ K} :=
    convexHull_min (by rintro w ⟨i, rfl⟩; exact hvertices i) hconv
  let y : EuclideanSpace ℝ (Fin d) := (rho / ‖z‖) • z
  have hynorm : ‖y‖ ≤ rho := by
    by_cases hz : z = 0
    · simp [y, hz, hrho.le]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrho hn), div_mul_cancel₀ _ hn.ne']
  have hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rho := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hynorm
  have hi : inner ℝ y z = rho * ‖z‖ := by
    dsimp [y]
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    by_cases hn : ‖z‖ = 0
    · simp [hn]
    · field_simp <;> ring
  have hbound := hcontain (hball hy)
  change inner ℝ y z ≤ K at hbound
  rw [hi] at hbound
  dsimp [K] at hbound
  linarith

#print axioms logSumExpLipschitz
#print axioms logSumExpCoercivity


def encNat (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length true ++ false :: Nat.bits n
def encInt (n : ℤ) : List Bool := decide (n < 0) :: encNat n.natAbs
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

lemma encNat_length (n : ℕ) : (encNat n).length = 2 * n.bits.length + 1 := by
  simp [encNat]; omega

lemma bits_bound (n H : ℕ) (hn : n ≤ 2 ^ H) : n.bits.length ≤ H + 1 := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size hn).trans (by rw [Nat.size_pow])

lemma encNat_count (n : ℕ) : (encNat n).length ≤ 2 * n + 1 := by
  rw [encNat_length, Nat.size_eq_bits_len]
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

lemma flatMap_length_bound {α : Type} (xs : List α) (f : α → List Bool) (B : ℕ)
    (hb : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hb x (by simp)
    have h2 := ih (by intro y hy; exact hb y (by simp [hy]))
    nlinarith

lemma codecPayloadCount : Clause03 := by
  intro header integers rationals
  have hlow : rationals.length ≤ (rationals.flatMap encRat).length := by
    induction rationals with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hp : 1 ≤ (encRat r).length := by simp [encRat, encInt]
      omega
  change rationals.length ≤
    (encNat header.length ++ header.flatMap encNat ++ encNat integers.length ++
      integers.flatMap encInt ++ encNat rationals.length ++ rationals.flatMap encRat).length
  simp only [List.length_append]
  omega

lemma codecLengthBound : Clause02 := by
  intro K H header integers rationals hh hi hr hn hz hq
  have hnat : ∀ n ∈ header, (encNat n).length ≤ 4 * H + 8 := by
    intro n hmem
    rw [encNat_length]
    have hb := bits_bound n H (hn n hmem)
    omega
  have hint : ∀ n ∈ integers, (encInt n).length ≤ 4 * H + 8 := by
    intro n hmem
    simp only [encInt, List.length_cons, encNat_length]
    have hb := bits_bound n.natAbs H (hz n hmem)
    omega
  have hrat : ∀ r ∈ rationals, (encRat r).length ≤ 4 * H + 8 := by
    intro r hmem
    simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length]
    have hb := bits_bound r.num.natAbs H (hq r hmem).1
    have hd := bits_bound r.den H (hq r hmem).2
    omega
  have h1 := flatMap_length_bound header encNat (4 * H + 8) hnat
  have h2 := flatMap_length_bound integers encInt (4 * H + 8) hint
  have h3 := flatMap_length_bound rationals encRat (4 * H + 8) hrat
  have hp1 := encNat_count header.length
  have hp2 := encNat_count integers.length
  have hp3 := encNat_count rationals.length
  have hmul1 := Nat.mul_le_mul_right (4 * H + 8) hh
  have hmul2 := Nat.mul_le_mul_right (4 * H + 8) hi
  have hmul3 := Nat.mul_le_mul_right (4 * H + 8) hr
  change (encNat header.length ++ header.flatMap encNat ++ encNat integers.length ++
      integers.flatMap encInt ++ encNat rationals.length ++ rationals.flatMap encRat).length ≤ _
  simp only [List.length_append]
  nlinarith

#print axioms codecPayloadCount
#print axioms codecLengthBound


abbrev MachineConfig (R : ℕ) := ((ℕ × (Fin (R + 1) → List Bool)) ⊕ List Bool)
def machineStep (R : ℕ)
    (program : List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
      (Fin (R + 1) × ℕ × ℕ × ℕ)))) : MachineConfig R → MachineConfig R :=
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

def machineSized {R : ℕ} (B : ℕ) : MachineConfig R → Prop
  | Sum.inr bits => bits.length ≤ B
  | Sum.inl (_, bank) => ∀ i, (bank i).length ≤ B

lemma machineStepSize (R : ℕ) (program) (B : ℕ) (c : MachineConfig R)
    (hc : machineSized B c) : machineSized (B + 1) (machineStep R program c) := by
  classical
  cases c with
  | inr bits => exact hc.trans (by omega)
  | inl pair =>
    rcases pair with ⟨pc, bank⟩
    change ∀ i, (bank i).length ≤ B at hc
    cases hp : (program[pc]?).join with
    | none => simpa [machineStep, hp, machineSized] using (hc 0).trans (by omega)
    | some inst =>
      cases inst with
      | inl data =>
        rcases data with ⟨i, bit, next⟩
        simp only [machineStep, hp, machineSized]
        intro j
        by_cases hj : j = i
        · subst j; simpa using Nat.add_le_add_right (hc i) 1
        · simpa [Function.update_of_ne hj] using (hc j).trans (by omega)
      | inr data =>
        rcases data with ⟨i, emptyTarget, zeroTarget, oneTarget⟩
        cases hb : bank i with
        | nil =>
          simp only [machineStep, hp, hb, machineSized]
          intro j; exact (hc j).trans (by omega)
        | cons bit rest =>
          have hr : rest.length ≤ B + 1 := by have := hc i; simp [hb] at this; omega
          cases bit <;> simp only [machineStep, hp, hb, machineSized] <;>
            intro j <;> by_cases hj : j = i
          · subst j; simpa using hr
          · simpa [Function.update_of_ne hj] using (hc j).trans (by omega)
          · subst j; simpa using hr
          · simpa [Function.update_of_ne hj] using (hc j).trans (by omega)

lemma machineOutputLength : Clause01 := by
  intro R program input output steps hrun
  let init : MachineConfig R := Sum.inl (0, fun i => if i = 0 then input else [])
  have hs : ∀ n : ℕ, machineSized (input.length + n) ((machineStep R program)^[n] init) := by
    intro n
    induction n with
    | zero =>
      change ∀ i : Fin (R + 1), (if i = 0 then input else []).length ≤ input.length + 0
      intro i; split <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact machineStepSize R program (input.length + n) _ ih
  change (machineStep R program)^[steps] init = Sum.inr output at hrun
  have hf := hs steps
  rw [hrun] at hf
  exact hf

#print axioms machineOutputLength


def commonDen : List ℚ → ℕ
  | [] => 1
  | r :: rs => r.den * commonDen rs

lemma commonDenPositive (rs : List ℚ) : 0 < commonDen rs := by
  induction rs with
  | nil => simp [commonDen]
  | cons r rs ih => exact Nat.mul_pos r.den_pos ih

lemma commonDenDivides (rs : List ℚ) (r : ℚ) (hr : r ∈ rs) : r.den ∣ commonDen rs := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with h | h
    · subst r; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

lemma ratEncodingHeight (r : ℚ) :
    r.num.natAbs ≤ 2 ^ (encRat r).length ∧ r.den ≤ 2 ^ (encRat r).length := by
  have hn : r.num.natAbs.size ≤ (encRat r).length := by
    simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length,
      Nat.size_eq_bits_len]
    omega
  have hd : r.den.size ≤ (encRat r).length := by
    simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length,
      Nat.size_eq_bits_len]
    omega
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hn),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hd)⟩

lemma commonDenBound (rs : List ℚ) : commonDen rs ≤ 2 ^ (rs.flatMap encRat).length := by
  induction rs with
  | nil => simp [commonDen]
  | cons r rs ih =>
    simp only [commonDen, List.flatMap_cons, List.length_append, pow_add]
    exact Nat.mul_le_mul (ratEncodingHeight r).2 ih

lemma memberEncodingBound (r : ℚ) (rs : List ℚ) (hr : r ∈ rs) :
    (encRat r).length ≤ (rs.flatMap encRat).length := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hr with h | h
    · subst r; omega
    · exact (ih h).trans (Nat.le_add_left _ _)

lemma codecSourceHeight : Clause04 := by
  intro header integers rationals
  let L := (Conway.Shared.convexBinaryCodec header integers rationals).length
  have hpayload : (rationals.flatMap encRat).length ≤ L := by
    change (rationals.flatMap encRat).length ≤
      (encNat header.length ++ header.flatMap encNat ++ encNat integers.length ++
        integers.flatMap encInt ++ encNat rationals.length ++ rationals.flatMap encRat).length
    simp only [List.length_append]
    omega
  let Q := commonDen rationals
  have hQpos : 0 < Q := commonDenPositive rationals
  have hQ : Q ≤ 2 ^ L := (commonDenBound rationals).trans
    (Nat.pow_le_pow_right (by decide) hpayload)
  refine ⟨Q, hQpos, hQ, ?_⟩
  intro r hr
  let k : ℕ := Q / r.den
  have hmul : r.den * k = Q := Nat.mul_div_cancel' (commonDenDivides rationals r hr)
  have hnum : r.num.natAbs ≤ 2 ^ L := (ratEncodingHeight r).1.trans
    (Nat.pow_le_pow_right (by decide) ((memberEncodingBound r rationals hr).trans hpayload))
  have hk : k ≤ 2 ^ L := (Nat.div_le_self Q r.den).trans hQ
  refine ⟨r.num * (k : ℤ), ?_, ?_⟩
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hnum hk
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
  · have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.den_pos)
    have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hQpos)
    have hm : (r.den : ℚ) * (k : ℚ) = (Q : ℚ) := by exact_mod_cast hmul
    calc
      r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      _ = ((r.num * (k : ℤ) : ℤ) : ℚ) / (Q : ℚ) := by
        push_cast
        apply (div_eq_div_iff hd hq).mpr
        rw [← hm]
        ring

#print axioms codecSourceHeight

end LemmaObjective

theorem Conway.Proofs.convexObjectiveAnalyticEncoding :
    Conway.Targets.convexObjectiveAnalyticEncoding := by
  exact ⟨LemmaObjective.machineOutputLength,
    LemmaObjective.codecLengthBound,
    LemmaObjective.codecPayloadCount,
    LemmaObjective.codecSourceHeight,
    LemmaObjective.logSumExpCoercivity,
    LemmaObjective.logSumExpLipschitz,
    LemmaObjective.epigraphInnerNeighborhood,
    LemmaObjective.epigraphBoxUpper,
    LemmaObjective.supportingCutMargin,
    LemmaObjective.verticalAcceptance,
    LemmaObjective.weakOutputRounding,
    LemmaObjective.objectiveGapRadius,
    LemmaObjective.logCoefficientSpread⟩

#print axioms Conway.Proofs.convexObjectiveAnalyticEncoding
