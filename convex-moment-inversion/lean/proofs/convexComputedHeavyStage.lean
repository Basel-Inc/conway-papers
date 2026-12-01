import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open scoped BigOperators Topology

namespace Conway.Proofs

private lemma blockPowerTwo (n : ℕ) : (4 : ℝ) ^ n = (2 : ℝ) ^ (n * 2) := by
  calc
    _ = ((2 : ℝ) ^ 2) ^ n := congrArg (fun x : ℝ => x ^ n) (by norm_num)
    _ = (2 : ℝ) ^ (2 * n) := (pow_mul _ _ _).symm
    _ = _ := congrArg (fun m : ℕ => (2 : ℝ) ^ m) (Nat.mul_comm _ _)

private lemma blockPowerEight (n : ℕ) : (256 : ℝ) ^ n = (2 : ℝ) ^ (n * 8) := by
  calc
    _ = ((2 : ℝ) ^ 8) ^ n := congrArg (fun x : ℝ => x ^ n) (by norm_num)
    _ = (2 : ℝ) ^ (8 * n) := (pow_mul _ _ _).symm
    _ = _ := congrArg (fun m : ℕ => (2 : ℝ) ^ m) (Nat.mul_comm _ _)

theorem convexComputedHeavyStage
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding) :
    Conway.Targets.convexComputedHeavyStage := by
  classical
  rcases accuracy with ⟨_, _, pinsker, moment, threshold, conditional, logratio,
    directions, component, _, _, drop, _, _, schedule, _⟩
  rcases bits with ⟨⟨_, _, _, _, _, recovery, gap, _⟩,
    _, _, _, _, grid, precision, _, _, _, _, _⟩
  rcases analytic with ⟨_, _, _, _, _, lipschitz, _, _, _, _, _, _, _⟩
  intro N d S D p a h ell raw rounded zstar approximate hS hNpos hN hdpos hd
    hD hDb ha hcoord hactive
  dsimp only
  intro hroot hraw hround heval
  let B : ℕ := 1000 * (S + 1) ^ 4
  let G : ℝ := (2 : ℝ) ^ B
  let e : ℝ := 1 / (2 : ℝ) ^ p
  let tau : ℝ := 1 / (64 * (N : ℝ) * G ^ 2)
  let nu : ℝ := e * tau / (64 * (d : ℝ) * G ^ 2)
  let gamma : ℝ := nu ^ 2 / 2
  let F : ℕ := 2 * p + 16 * B + 16 * S + 64
  let pOBJ : ℕ := 2 * p + 8 * B + 4 * S + 32
  let pEVAL : ℕ := 2 * B + S + 8
  let zraw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (raw k : ℝ))
  let z0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => (rounded k : ℝ))
  let score : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun z i => ell i + inner ℝ (h i) z
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun z => ∑ i, Real.exp (score z i)
  let prob : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun z i => Real.exp (score z i) / Z z
  let H : Finset (Fin N) := Finset.univ.filter (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (h '' (H : Set (Fin N)))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hPowPos : 0 < (S + 1) ^ 4 := by positivity
  have hS4 : S ≤ (S + 1) ^ 4 :=
    (Nat.le_succ S).trans (Nat.le_self_pow (by decide) (S + 1))
  have hS24 : S ^ 2 ≤ (S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ S) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  have hS34 : S ^ 3 ≤ (S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ S) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have hSB : S ≤ B := by dsimp only [B]; omega
  have hB7 : 7 * S ^ 2 + 1 ≤ B := by dsimp only [B]; omega
  have hB18 : 18 * S ^ 3 ≤ B := by dsimp only [B]; omega
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hGpos : 0 < G := by positivity
  have hepos : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have htpos : 0 < tau := by dsimp [tau]; positivity
  have hnupos : 0 < nu := by dsimp [nu]; positivity
  have hgammapos : 0 < gamma := by dsimp [gamma]; positivity
  have hscheduled := schedule d N G e hdpos hNpos hG hepos.le he1
  change 0 < tau ∧ 2 * (N : ℝ) * tau < 1 ∧ nu ≤ tau / 2 ∧
    G * nu + 2 * (N : ℝ) * tau * G < 1 / G ∧
    (1 + G) * 4 * G * nu / tau ≤ e / (8 * (d : ℝ)) at hscheduled
  have hgamma : gamma = 1 / ((2 : ℝ) ^ (2 * p + 25 + 8 * B) *
      (d : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    have h4 := blockPowerTwo p
    have h256 := blockPowerEight B
    dsimp [gamma, nu, e, tau, G]
    simp only [pow_add, pow_mul]
    norm_num
    field_simp
    ring_nf
    rw [h4, h256]
    ring
  have hprec := precision S p B d N hS hSB hdpos hd hNpos hN
  dsimp only at hprec
  have hpobj : 1 / (2 : ℝ) ^ pOBJ ≤ gamma / 2 := by
    rw [hgamma]
    dsimp only [pOBJ]
    have hh := (Rat.cast_le (K := ℝ)).mpr hprec.1
    push_cast at hh
    exact hh
  have hpeval : 1 / (2 : ℝ) ^ pEVAL ≤ tau / 2 := by
    dsimp only [pEVAL, tau, G]
    have hh := (Rat.cast_le (K := ℝ)).mpr hprec.2
    push_cast at hh
    exact hh
  have hgrid0 := grid S p B d N d hS hSB hdpos hd hNpos hN hdpos le_rfl
  dsimp only at hgrid0
  have hgrid : 1 / (2 : ℝ) ^ F ≤ gamma / (16 * (d : ℝ) * (G + 1)) := by
    rw [hgamma]
    dsimp only [F, G]
    have hh := (Rat.cast_le (K := ℝ)).mpr hgrid0
    push_cast at hh
    exact hh
  have hcoordinate (i : Fin N) (k : Fin d) : abs (h i k) ≤ (2 : ℝ) ^ (6 * S ^ 2) := by
    have hh : (|(a i k)| : ℤ) ≤ (2 ^ (6 * S ^ 2) : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha i k
    have hhR : abs (a i k : ℝ) ≤ (2 : ℝ) ^ (6 * S ^ 2) := by exact_mod_cast hh
    rw [hcoord, abs_div, abs_of_pos hDR]
    exact (div_le_self (abs_nonneg _) hD1).trans hhR
  have hnorm0 (i : Fin N) : ‖h i‖ ≤ (2 : ℝ) ^ (7 * S ^ 2) := by
    have hsquare : ‖h i‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (6 * S ^ 2)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _k : Fin d, ((2 : ℝ) ^ (6 * S ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hcoordinate i k)
        _ = _ := by simp
    have hdS : (d : ℝ) ≤ S := by exact_mod_cast hd
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
    have hnorm : ‖h i‖ ≤ (S : ℝ) * (2 : ℝ) ^ (6 * S ^ 2) := by
      have hp : 0 ≤ (S : ℝ) * ((S : ℝ) - 1) * ((2 : ℝ) ^ (6 * S ^ 2)) ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg S) (by linarith only [hS1])) (sq_nonneg _)
      have hdsquare := mul_le_mul_of_nonneg_right hdS (sq_nonneg ((2 : ℝ) ^ (6 * S ^ 2)))
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith only [hsquare, hp, hdsquare]
    have hSpow : (S : ℝ) ≤ (2 : ℝ) ^ (S ^ 2) := by
      have hnat : S ≤ 2 ^ (S ^ 2) := by
        have hs : S ≤ 2 ^ S := Nat.le_of_lt (Nat.lt_two_pow_self (n := S))
        exact hs.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hS]))
      exact_mod_cast hnat
    calc
      _ ≤ (S : ℝ) * (2 : ℝ) ^ (6 * S ^ 2) := hnorm
      _ ≤ (2 : ℝ) ^ (S ^ 2) * (2 : ℝ) ^ (6 * S ^ 2) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; ring
  have htwonorm : 2 * (2 : ℝ) ^ (7 * S ^ 2) ≤ G := by
    calc
      _ = (2 : ℝ) ^ (7 * S ^ 2 + 1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hB7
  have hnorm (i : Fin N) : ‖h i‖ ≤ G := by linarith [hnorm0 i]
  have hdiam (i j : Fin N) : ‖h i - h j‖ ≤ G :=
    (norm_sub_le _ _).trans (by linarith [hnorm0 i, hnorm0 j])
  have hLip := lipschitz N d h ell G hNpos hGpos.le hnorm
  have hroundScaled : (d : ℝ) / (2 : ℝ) ^ F ≤ gamma / (16 * (G + 1)) := by
    calc
      _ = (d : ℝ) * (1 / (2 : ℝ) ^ F) := by ring
      _ ≤ (d : ℝ) * (gamma / (16 * (d : ℝ) * (G + 1))) :=
        mul_le_mul_of_nonneg_left hgrid hdR.le
      _ = _ := by field_simp <;> ring
  have hroundLoss : G * ‖z0 - zraw‖ ≤ gamma / 16 := by
    have hr : ‖z0 - zraw‖ ≤ gamma / (16 * (G + 1)) := hround.trans hroundScaled
    calc
      _ ≤ G * (gamma / (16 * (G + 1))) := mul_le_mul_of_nonneg_left hr hGpos.le
      _ = (gamma / 16) * (G / (G + 1)) := by field_simp <;> ring
      _ ≤ (gamma / 16) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one (by positivity)).mpr (by linarith)
      _ = _ := mul_one _
  have hgap : Real.log (Z z0) - Real.log (Z zstar) ≤ gamma := by
    have hl := (abs_le.mp (hLip z0 zraw)).2
    have hr : Real.log (Z zraw) - Real.log (Z zstar) ≤ gamma / 2 := hraw.trans hpobj
    change Real.log (Z z0) - Real.log (Z zraw) ≤ G * ‖z0 - zraw‖ at hl
    linarith
  have hZ (z : EuclideanSpace ℝ (Fin d)) : 0 < Z z := by
    apply Finset.sum_pos
    · intro i _; exact Real.exp_pos _
    · exact ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  have hp (z : EuclideanSpace ℝ (Fin d)) (i : Fin N) : 0 < prob z i :=
    div_pos (Real.exp_pos _) (hZ z)
  have hsum (z : EuclideanSpace ℝ (Fin d)) : ∑ i, prob z i = 1 := by
    dsimp [prob]
    rw [← Finset.sum_div]
    exact div_self (hZ z).ne'
  have hrootProb : ∑ i, prob zstar i • h i = 0 := by
    have hh := congrArg (fun w : EuclideanSpace ℝ (Fin d) => (Z zstar)⁻¹ • w) hroot
    simpa only [Finset.smul_sum, smul_smul, smul_zero, prob, div_eq_mul_inv, mul_comm] using hh
  have hl1 := pinsker N d h ell z0 zstar nu hNpos hnupos.le hroot hgap
  have habs (i : Fin N) : abs (prob z0 i - prob zstar i) ≤ nu :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (prob z0 j - prob zstar j))
      (Finset.mem_univ i)).trans hl1
  have hev (i : Fin N) : abs ((approximate i : ℝ) - prob z0 i) ≤ tau / 2 :=
    (heval i).trans hpeval
  have hthreshold := threshold N (prob z0) (fun i => (approximate i : ℝ)) tau
    htpos hscheduled.2.1 (fun i => (hp z0 i).le) (hsum z0) hev
  change H.Nonempty ∧ (∀ i, i ∈ H → tau ≤ prob z0 i) ∧
    (∑ i, if i ∈ H then 0 else prob z0 i) ≤ 2 * (N : ℝ) * tau at hthreshold
  rcases hthreshold with ⟨hH, hheavy, htail⟩
  obtain ⟨i0, hi0⟩ := hH
  have hmass : 0 < ∑ i ∈ H, prob z0 i := Finset.sum_pos'
    (fun i _ => (hp z0 i).le) ⟨i0, hi0, hp z0 i0⟩
  have hmoment := moment N d h (prob z0) (prob zstar) G nu
    hGpos.le hnupos.le hnorm hrootProb hl1
  obtain ⟨y, hy, hybound⟩ := conditional N d h (prob z0) H G
    hGpos.le (fun i => (hp z0 i).le) (hsum z0) hmass hdiam
  have hzeroHull : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (h '' (H : Set (Fin N))) := by
    by_contra hn
    have hg := gap N d S D a h H hS hN hd hD hDb ha hcoord hn y hy
    have hsmall : ‖y‖ < 1 / G := by
      have htailG := mul_le_mul_of_nonneg_right htail hGpos.le
      linarith [hscheduled.2.2.2.1]
    have hpow : (2 : ℝ) ^ (18 * S ^ 3) ≤ G := pow_le_pow_right₀ (by norm_num) hB18
    have hh := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (18 * S ^ 3)) hpow
    linarith
  let delta := z0 - zstar
  let c : ℝ := Real.log (Z zstar) - Real.log (Z z0)
  have hlog (i : Fin N) : Real.log (prob z0 i) - Real.log (prob zstar i) =
      c + inner ℝ (h i) delta := by
    dsimp [prob]
    rw [Real.log_div (Real.exp_ne_zero _) (hZ z0).ne',
      Real.log_div (Real.exp_ne_zero _) (hZ zstar).ne', Real.log_exp, Real.log_exp]
    dsimp [score, c, delta]
    rw [inner_sub_right]
    ring
  have hlogCoordinates (i : Fin N) : Real.log (prob z0 i) - Real.log (prob zstar i) =
      c + ∑ k, h i k * delta k := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      star_trivial, mul_comm] using hlog i
  have hmeasure := logratio N d (fun i k => h i k) (prob z0) (prob zstar)
    (fun k => delta k) c tau nu H htpos hnupos.le hscheduled.2.2.1
    (fun i => ⟨hp z0 i, hp zstar i⟩) habs hheavy hlogCoordinates
  have hmeasureE (i j : Fin N) (hi : i ∈ H) (hj : j ∈ H) :
      abs (inner ℝ (h i - h j) delta) ≤ 4 * nu / tau := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      star_trivial, WithLp.ofLp_sub, Pi.sub_apply, mul_comm] using hmeasure i j hi hj
  let M : ℕ := Fintype.card H
  let idx : Fin M → Fin N := fun i => ((Fintype.equivFin H).symm i).val
  let b : Fin M → Fin d → ℤ := fun i k => a (idx i) k - a i0 k
  let w : Fin M → EuclideanSpace ℝ (Fin d) := fun i => h (idx i) - h i0
  have hidx (i : Fin M) : idx i ∈ H := ((Fintype.equivFin H).symm i).property
  have hM : M ≤ S := by
    have hh : H.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ H)
    simpa [M] using hh.trans hN
  have hDb9 : D ≤ 2 ^ (9 * S ^ 2) := hDb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb (i : Fin M) (k : Fin d) : (b i k).natAbs ≤ 2 ^ (11 * S ^ 2) := by
    calc
      _ ≤ (a (idx i) k).natAbs + (a i0 k).natAbs := Int.natAbs_sub_le _ _
      _ ≤ 2 ^ (6 * S ^ 2) + 2 ^ (6 * S ^ 2) := Nat.add_le_add (ha _ _) (ha _ _)
      _ = 2 ^ (6 * S ^ 2 + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hS])
  have hwcoord (i : Fin M) (k : Fin d) : w i k = (b i k : ℝ) / (D : ℝ) := by
    change h (idx i) k - h i0 k = _
    rw [hcoord, hcoord]
    simp only [b, Int.cast_sub]
    exact (sub_div _ _ _).symm
  have hrange : Set.range w = ((fun i => h i - h i0) '' (H : Set (Fin N))) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨idx i, hidx i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(Fintype.equivFin H) ⟨j, hj⟩, ?_⟩
      simp [w, idx]
  have hspan : T = Submodule.span ℝ (Set.range w) := by
    rw [hrange]
    exact directions N d h H i0 hi0 ((convexHull_subset_affineSpan _) hzeroHull)
  have hrecover (y : EuclideanSpace ℝ (Fin d)) (epsilon : ℝ)
      (hy : y ∈ T) (he : 0 ≤ epsilon)
      (hm : ∀ i ∈ H, abs (inner ℝ (h i - h i0) y) ≤ epsilon) :
      ‖y‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon := by
    rw [hspan] at hy
    exact recovery S M d D b w y epsilon hS hM hd hD hDb9 hb hwcoord hy he
      (fun i => hm (idx i) (hidx i))
  have htangent : T.starProjection delta ∈ T := T.starProjection_apply_mem delta
  have hmatch (i : Fin N) (hi : i ∈ H) :
      inner ℝ (h i - h i0) (T.starProjection delta) = inner ℝ (h i - h i0) delta := by
    have hm : h i - h i0 ∈ T := T.sub_mem
      (Submodule.subset_span ⟨i, hi, rfl⟩) (Submodule.subset_span ⟨i0, hi0, rfl⟩)
    have hh := Submodule.inner_right_of_mem_orthogonal hm (T.sub_starProjection_mem_orthogonal delta)
    rw [inner_sub_right] at hh
    linarith
  have hcomponent := component N d h (prob z0) (prob zstar) delta (T.starProjection delta)
    T H i0 c tau nu ((2 : ℝ) ^ (40 * S ^ 3)) hi0 htpos hnupos.le
    hscheduled.2.2.1 (by positivity) (fun i => ⟨hp z0 i, hp zstar i⟩)
    habs hheavy hlog htangent hmatch hrecover
  have hdrop := drop N d ⊤ h H (fun _ _ => Submodule.mem_top)
    ⟨i0, hi0, hactive i0⟩
  have hdrop' : Module.finrank ℝ T.orthogonal < d := by
    change Module.finrank ℝ ↥((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ⊓ T.orthogonal) <
      Module.finrank ℝ ↥(⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) at hdrop
    have hInf : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ⊓ T.orthogonal = T.orthogonal :=
      le_antisymm inf_le_right (le_inf le_top le_rfl)
    rw [hInf] at hdrop
    simpa using hdrop
  exact ⟨hgap, ⟨i0, hi0⟩, hheavy, htail, hzeroHull,
    (fun i hi j hj => hmeasureE i j hi hj), hcomponent, hdrop'⟩

#print axioms convexComputedHeavyStage

end Conway.Proofs
