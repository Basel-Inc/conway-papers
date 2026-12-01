import ConwayLane.Nla.Defs

/-!
# Proof-lane targets: nonlinear algebra, round 1

Each target is a `Prop`. A submission proves
`theorem Conway.Proofs.<id> : Conway.Targets.<id>` using no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. `tasks/nonlinear/targets.json`
describes each target and its tier.

The fixed targets are the regression checks of the semantic contract (P00).
The round's theorems are not fixed here: they are proposed as lemma targets
once they have passed novelty review (`ConwayLane.Nla.Lemmas`).
-/

namespace Conway.Targets

open Conway.Nla

/-! ## Regression checks of the semantic contract -/

/-- Exact positive projection keeps inequalities: eliminating `y` from
`(x - 1) y = 1` with `x, y > 0` gives `x > 1`, not the algebraic closure.
Labels: `x = u 0`, `y = u 1`; `x` is exposed. -/
def positiveProjection : Prop :=
  project (fun _ : Fin 1 => (0 : Fin 2)) {u : Fin 2 → ℝ | (u 0 - 1) * u 1 = 1}
    = {e : Fin 1 → ℝ | 1 < e 0}

/-- The linear case: fusing `y = a x` with `z = c y` and eliminating `y`
gives `z = (c a) x`, the product of the two coefficients. Labels: `x = u 0`,
`y = u 1`, `z = u 2`; `x` and `z` are exposed. -/
def linearFusion : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c →
    fuse (![0, 2] : Fin 2 → Fin 3) {u : Fin 3 → ℝ | u 1 = a * u 0} {u : Fin 3 → ℝ | u 2 = c * u 1}
      = {e : Fin 2 → ℝ | Positive e ∧ e 1 = c * a * e 0}

end Conway.Targets
