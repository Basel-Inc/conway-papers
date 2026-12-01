import Mathlib

/-!
# Nonlinear algebra, round 1: the semantic contract (P00)

A module constrains positive real assignments of labelled variables. Two
operations carry the semantics of the round: coupling modules stated over the
same labels (the intersection of their solution sets) and positive projection
onto the exposed labels (elimination of the others). Both are standard and
earn no novelty credit. The research question is how to compute a compact
representative of the result (`tasks/nonlinear/research_task.md`, Section 2).
-/

namespace Conway.Nla

/-- Every coordinate of the assignment is positive. -/
def Positive {ι : Type*} (u : ι → ℝ) : Prop := ∀ i, 0 < u i

/-- Positive projection. `R` is a set of assignments of the labels `ι`, and
`ext` names the exposed labels. The result holds the assignments of the exposed
labels that extend to a positive assignment of every label lying in `R`. This
is the exact projection: inequalities and exclusions that the hidden variables
force on the exposed ones are kept. -/
def project {ι ε : Type*} (ext : ε → ι) (R : Set (ι → ℝ)) : Set (ε → ℝ) :=
  {e | ∃ u : ι → ℝ, Positive u ∧ u ∘ ext = e ∧ u ∈ R}

/-- Fusion of two modules stated over the same labels: couple them, expose
`ext`, and eliminate every other label. -/
def fuse {ι ε : Type*} (ext : ε → ι) (R S : Set (ι → ℝ)) : Set (ε → ℝ) :=
  project ext (R ∩ S)

end Conway.Nla
