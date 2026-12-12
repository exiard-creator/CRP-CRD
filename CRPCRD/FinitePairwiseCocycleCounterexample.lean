import Mathlib

/-!
# Pairwise transition data need not satisfy the cocycle law

A finite counterexample illustrating one of the independent global
admissibility requirements in Proposition 12.2 of
"Omnidirectional Complementary Relational Dynamics".

Every ordered pair of three indices is assigned a group element.
Diagonal values are identities and off-diagonal values are
non-identity elements. The resulting pairwise data nevertheless
fail the triple-composition law.
-/

namespace CRPCRD.Omnidirectional

/-- Pairwise group-valued data on three indices, with identity
diagonal and the same non-identity value on every off-diagonal pair. -/
def pairwiseAvailableBadTransition :
    Fin 3 → Fin 3 → Additive ℤ :=
  fun i j => if i = j then 0 else 1

/-- The assigned pairwise transitions do not obey the cocycle
composition law on the triple (0,1,2). -/
theorem pairwiseAvailableBadTransition_not_cocycle :
    ¬ (∀ i j k : Fin 3,
      pairwiseAvailableBadTransition i j *
        pairwiseAvailableBadTransition j k =
          pairwiseAvailableBadTransition i k) := by
  intro h
  have h012 := h 0 1 2
  norm_num [pairwiseAvailableBadTransition] at h012

/-- Every diagonal transition is the group identity. -/
theorem pairwiseAvailableBadTransition_diagonal (i : Fin 3) :
    pairwiseAvailableBadTransition i i = 1 := by
  simp [pairwiseAvailableBadTransition]

/-- Every off-diagonal transition is non-identity. -/
theorem pairwiseAvailableBadTransition_off_diagonal
    (i j : Fin 3) (hij : i ≠ j) :
    pairwiseAvailableBadTransition i j ≠ 1 := by
  simp [pairwiseAvailableBadTransition, hij]

end CRPCRD.Omnidirectional
