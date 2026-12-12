import Mathlib

/-!
# Pairwise transition data need not satisfy the cocycle law

A finite counterexample illustrating one of the independent global
admissibility requirements in Proposition 12.2 of
"Omnidirectional Complementary Relational Dynamics".

Every ordered pair of three indices is assigned a permutation.
Diagonal values are identities and off-diagonal values are the same
non-identity transposition. The resulting pairwise data nevertheless
fail the triple-composition law.
-/

namespace CRPCRD.Omnidirectional

/-- Pairwise permutation-valued data on three indices, with identity
diagonal and a fixed transposition on every off-diagonal pair. -/
def pairwiseAvailableBadTransition :
    Fin 3 → Fin 3 → Equiv.Perm (Fin 3) :=
  fun i j => if i = j then 1 else Equiv.swap 0 1

/-- The assigned pairwise transitions do not obey the cocycle
composition law on the triple (0,1,2). -/
theorem pairwiseAvailableBadTransition_not_cocycle :
    ¬ (∀ i j k : Fin 3,
      pairwiseAvailableBadTransition i j *
        pairwiseAvailableBadTransition j k =
          pairwiseAvailableBadTransition i k) := by
  intro h
  have h012 := h (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
  have hcancel :
      Equiv.swap (0 : Fin 3) (1 : Fin 3) *
          Equiv.swap (0 : Fin 3) (1 : Fin 3) =
        Equiv.swap (0 : Fin 3) (1 : Fin 3) * 1 := by
    simpa [pairwiseAvailableBadTransition] using h012
  have hEq : Equiv.swap (0 : Fin 3) (1 : Fin 3) = 1 :=
    mul_left_cancel hcancel
  exact (by decide :
    Equiv.swap (0 : Fin 3) (1 : Fin 3) ≠ 1) hEq

/-- Every diagonal transition is the group identity. -/
theorem pairwiseAvailableBadTransition_diagonal (i : Fin 3) :
    pairwiseAvailableBadTransition i i = 1 := by
  simp [pairwiseAvailableBadTransition]

/-- The pairwise transition data are symmetric under reversal
of the ordered pair, despite failing the triple cocycle law. -/
theorem pairwiseAvailableBadTransition_symmetric
    (i j : Fin 3) :
    pairwiseAvailableBadTransition j i =
      pairwiseAvailableBadTransition i j := by
  by_cases h : i = j
  · subst j
    simp [pairwiseAvailableBadTransition]
  · have h' : j ≠ i := Ne.symm h
    simp [pairwiseAvailableBadTransition, h, h']

/-- Every off-diagonal transition is non-identity. -/
theorem pairwiseAvailableBadTransition_off_diagonal
    (i j : Fin 3) (hij : i ≠ j) :
    pairwiseAvailableBadTransition i j ≠ 1 := by
  simpa [pairwiseAvailableBadTransition, hij] using
    (by decide :
      Equiv.swap (0 : Fin 3) (1 : Fin 3) ≠ 1)

end CRPCRD.Omnidirectional
