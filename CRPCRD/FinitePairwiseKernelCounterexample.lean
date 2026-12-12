import Mathlib
import CRPCRD.FiniteComplexPositiveKernel

/-!
# Pairwise availability does not imply kernel positivity

A concrete two-point counterexample for Proposition 12.2 of
"Omnidirectional Complementary Relational Dynamics".

The kernel is defined for every ordered pair and is Hermitian, with
strictly positive diagonal entries. Nevertheless, its sesquilinear
quadratic form is negative on (1,-1), so it is not a positive kernel.
This isolates positivity as a genuine global admissibility condition;
mere pairwise availability and Hermiticity do not supply it.
-/

namespace CRPCRD.Omnidirectional

/-- A fully defined two-point Hermitian kernel with unit diagonal
and off-diagonal entries equal to two. -/
def pairwiseAvailableBadKernel : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = j then 1 else 2

/-- A coefficient vector witnessing failure of positivity. -/
def pairwiseAvailableBadCoefficients : Fin 2 → ℂ :=
  fun i => if i = 0 then 1 else -1

/-- The counterexample is Hermitian. -/
theorem pairwiseAvailableBadKernel_hermitian (i j : Fin 2) :
    pairwiseAvailableBadKernel j i =
      Complex.conj (pairwiseAvailableBadKernel i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairwiseAvailableBadKernel]

/-- Every diagonal entry is exactly one, hence positive. -/
theorem pairwiseAvailableBadKernel_diagonal (i : Fin 2) :
    pairwiseAvailableBadKernel i i = 1 := by
  simp [pairwiseAvailableBadKernel]

/-- Every matrix entry is strictly positive as a real number.
Thus entrywise positivity, even together with Hermiticity and a
positive diagonal, is still weaker than positive semidefiniteness. -/
theorem pairwiseAvailableBadKernel_entries_positive
    (i j : Fin 2) :
    0 < (pairwiseAvailableBadKernel i j).re := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairwiseAvailableBadKernel]

/-- The Hermitian quadratic form takes the negative value -2 on
the coefficient vector (1,-1). -/
theorem pairwiseAvailableBadKernel_quadratic_negative :
    finiteComplexKernelQuadratic
      pairwiseAvailableBadKernel
      pairwiseAvailableBadCoefficients = -2 := by
  norm_num [finiteComplexKernelQuadratic,
    pairwiseAvailableBadKernel, pairwiseAvailableBadCoefficients]

/-- Pairwise definition, Hermiticity, and positive diagonal entries
do not imply positive semidefiniteness. -/
theorem pairwiseAvailableBadKernel_not_positive :
    ¬ (∀ c : Fin 2 → ℂ,
      0 ≤ (finiteComplexKernelQuadratic
        pairwiseAvailableBadKernel c).re ∧
      (finiteComplexKernelQuadratic
        pairwiseAvailableBadKernel c).im = 0) := by
  intro h
  have hnonneg :=
    (h pairwiseAvailableBadCoefficients).1
  rw [pairwiseAvailableBadKernel_quadratic_negative] at hnonneg
  norm_num at hnonneg

end CRPCRD.Omnidirectional
