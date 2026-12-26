import Mathlib

/-!
# General finite partial trace over a discarded tensor factor

For arbitrary finite coordinate spaces A and D, this module defines
the partial trace over D for an arbitrary matrix on A × D. It proves
linearity in the input matrix and preservation of the total matrix
trace. Unlike the specialized branching modules, no pure-state,
branch-orthogonality, or common-retained-record hypothesis is used.

Positive-semidefinite preservation is deliberately not claimed in
this unit; it remains the next positivity lemma needed to package the
output as a finite density state. This is a finite matrix result only.
-/

namespace CRPCRD

noncomputable section

variable {A D : Type*}
variable [Fintype A] [DecidableEq A]
variable [Fintype D] [DecidableEq D]

/-- Partial trace over the right-hand finite tensor factor. -/
def finiteGeneralPartialTraceRight
    (M : Matrix (A × D) (A × D) ℂ) : Matrix A A ℂ :=
  fun a b => ∑ z : D, M (a, z) (b, z)

/-- The general finite partial trace is additive. -/
theorem finiteGeneralPartialTraceRight_add
    (M N : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight (M + N) =
      finiteGeneralPartialTraceRight M +
        finiteGeneralPartialTraceRight N := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Finset.sum_add_distrib]

/-- The general finite partial trace commutes with complex scalar
multiplication. -/
theorem finiteGeneralPartialTraceRight_smul
    (c : ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight (c • M) =
      c • finiteGeneralPartialTraceRight M := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Finset.mul_sum]

/-- The general finite partial trace preserves total matrix trace.
This holds for every finite matrix, without positivity or
self-adjointness assumptions. -/
theorem finiteGeneralPartialTraceRight_trace
    (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (finiteGeneralPartialTraceRight M) =
      Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, finiteGeneralPartialTraceRight,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end

end CRPCRD
