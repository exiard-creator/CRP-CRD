import Mathlib

/-!
# Abstract radial reduction for branch weights

This module isolates the radial-reduction step used in the proof of
Theorem 8.14. If a weight is already known to be constant on vectors
with equal norm, then a fixed unit vector defines a one-variable
profile through which the weight factors.

The module does not derive equal-norm invariance from unitary
invariance, does not prove continuity or the additive functional
equation, and does not establish the theorem's final quadratic form.
-/

namespace CRPCRD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial profile of a weight relative to a chosen unit vector. -/
def radialBranchProfile (w : E → ℝ) (e : E) (r : ℝ≥0) : ℝ :=
  w ((r : ℝ) • e)

/-- A nonnegative real scalar multiple of a unit vector has that norm. -/
theorem norm_nnnorm_smul_unit (e x : E) (he : ‖e‖ = 1) :
    ‖((‖x‖₊ : ℝ) • e)‖ = ‖x‖ := by
  rw [norm_smul, he]
  simp [Real.norm_eq_abs]

/--
If a weight is invariant under equality of norms, it factors through
the norm via the radial profile defined by any chosen unit vector.
-/
theorem radialBranchWeight_factorization
    (w : E → ℝ) (e : E) (he : ‖e‖ = 1)
    (hinv : ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y)
    (x : E) :
    w x = radialBranchProfile w e ‖x‖₊ := by
  apply hinv
  exact (norm_nnnorm_smul_unit e x he).symm

/--
The radial profile is independent of the chosen unit reference vector
whenever the weight depends only on the norm.
-/
theorem radialBranchProfile_independent
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hinv : ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y)
    (r : ℝ≥0) :
    radialBranchProfile w e r = radialBranchProfile w f r := by
  unfold radialBranchProfile
  apply hinv
  rw [norm_smul, norm_smul, he, hf]
  simp [Real.norm_eq_abs]

end CRPCRD
