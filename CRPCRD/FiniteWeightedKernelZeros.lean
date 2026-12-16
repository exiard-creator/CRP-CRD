import Mathlib
import CRPCRD.FiniteComplexPositiveKernel

/-!
# Support and zero-weight behavior of finite sampled kernels

This module sharpens the finite-sampling result in Proposition 4.3 of
"Omnidirectional Complementary Relational Dynamics". A sample with
zero weight contributes a zero row and column to the weighted matrix.
The statements are finite-sample identities only; they do not prove
the continuous weak-convergence assertion in the proposition.
-/

namespace CRPCRD.Omnidirectional

/-- A zero sampling weight makes its square-root factor zero. -/
theorem sqrt_weight_eq_zero_of_weight_eq_zero {N : ℕ}
    (w : FiniteNonnegativeWeights N) (i : Fin N)
    (hi : w.value i = 0) :
    Real.sqrt (w.value i) = 0 := by
  simp [hi]

/-- A zero-weight sample has a zero row in the weighted kernel. -/
theorem finiteWeightedSampleKernel_row_eq_zero {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i : Fin N)
    (hi : w.value i = 0) (j : Fin N) :
    finiteWeightedSampleKernel K.kernel w i j = 0 := by
  simp [finiteWeightedSampleKernel, hi]

/-- A zero-weight sample has a zero column in the weighted kernel. -/
theorem finiteWeightedSampleKernel_col_eq_zero {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i : Fin N)
    (hi : w.value i = 0) (j : Fin N) :
    finiteWeightedSampleKernel K.kernel w j i = 0 := by
  simp [finiteWeightedSampleKernel, hi]

/-- Either zero endpoint weight annihilates the corresponding entry. -/
theorem finiteWeightedSampleKernel_entry_eq_zero_of_endpoint_weight
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i j : Fin N)
    (hi : w.value i = 0 ∨ w.value j = 0) :
    finiteWeightedSampleKernel K.kernel w i j = 0 := by
  rcases hi with h | h
  · exact finiteWeightedSampleKernel_row_eq_zero K w i h j
  · have hcol := finiteWeightedSampleKernel_col_eq_zero K w j h i
    simpa using hcol

end CRPCRD.Omnidirectional
