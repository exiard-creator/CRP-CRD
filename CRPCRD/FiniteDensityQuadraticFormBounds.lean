import Mathlib
import CRPCRD.FiniteDensityAffineShiftExtension

/-!
# Component expansion of finite quadratic forms

This module records the component expansion of the quadratic form
used by Matrix.PosSemidef. The absolute-value estimate by the entrywise
matrix sum is a separate next lemma and is not claimed here.

No existing declarations are modified. This code is unverified pending
a local Lean 4.19.0 / Mathlib 4.19.0 build. The user-managed error/
directory is not part of this change.
-/

namespace CRPCRD

open scoped Matrix

/-- Expand the standard matrix quadratic form
dotProduct (star x) (A *ᵥ x) into its two-index component sum. -/
theorem finiteDensityQuadraticForm_component_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    dotProduct (star x) (A *ᵥ x) =
      ∑ i, ∑ j, (star (x i)) * A i j * x j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end CRPCRD
