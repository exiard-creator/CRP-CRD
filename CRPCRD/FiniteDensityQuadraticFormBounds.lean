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

/-- Bound a finite complex quadratic form by the entrywise absolute
matrix sum times the squared coordinate sum. The proof uses only
finite sums and the scalar inequality
2 * |x i| * |x j| ≤ |x i|^2 + |x j|^2. -/
theorem finiteDensityQuadraticForm_abs_le_entrySum_times_normSq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖∑ i, ∑ j, (star (x i)) * A i j * x j‖ ≤
      (∑ i, ∑ j, ‖A i j‖) * (∑ k, ‖x k‖ ^ 2) := by
  let S : ℝ := ∑ k, ‖x k‖ ^ 2
  have hcoord (i : ι) : ‖x i‖ ^ 2 ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum
      (fun k hk => sq_nonneg (‖x k‖))
      (Finset.mem_univ i)
  have hprod (i j : ι) : ‖x i‖ * ‖x j‖ ≤ S := by
    have hAMGM :
        2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
    have hsum :
        ‖x i‖ ^ 2 + ‖x j‖ ^ 2 ≤ S + S :=
      add_le_add (hcoord i) (hcoord j)
    dsimp [S]
    nlinarith
  have hterm (i j : ι) :
      ‖(star (x i)) * A i j * x j‖ ≤ ‖A i j‖ * S := by
    rw [norm_mul, norm_mul, norm_star]
    calc
      (‖x i‖ * ‖A i j‖) * ‖x j‖ =
          ‖A i j‖ * (‖x i‖ * ‖x j‖) := by ring
      _ ≤ ‖A i j‖ * S :=
        mul_le_mul_of_nonneg_left (hprod i j) (norm_nonneg _)
  calc
    ‖∑ i, ∑ j, (star (x i)) * A i j * x j‖ ≤
        ∑ i, ‖∑ j, (star (x i)) * A i j * x j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖(star (x i)) * A i j * x j‖ := by
      apply Finset.sum_le_sum
      intro i hi
      exact norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * S := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hterm i j
    _ = (∑ i, ∑ j, ‖A i j‖) * S := by
      simp [Finset.sum_mul]
    _ = (∑ i, ∑ j, ‖A i j‖) * (∑ k, ‖x k‖ ^ 2) := by
      rfl

end CRPCRD
