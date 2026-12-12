import Mathlib

/-!
# Why the dimension bound matters for Theorem 8.14

The assumption dim(H) ≥ 2 in Theorem 8.14 cannot simply be
removed. On the one-dimensional complex Hilbert space ℂ, the norm
itself is a nonnegative, unitary-invariant weight, and orthogonal
additivity is automatic because orthogonal complex scalars have a
zero factor. Yet the norm is not the squared norm.

This file formalizes that counterexample. The inner product
convention on ℂ is ⟪x,y⟫ = conj(x) * y.
-/

namespace CRPCRD

/-- The one-dimensional counterexample weight: the norm rather than
its square. -/
def oneDimensionalNormBranchWeight (z : ℂ) : ℝ :=
  ‖z‖

/-- The norm weight is nonnegative. -/
theorem oneDimensionalNormBranchWeight_nonneg (z : ℂ) :
    0 ≤ oneDimensionalNormBranchWeight z :=
  norm_nonneg z

/-- The norm weight is normalized at the unit vector 1. -/
theorem oneDimensionalNormBranchWeight_normalized :
    oneDimensionalNormBranchWeight (1 : ℂ) = 1 := by
  simp [oneDimensionalNormBranchWeight]

/-- The norm weight is invariant under every complex-linear
isometric equivalence of the one-dimensional Hilbert space. -/
theorem oneDimensionalNormBranchWeight_unitary_invariant
    (U : ℂ ≃ₗᵢ[ℂ] ℂ) (z : ℂ) :
    oneDimensionalNormBranchWeight (U z) =
      oneDimensionalNormBranchWeight z :=
  U.norm_map z

/-- In one complex dimension, orthogonal complex scalars have a
zero factor. -/
theorem complex_orthogonal_factors_vanish
    (x y : ℂ) (hxy : Complex.conj x * y = 0) :
    x = 0 ∨ y = 0 := by
  rcases mul_eq_zero.mp hxy with hx | hy
  · left
    have h := congrArg Complex.conj hx
    simpa using h
  · exact Or.inr hy

/-- The norm weight is additively decomposable on orthogonal pairs
in the one-dimensional complex space. -/
theorem oneDimensionalNormBranchWeight_orthogonal_add
    (x y : ℂ) (hxy : Complex.conj x * y = 0) :
    oneDimensionalNormBranchWeight (x + y) =
      oneDimensionalNormBranchWeight x +
        oneDimensionalNormBranchWeight y := by
  rcases complex_orthogonal_factors_vanish x y hxy with hx | hy
  · simp [oneDimensionalNormBranchWeight, hx]
  · simp [oneDimensionalNormBranchWeight, hy]

/-- The norm weight is not the squared norm: at z = 2 it equals 2,
not 4. -/
theorem oneDimensionalNormBranchWeight_not_quadratic :
    oneDimensionalNormBranchWeight (2 : ℂ) ≠
      ‖(2 : ℂ)‖ ^ 2 := by
  norm_num [oneDimensionalNormBranchWeight]

/-- A complete one-dimensional counterexample to removing the
dimension-at-least-two hypothesis from the branch-weight theorem. -/
theorem oneDimensional_branchWeight_counterexample :
    ∃ w : ℂ → ℝ,
      (∀ z, 0 ≤ w z) ∧
      w 1 = 1 ∧
      (∀ U : ℂ ≃ₗᵢ[ℂ] ℂ, ∀ z, w (U z) = w z) ∧
      (∀ x y, Complex.conj x * y = 0 → w (x + y) = w x + w y) ∧
      (∃ z, w z ≠ ‖z‖ ^ 2) := by
  refine ⟨oneDimensionalNormBranchWeight, ?_, ?_, ?_, ?_, ?_⟩
  · exact oneDimensionalNormBranchWeight_nonneg
  · exact oneDimensionalNormBranchWeight_normalized
  · intro U z
    exact oneDimensionalNormBranchWeight_unitary_invariant U z
  · intro x y hxy
    exact oneDimensionalNormBranchWeight_orthogonal_add x y hxy
  · exact ⟨2, oneDimensionalNormBranchWeight_not_quadratic⟩

/-- The complex Hilbert space ℂ has complex dimension one. -/
theorem complex_finrank_eq_one :
    Module.finrank ℂ ℂ = 1 := by
  simp

end CRPCRD
