import Mathlib
import CRPCRD.FiniteProjectiveBornRule

/-!
# Finite projector-range orthogonality

This module proves the finite-coordinate projector criterion in
Proposition 16.3, equation (168), of
"Complementary Relational Dynamics and Three-Dimensional Closure":
for self-adjoint coordinate projectors, the product of two projectors
vanishes exactly when their ranges are orthogonal.

The result is stated for finite complex coordinate spaces. It does
not assert the corresponding theorem for arbitrary Hilbert spaces.
-/

namespace CRPCRD

/-- A coordinate basis vector at index i. -/
def finiteCoordinateBasisVector {κ : Type*} [DecidableEq κ]
    (i : κ) : κ → ℂ :=
  fun j => if j = i then 1 else 0

/-- Pairing against a coordinate basis vector reads the corresponding
coordinate. -/
theorem finiteComplexCoordinateInner_basis_left
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (i : κ) (z : κ → ℂ) :
    finiteComplexCoordinateInner (finiteCoordinateBasisVector i) z =
      z i := by
  classical
  simp [finiteComplexCoordinateInner, finiteCoordinateBasisVector]

/-- For finite self-adjoint coordinate projectors, vanishing product
is equivalent to orthogonality of their ranges. -/
theorem finiteCoordinateProjector_comp_eq_zero_iff_range_orthogonal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : FiniteCoordinateProjector κ) :
    P.map.comp Q.map = 0 ↔
      ∀ x y,
        finiteComplexCoordinateInner (P.map x) (Q.map y) = 0 := by
  constructor
  · intro h x y
    rw [P.selfAdjoint]
    have hzero : P.map (Q.map y) = 0 := by
      have h' := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L y) h
      simpa using h'
    simp [hzero, finiteComplexCoordinateInner]
  · intro h
    ext y
    funext i
    have hcoord :
        finiteComplexCoordinateInner
          (finiteCoordinateBasisVector i)
          (P.map (Q.map (finiteCoordinateBasisVector y))) = 0 := by
      rw [← P.selfAdjoint]
      exact h (finiteCoordinateBasisVector i)
        (Q.map (finiteCoordinateBasisVector y))
    rw [finiteComplexCoordinateInner_basis_left] at hcoord
    simpa [finiteCoordinateBasisVector] using hcoord

end CRPCRD
