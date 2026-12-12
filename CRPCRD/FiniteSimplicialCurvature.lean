import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Finite simplicial curvature identities

A real edge cochain defines an oriented triangle curvature by summing
its three edge values. This module proves exact gauge invariance,
compatibility with pullback, orientation reversal under antisymmetry,
and cancellation of the oriented triangle curvatures on the boundary
of a tetrahedron.

These are finite cochain identities corresponding to the algebraic
structure used in Proposition 22.17 (equations 251--252) and the
pullback discussion in Proposition 11.2 (equations 117--119).
They are not the smooth Stokes theorem, differential forms, or
continuum holonomy.
-/

namespace CRPCRD.Omnidirectional

/-- Additive curvature around the oriented triangle i → j → k → i. -/
def discreteTriangleCurvature
    {V : Type*} (A : DiscreteConnection V) (i j k : V) : ℝ :=
  A i j + A j k + A k i

/-- Triangle curvature is invariant under an exact vertex gauge change. -/
theorem discreteTriangleCurvature_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k : V) :
    discreteTriangleCurvature (discreteGaugeTransform A χ) i j k =
      discreteTriangleCurvature A i j k := by
  simp [discreteTriangleCurvature, discreteGaugeTransform,
    discreteGaugeDifferential]
  ring

/-- Curvature of a pulled-back edge cochain is the curvature
of the image triangle. -/
theorem discreteTriangleCurvature_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) x y z =
      discreteTriangleCurvature A (q x) (q y) (q z) := by
  rfl

/-- Reversing the orientation of a triangle negates its curvature
when the edge cochain is antisymmetric. -/
theorem discreteTriangleCurvature_reverse
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k : V) :
    discreteTriangleCurvature A i k j =
      -discreteTriangleCurvature A i j k := by
  simp only [discreteTriangleCurvature]
  rw [hA i k, hA j i, hA k j]
  ring

/-- Oriented tetrahedral boundary curvature: the alternating sum
of its four oriented triangular faces. -/
def discreteTetrahedronBoundaryCurvature
    {V : Type*} (A : DiscreteConnection V) (i j k l : V) : ℝ :=
  discreteTriangleCurvature A j k l
    - discreteTriangleCurvature A i k l
    + discreteTriangleCurvature A i j l
    - discreteTriangleCurvature A i j k

/-- The oriented sum of the four face curvatures of a tetrahedron
vanishes for an antisymmetric edge cochain. This is the finite
simplicial identity corresponding to boundary-of-boundary cancellation. -/
theorem discreteTetrahedronBoundaryCurvature_eq_zero
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTetrahedronBoundaryCurvature A i j k l = 0 := by
  unfold discreteTetrahedronBoundaryCurvature discreteTriangleCurvature
  rw [hA l j, hA l i, hA k i]
  ring

end CRPCRD.Omnidirectional
