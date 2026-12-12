import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Finite simplicial curvature identities

A real edge cochain defines oriented triangle curvature by summing
its three edge values. This module proves pullback compatibility,
quadrilateral triangulation independence, and closed-path gauge
invariance. The triangle and tetrahedron identities are defined in
FinitePullbackConnection and reused here.
-/

namespace CRPCRD.Omnidirectional

/-- Curvature of a pulled-back edge cochain is the curvature
of the image triangle. -/
theorem discreteTriangleCurvature_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) x y z =
      discreteTriangleCurvature A (q x) (q y) (q z) := by
  rfl

/-- Circulation around the oriented quadrilateral
i → j → k → l → i. -/
def discreteQuadrilateralCirculation
    {V : Type*} (A : DiscreteConnection V) (i j k l : V) : ℝ :=
  A i j + A j k + A k l + A l i

/-- The diagonal i--k triangulation reproduces the quadrilateral
boundary circulation as the sum of its two triangle curvatures. -/
theorem discreteQuadrilateralCirculation_split_ik
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j k +
      discreteTriangleCurvature A i k l =
        discreteQuadrilateralCirculation A i j k l := by
  simp only [discreteTriangleCurvature, discreteQuadrilateralCirculation]
  rw [hA k i]
  ring

/-- The diagonal j--l triangulation reproduces the same
quadrilateral boundary circulation. -/
theorem discreteQuadrilateralCirculation_split_jl
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j l +
      discreteTriangleCurvature A j k l =
        discreteQuadrilateralCirculation A i j k l := by
  simp only [discreteTriangleCurvature, discreteQuadrilateralCirculation]
  rw [hA l j]
  ring

/-- The total triangular curvature is independent of which diagonal
triangulates a quadrilateral, provided edge values are antisymmetric. -/
theorem discreteQuadrilateral_diagonal_independence
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j k +
      discreteTriangleCurvature A i k l =
    discreteTriangleCurvature A i j l +
      discreteTriangleCurvature A j k l := by
  rw [discreteQuadrilateralCirculation_split_ik A hA,
    discreteQuadrilateralCirculation_split_jl A hA]

/-- A closed finite path has gauge-invariant additive holonomy.
The vertices list is interpreted as successive targets, so the
closedness hypothesis states that its final endpoint is the start. -/
theorem discreteClosedPathHolonomy_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral (discreteGaugeTransform A χ) start vertices =
      discretePathIntegral A start vertices := by
  exact discretePathIntegral_closed_gauge_invariant A χ start vertices hclosed

end CRPCRD.Omnidirectional
