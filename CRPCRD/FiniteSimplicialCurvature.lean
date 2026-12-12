import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Finite simplicial curvature identities

A real edge cochain defines oriented triangle curvature by summing
its three edge values. This module proves gauge invariance, pullback
compatibility, orientation reversal, tetrahedral boundary cancellation,
and the two triangulations of a quadrilateral give the same boundary
circulation.

These are finite cochain identities related to Proposition 22.17
(equations 251--252) and Proposition 11.2 (equations 117--119).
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
vanishes for an antisymmetric edge cochain. -/
theorem discreteTetrahedronBoundaryCurvature_eq_zero
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTetrahedronBoundaryCurvature A i j k l = 0 := by
  unfold discreteTetrahedronBoundaryCurvature discreteTriangleCurvature
  rw [hA l j, hA l i, hA k i]
  ring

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
