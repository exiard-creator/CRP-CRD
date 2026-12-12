import Mathlib
import CRPCRD.CrossProduct

/-!
# Stable one-coordinate shear degeneracy and regular nodal direction

Finite-coordinate formalizations of Proposition 22.10 and the
pointwise algebraic content of Theorem 22.13 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The first result shows that a common one-coordinate ansatz forces
the density-gradient/phase-gradient cross product to vanish.
The second records the nonzero normal direction at a regular node.
Smooth level-set regularity and manifold geometry are not asserted.
-/

namespace CRPCRD.SpatialClosure

/-- The density-gradient and gauge-invariant phase-gradient vectors
for a one-coordinate ansatz, with common coordinate direction q. -/
def finiteOneCoordinateShear
    (q : Vec3) (densitySlope phaseSlope : ℝ) : Vec3 :=
  cross3 (densitySlope • q) (phaseSlope • q)

/-- Two gradients proportional to the same coordinate covector
always have zero transverse shear. -/
theorem finiteOneCoordinateShear_eq_zero
    (q : Vec3) (densitySlope phaseSlope : ℝ) :
    finiteOneCoordinateShear q densitySlope phaseSlope = 0 := by
  unfold finiteOneCoordinateShear
  rw [cross3_smul_left, cross3_smul_right, cross3_self]
  simp

/-- Time-dependent coefficients do not affect the degeneracy:
the common one-coordinate direction alone forces zero shear. -/
theorem finiteOneCoordinateShear_persist
    (q : Vec3) (densitySlope phaseSlope : ℝ → ℝ) (t : ℝ) :
    finiteOneCoordinateShear q (densitySlope t) (phaseSlope t) = 0 :=
  finiteOneCoordinateShear_eq_zero q (densitySlope t) (phaseSlope t)

/-- The generated nodal direction is nonzero when the real and
imaginary gradients are linearly independent. -/
theorem regularNode_direction_ne_zero
    (gradReal gradImag : Vec3)
    (hreal : gradReal ≠ 0)
    (hindependent : ¬ ∃ c : ℝ, gradImag = c • gradReal) :
    cross3 gradReal gradImag ≠ 0 :=
  cross3_ne_zero_of_independent_pair gradReal gradImag hreal hindependent

/-- At a regular node, the generated direction is orthogonal to
both the real-part and imaginary-part gradients. -/
theorem regularNode_direction_orthogonal
    (gradReal gradImag : Vec3) :
    dot3 gradReal (cross3 gradReal gradImag) = 0 ∧
    dot3 gradImag (cross3 gradReal gradImag) = 0 :=
  ⟨dot3_left_cross_eq_zero gradReal gradImag,
   dot3_right_cross_eq_zero gradReal gradImag⟩

/-- Pointwise regular-node direction: nonzero and orthogonal to
both component gradients. -/
theorem regularNode_direction_properties
    (gradReal gradImag : Vec3)
    (hreal : gradReal ≠ 0)
    (hindependent : ¬ ∃ c : ℝ, gradImag = c • gradReal) :
    cross3 gradReal gradImag ≠ 0 ∧
    dot3 gradReal (cross3 gradReal gradImag) = 0 ∧
    dot3 gradImag (cross3 gradReal gradImag) = 0 :=
  ⟨regularNode_direction_ne_zero gradReal gradImag hreal hindependent,
   dot3_left_cross_eq_zero gradReal gradImag,
   dot3_right_cross_eq_zero gradReal gradImag⟩

end CRPCRD.SpatialClosure
