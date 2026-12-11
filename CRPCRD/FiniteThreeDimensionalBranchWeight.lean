import Mathlib
import CRPCRD.CrossProduct

/-!
# Orthogonal branch weights in three real coordinates

A finite-coordinate extension of the Pythagorean branch-weight identity
used in Theorem 8.14 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

This module proves the identity for vectors in R^3 with the explicit
coordinate inner product. It is not the theorem for arbitrary complex
Hilbert spaces: unitary invariance, continuity, radial reduction, and
the continuous functional equation remain outside this specialization.
-/

namespace CRPCRD.SpatialClosure

/-- The squared coordinate norm is the branch weight on R^3. -/
def branchWeight3 (v : Vec3) : ℝ := normSq3 v

/-- The coordinate branch weight is nonnegative. -/
theorem branchWeight3_nonneg (v : Vec3) :
    0 ≤ branchWeight3 v := by
  exact normSq3_nonneg v

/-- The branch weight is homogeneous of degree two. -/
theorem branchWeight3_smul (r : ℝ) (v : Vec3) :
    branchWeight3 (r • v) = r ^ 2 * branchWeight3 v := by
  simp [branchWeight3, normSq3, dot3, Pi.smul_apply]
  ring

/-- Orthogonal branches have additive squared weights in R^3. -/
theorem branchWeight3_add_of_orthogonal
    (u v : Vec3) (horth : dot3 u v = 0) :
    branchWeight3 (u + v) =
      branchWeight3 u + branchWeight3 v := by
  simp [branchWeight3, normSq3, dot3] at *
  nlinarith

/-- The three-coordinate branch weight vanishes only at the zero vector. -/
theorem branchWeight3_eq_zero_iff (v : Vec3) :
    branchWeight3 v = 0 ↔ v = 0 := by
  simpa [branchWeight3] using normSq3_eq_zero_iff v

/-- Parallelogram identity for the three-coordinate branch weight. -/
theorem branchWeight3_parallelogram (u v : Vec3) :
    branchWeight3 (u + v) + branchWeight3 (u - v) =
      2 * branchWeight3 u + 2 * branchWeight3 v := by
  simp [branchWeight3, normSq3, dot3]
  ring

/-- Polarization recovers the coordinate inner product from branch weights. -/
theorem branchWeight3_polarization (u v : Vec3) :
    4 * dot3 u v =
      branchWeight3 (u + v) - branchWeight3 (u - v) := by
  simp [branchWeight3, normSq3, dot3]
  ring

end CRPCRD.SpatialClosure
