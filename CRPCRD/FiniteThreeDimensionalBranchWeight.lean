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

/-- Symmetry of the real three-coordinate inner product. -/
theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp [dot3]
  ring

/-- The inner product is additive in its first coordinate vector. -/
theorem dot3_add_left (u v w : Vec3) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp [dot3]
  ring

/-- The inner product is additive in its second coordinate vector. -/
theorem dot3_add_right_branchWeight3 (u v w : Vec3) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp [dot3]
  ring

/-- Real scalar linearity in the first argument. -/
theorem dot3_smul_left (r : ℝ) (u v : Vec3) :
    dot3 (r • u) v = r * dot3 u v := by
  simp [dot3, Pi.smul_apply]
  ring

/-- Real scalar linearity in the second argument. -/
theorem dot3_smul_right (r : ℝ) (u v : Vec3) :
    dot3 u (r • v) = r * dot3 u v := by
  simp [dot3, Pi.smul_apply]
  ring

/-- The inner product of a vector with itself is its branch weight. -/
theorem dot3_self_eq_branchWeight3 (u : Vec3) :
    dot3 u u = branchWeight3 u := rfl

/-- Squared Cauchy–Schwarz inequality for the three-coordinate inner product. -/
theorem branchWeight3_cauchy_schwarz_sq (u v : Vec3) :
    (dot3 u v) ^ 2 ≤ branchWeight3 u * branchWeight3 v := by
  simpa [branchWeight3] using dot3_cauchy_schwarz_sq u v

/-- Exact expansion of the branch weight of a sum. -/
theorem branchWeight3_add_expansion (u v : Vec3) :
    branchWeight3 (u + v) =
      branchWeight3 u + branchWeight3 v + 2 * dot3 u v := by
  simp [branchWeight3, normSq3, dot3]
  ring

/-- Exact expansion of the branch weight of a difference. -/
theorem branchWeight3_sub_expansion (u v : Vec3) :
    branchWeight3 (u - v) =
      branchWeight3 u + branchWeight3 v - 2 * dot3 u v := by
  simp [branchWeight3, normSq3, dot3]
  ring

/-- Orthogonality is exactly the condition for additive branch weights
    in the sum-expansion identity. -/
theorem branchWeight3_add_eq_iff_orthogonal (u v : Vec3) :
    branchWeight3 (u + v) = branchWeight3 u + branchWeight3 v
      ↔ dot3 u v = 0 := by
  rw [branchWeight3_add_expansion]
  constructor <;> intro h <;> nlinarith

end CRPCRD.SpatialClosure
