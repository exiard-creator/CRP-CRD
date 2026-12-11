import Mathlib
import CRPCRD.CrossProduct

/-!
# Covariance of the coordinate cross product under a proper rotation

This module checks the three-dimensional cross-product construction
under the cyclic coordinate permutation (x,y,z) ↦ (y,z,x). This
permutation preserves the Euclidean inner product and orientation.
The result is a concrete subgroup-level covariance check related to
Theorem 13.4, not the classification under every element of SO(3),
and not the all-dimensional theorem.
-/

namespace CRPCRD.SpatialClosure

/-- The cyclic coordinate permutation (x,y,z) ↦ (y,z,x). -/
def cycle3 (v : Vec3) : Vec3 := ![v 1, v 2, v 0]

/-- The cyclic coordinate permutation has order three. -/
theorem cycle3_order_three (v : Vec3) :
    cycle3 (cycle3 (cycle3 v)) = v := by
  ext i
  fin_cases i <;> simp [cycle3]

/-- The cyclic coordinate permutation preserves the inner product. -/
theorem cycle3_preserves_dot (u v : Vec3) :
    dot3 (cycle3 u) (cycle3 v) = dot3 u v := by
  simp [cycle3, dot3]
  ring

/-- The cyclic coordinate permutation preserves the squared norm. -/
theorem cycle3_preserves_normSq (v : Vec3) :
    normSq3 (cycle3 v) = normSq3 v := by
  exact cycle3_preserves_dot v v

/--
The cross product commutes with the orientation-preserving cyclic
coordinate permutation.
-/
theorem cycle3_cross3_covariant (u v : Vec3) :
    cycle3 (cross3 u v) = cross3 (cycle3 u) (cycle3 v) := by
  ext i
  fin_cases i <;> simp [cycle3, cross3] <;> ring

end CRPCRD.SpatialClosure
