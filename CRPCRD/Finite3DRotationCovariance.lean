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


/-- The squared norm of the cross product is invariant under the
orientation-preserving cyclic coordinate permutation. -/
theorem cycle3_cross3_normSq (u v : Vec3) :
    normSq3 (cross3 (cycle3 u) (cycle3 v)) =
      normSq3 (cross3 u v) := by
  rw [← cycle3_cross3_covariant]
  exact cycle3_preserves_normSq (cross3 u v)

/-- Orthogonality of the cross product is preserved by the cyclic
coordinate rotation. -/
theorem cycle3_cross3_left_orthogonal (u v : Vec3) :
    dot3 (cycle3 u) (cross3 (cycle3 u) (cycle3 v)) = 0 := by
  rw [← cycle3_cross3_covariant]
  rw [← cycle3_preserves_dot]
  exact dot3_left_cross_eq_zero u v

/-- The right-input orthogonality identity is preserved by the cyclic
coordinate rotation. -/
theorem cycle3_cross3_right_orthogonal (u v : Vec3) :
    dot3 (cycle3 v) (cross3 (cycle3 u) (cycle3 v)) = 0 := by
  rw [← cycle3_cross3_covariant]
  rw [← cycle3_preserves_dot]
  exact dot3_right_cross_eq_zero u v


/-- The orientation-preserving cyclic rotation preserves scalar
triple products, hence preserves oriented volume. -/
theorem cycle3_scalar_triple_preserved (u v w : Vec3) :
    dot3 (cycle3 u) (cross3 (cycle3 v) (cycle3 w)) =
      dot3 u (cross3 v w) := by
  rw [← cycle3_cross3_covariant, ← cycle3_preserves_dot]

/-- Both orthogonality identities and the oriented volume are
simultaneously invariant under the cyclic coordinate rotation. -/
theorem cycle3_spatial_orientation_laws (u v w : Vec3) :
    dot3 (cycle3 u) (cross3 (cycle3 u) (cycle3 v)) = 0 ∧
    dot3 (cycle3 v) (cross3 (cycle3 u) (cycle3 v)) = 0 ∧
    dot3 (cycle3 u) (cross3 (cycle3 v) (cycle3 w)) =
      dot3 u (cross3 v w) :=
  ⟨cycle3_cross3_left_orthogonal u v,
    cycle3_cross3_right_orthogonal u v,
    cycle3_scalar_triple_preserved u v w⟩

/-- The second iterate is the inverse of the cyclic coordinate
rotation. -/
theorem cycle3_inverse (v : Vec3) :
    cycle3 (cycle3 (cycle3 v)) = v :=
  cycle3_order_three v

/-- Conjugation by the cyclic rotation permutes the coordinate-axis
half-turns in the same cyclic order. -/
theorem cycle3_conjugates_halfTurnX_to_Z (v : Vec3) :
    cycle3 (halfTurnX (cycle3 (cycle3 v))) = halfTurnZ v := by
  ext i
  fin_cases i <;> simp [cycle3, halfTurnX, halfTurnZ]

theorem cycle3_conjugates_halfTurnY_to_X (v : Vec3) :
    cycle3 (halfTurnY (cycle3 (cycle3 v))) = halfTurnX v := by
  ext i
  fin_cases i <;> simp [cycle3, halfTurnY, halfTurnX]

theorem cycle3_conjugates_halfTurnZ_to_Y (v : Vec3) :
    cycle3 (halfTurnZ (cycle3 (cycle3 v))) = halfTurnY v := by
  ext i
  fin_cases i <;> simp [cycle3, halfTurnZ, halfTurnY]

/-- The cyclic rotation and coordinate half-turns obey the expected
conjugation action on the Klein-four subgroup. -/
theorem cycle3_half_turn_conjugation_laws (v : Vec3) :
    cycle3 (halfTurnX (cycle3 (cycle3 v))) = halfTurnZ v ∧
    cycle3 (halfTurnY (cycle3 (cycle3 v))) = halfTurnX v ∧
    cycle3 (halfTurnZ (cycle3 (cycle3 v))) = halfTurnY v :=
  ⟨cycle3_conjugates_halfTurnX_to_Z v,
    cycle3_conjugates_halfTurnY_to_X v,
    cycle3_conjugates_halfTurnZ_to_Y v⟩

end CRPCRD.SpatialClosure
