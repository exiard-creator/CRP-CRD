import Mathlib
import CRPCRD.CrossProduct
import CRPCRD.Finite3DRotationCovariance

/-!
# Explicit proper half-turns in three-dimensional coordinates

The three diagonal sign changes below are rotations by pi about the
coordinate axes. Each preserves the Euclidean inner product and the
oriented cross product. They provide additional concrete SO(3)
covariance checks; they are not a proof of covariance under all SO(3).
-/

namespace CRPCRD.SpatialClosure

/-- Rotation by pi about the first coordinate axis. -/
def halfTurnX (v : Vec3) : Vec3 := ![v 0, -v 1, -v 2]

/-- Rotation by pi about the second coordinate axis. -/
def halfTurnY (v : Vec3) : Vec3 := ![-v 0, v 1, -v 2]

/-- Rotation by pi about the third coordinate axis. -/
def halfTurnZ (v : Vec3) : Vec3 := ![-v 0, -v 1, v 2]

theorem halfTurnX_involutive (v : Vec3) : halfTurnX (halfTurnX v) = v := by
  ext i
  fin_cases i <;> simp [halfTurnX]

theorem halfTurnY_involutive (v : Vec3) : halfTurnY (halfTurnY v) = v := by
  ext i
  fin_cases i <;> simp [halfTurnY]

theorem halfTurnZ_involutive (v : Vec3) : halfTurnZ (halfTurnZ v) = v := by
  ext i
  fin_cases i <;> simp [halfTurnZ]

theorem halfTurnX_preserves_dot (u v : Vec3) :
    dot3 (halfTurnX u) (halfTurnX v) = dot3 u v := by
  simp [halfTurnX, dot3]

theorem halfTurnY_preserves_dot (u v : Vec3) :
    dot3 (halfTurnY u) (halfTurnY v) = dot3 u v := by
  simp [halfTurnY, dot3]

theorem halfTurnZ_preserves_dot (u v : Vec3) :
    dot3 (halfTurnZ u) (halfTurnZ v) = dot3 u v := by
  simp [halfTurnZ, dot3]

theorem halfTurnX_cross3_covariant (u v : Vec3) :
    halfTurnX (cross3 u v) = cross3 (halfTurnX u) (halfTurnX v) := by
  ext i
  fin_cases i <;> simp [halfTurnX, cross3] <;> ring

theorem halfTurnY_cross3_covariant (u v : Vec3) :
    halfTurnY (cross3 u v) = cross3 (halfTurnY u) (halfTurnY v) := by
  ext i
  fin_cases i <;> simp [halfTurnY, cross3] <;> ring

theorem halfTurnZ_cross3_covariant (u v : Vec3) :
    halfTurnZ (cross3 u v) = cross3 (halfTurnZ u) (halfTurnZ v) := by
  ext i
  fin_cases i <;> simp [halfTurnZ, cross3] <;> ring

/-- Each coordinate half-turn preserves the squared Euclidean norm. -/
theorem halfTurnX_preserves_normSq (v : Vec3) :
    normSq3 (halfTurnX v) = normSq3 v := by
  exact halfTurnX_preserves_dot v v

theorem halfTurnY_preserves_normSq (v : Vec3) :
    normSq3 (halfTurnY v) = normSq3 v := by
  exact halfTurnY_preserves_dot v v

theorem halfTurnZ_preserves_normSq (v : Vec3) :
    normSq3 (halfTurnZ v) = normSq3 v := by
  exact halfTurnZ_preserves_dot v v

/-- The three nontrivial coordinate half-turns compose as the
Klein-four subgroup of SO(3). -/
theorem halfTurnX_comp_halfTurnY (v : Vec3) :
    halfTurnX (halfTurnY v) = halfTurnZ v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

theorem halfTurnY_comp_halfTurnZ (v : Vec3) :
    halfTurnY (halfTurnZ v) = halfTurnX v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

theorem halfTurnZ_comp_halfTurnX (v : Vec3) :
    halfTurnZ (halfTurnX v) = halfTurnY v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]


/-- The squared norm of a cross product is preserved by each
coordinate-axis half-turn. -/
theorem halfTurnX_cross3_preserves_normSq (u v : Vec3) :
    normSq3 (cross3 (halfTurnX u) (halfTurnX v)) =
      normSq3 (cross3 u v) := by
  rw [← halfTurnX_cross3_covariant]
  exact halfTurnX_preserves_normSq (cross3 u v)

theorem halfTurnY_cross3_preserves_normSq (u v : Vec3) :
    normSq3 (cross3 (halfTurnY u) (halfTurnY v)) =
      normSq3 (cross3 u v) := by
  rw [← halfTurnY_cross3_covariant]
  exact halfTurnY_preserves_normSq (cross3 u v)

theorem halfTurnZ_cross3_preserves_normSq (u v : Vec3) :
    normSq3 (cross3 (halfTurnZ u) (halfTurnZ v)) =
      normSq3 (cross3 u v) := by
  rw [← halfTurnZ_cross3_covariant]
  exact halfTurnZ_preserves_normSq (cross3 u v)

 
/-- The cross product remains orthogonal to the first input after
each coordinate-axis half-turn. -/
theorem halfTurnX_cross3_left_orthogonal (u v : Vec3) :
    dot3 (halfTurnX u) (cross3 (halfTurnX u) (halfTurnX v)) = 0 := by
  calc
    dot3 (halfTurnX u) (cross3 (halfTurnX u) (halfTurnX v)) =
        dot3 (halfTurnX u) (halfTurnX (cross3 u v)) := by
          rw [← halfTurnX_cross3_covariant]
    _ = dot3 u (cross3 u v) := halfTurnX_preserves_dot u (cross3 u v)
    _ = 0 := dot3_left_cross_eq_zero u v

theorem halfTurnY_cross3_left_orthogonal (u v : Vec3) :
    dot3 (halfTurnY u) (cross3 (halfTurnY u) (halfTurnY v)) = 0 := by
  calc
    dot3 (halfTurnY u) (cross3 (halfTurnY u) (halfTurnY v)) =
        dot3 (halfTurnY u) (halfTurnY (cross3 u v)) := by
          rw [← halfTurnY_cross3_covariant]
    _ = dot3 u (cross3 u v) := halfTurnY_preserves_dot u (cross3 u v)
    _ = 0 := dot3_left_cross_eq_zero u v

theorem halfTurnZ_cross3_left_orthogonal (u v : Vec3) :
    dot3 (halfTurnZ u) (cross3 (halfTurnZ u) (halfTurnZ v)) = 0 := by
  calc
    dot3 (halfTurnZ u) (cross3 (halfTurnZ u) (halfTurnZ v)) =
        dot3 (halfTurnZ u) (halfTurnZ (cross3 u v)) := by
          rw [← halfTurnZ_cross3_covariant]
    _ = dot3 u (cross3 u v) := halfTurnZ_preserves_dot u (cross3 u v)
    _ = 0 := dot3_left_cross_eq_zero u v

/-- The cross product remains orthogonal to the second input after
each coordinate-axis half-turn. -/
theorem halfTurnX_cross3_right_orthogonal (u v : Vec3) :
    dot3 (halfTurnX v) (cross3 (halfTurnX u) (halfTurnX v)) = 0 := by
  calc
    dot3 (halfTurnX v) (cross3 (halfTurnX u) (halfTurnX v)) =
        dot3 (halfTurnX v) (halfTurnX (cross3 u v)) := by
          rw [← halfTurnX_cross3_covariant]
    _ = dot3 v (cross3 u v) := halfTurnX_preserves_dot v (cross3 u v)
    _ = 0 := dot3_right_cross_eq_zero u v

theorem halfTurnY_cross3_right_orthogonal (u v : Vec3) :
    dot3 (halfTurnY v) (cross3 (halfTurnY u) (halfTurnY v)) = 0 := by
  calc
    dot3 (halfTurnY v) (cross3 (halfTurnY u) (halfTurnY v)) =
        dot3 (halfTurnY v) (halfTurnY (cross3 u v)) := by
          rw [← halfTurnY_cross3_covariant]
    _ = dot3 v (cross3 u v) := halfTurnY_preserves_dot v (cross3 u v)
    _ = 0 := dot3_right_cross_eq_zero u v

theorem halfTurnZ_cross3_right_orthogonal (u v : Vec3) :
    dot3 (halfTurnZ v) (cross3 (halfTurnZ u) (halfTurnZ v)) = 0 := by
  calc
    dot3 (halfTurnZ v) (cross3 (halfTurnZ u) (halfTurnZ v)) =
        dot3 (halfTurnZ v) (halfTurnZ (cross3 u v)) := by
          rw [← halfTurnZ_cross3_covariant]
    _ = dot3 v (cross3 u v) := halfTurnZ_preserves_dot v (cross3 u v)
    _ = 0 := dot3_right_cross_eq_zero u v

/-- Each coordinate half-turn preserves the scalar triple product,
the oriented volume of three vectors. -/
theorem halfTurnX_scalar_triple_preserved (u v w : Vec3) :
    dot3 (halfTurnX u) (cross3 (halfTurnX v) (halfTurnX w)) =
      dot3 u (cross3 v w) := by
  calc
    dot3 (halfTurnX u) (cross3 (halfTurnX v) (halfTurnX w)) =
        dot3 (halfTurnX u) (halfTurnX (cross3 v w)) := by
          rw [← halfTurnX_cross3_covariant]
    _ = dot3 u (cross3 v w) := halfTurnX_preserves_dot u (cross3 v w)

theorem halfTurnY_scalar_triple_preserved (u v w : Vec3) :
    dot3 (halfTurnY u) (cross3 (halfTurnY v) (halfTurnY w)) =
      dot3 u (cross3 v w) := by
  calc
    dot3 (halfTurnY u) (cross3 (halfTurnY v) (halfTurnY w)) =
        dot3 (halfTurnY u) (halfTurnY (cross3 v w)) := by
          rw [← halfTurnY_cross3_covariant]
    _ = dot3 u (cross3 v w) := halfTurnY_preserves_dot u (cross3 v w)

theorem halfTurnZ_scalar_triple_preserved (u v w : Vec3) :
    dot3 (halfTurnZ u) (cross3 (halfTurnZ v) (halfTurnZ w)) =
      dot3 u (cross3 v w) := by
  calc
    dot3 (halfTurnZ u) (cross3 (halfTurnZ v) (halfTurnZ w)) =
        dot3 (halfTurnZ u) (halfTurnZ (cross3 v w)) := by
          rw [← halfTurnZ_cross3_covariant]
    _ = dot3 u (cross3 v w) := halfTurnZ_preserves_dot u (cross3 v w)

/-- Coordinate half-turns commute pairwise; they generate an
abelian subgroup of the proper rotation group. -/
theorem halfTurnY_comp_halfTurnX (v : Vec3) :
    halfTurnY (halfTurnX v) = halfTurnZ v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

theorem halfTurnZ_comp_halfTurnY (v : Vec3) :
    halfTurnZ (halfTurnY v) = halfTurnX v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

theorem halfTurnX_comp_halfTurnZ (v : Vec3) :
    halfTurnX (halfTurnZ v) = halfTurnY v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

/-- Applying all three nontrivial coordinate half-turns returns the
original vector. -/
theorem halfTurnX_comp_halfTurnY_comp_halfTurnZ (v : Vec3) :
    halfTurnX (halfTurnY (halfTurnZ v)) = v := by
  ext i
  fin_cases i <;> simp [halfTurnX, halfTurnY, halfTurnZ]

/-- The three coordinate half-turns form the Klein-four multiplication
table: each nonidentity element squares to the identity and the product
of two distinct nonidentity elements is the third. -/
theorem coordinate_half_turns_klein_four_laws (v : Vec3) :
    halfTurnX (halfTurnX v) = v ∧
    halfTurnY (halfTurnY v) = v ∧
    halfTurnZ (halfTurnZ v) = v ∧
    halfTurnX (halfTurnY v) = halfTurnY (halfTurnX v) ∧
    halfTurnY (halfTurnZ v) = halfTurnZ (halfTurnY v) ∧
    halfTurnZ (halfTurnX v) = halfTurnX (halfTurnZ v) :=
  ⟨halfTurnX_involutive v, halfTurnY_involutive v,
    halfTurnZ_involutive v,
    by rw [halfTurnX_comp_halfTurnY, halfTurnY_comp_halfTurnX],
    by rw [halfTurnY_comp_halfTurnZ, halfTurnZ_comp_halfTurnY],
    by rw [halfTurnZ_comp_halfTurnX, halfTurnX_comp_halfTurnZ]⟩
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
