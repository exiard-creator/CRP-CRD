import Mathlib
import CRPCRD.CrossProduct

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
  ring

theorem halfTurnY_preserves_dot (u v : Vec3) :
    dot3 (halfTurnY u) (halfTurnY v) = dot3 u v := by
  simp [halfTurnY, dot3]
  ring

theorem halfTurnZ_preserves_dot (u v : Vec3) :
    dot3 (halfTurnZ u) (halfTurnZ v) = dot3 u v := by
  simp [halfTurnZ, dot3]
  ring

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
    normSq3 (cross3 (halfTurnZ u) (cross3 (halfTurnZ v))) =
      normSq3 (cross3 u v) := by
  rw [← halfTurnZ_cross3_covariant]
  exact halfTurnZ_preserves_normSq (cross3 u v)



end CRPCRD.SpatialClosure
