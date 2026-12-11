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

end CRPCRD.SpatialClosure
