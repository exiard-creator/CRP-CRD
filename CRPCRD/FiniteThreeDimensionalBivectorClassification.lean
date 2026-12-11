import Mathlib
import CRPCRD.FiniteRotationCommutant

/-!
# Three-dimensional bivector-to-vector intertwiners

The six-dimensional four-dimensional stabilizer work is complemented
here by an explicit three-coordinate model of Λ²(ℝ³). The Hodge
identification sends the bivector coordinates (b₁₂,b₁₃,b₂₃) to
(b₂₃,-b₁₃,b₁₂). Any linear map from this bivector model to ℝ³ that
intertwines the three coordinate half-turns and the cyclic rotation
is a scalar multiple of this Hodge identification.

This proves the finite-generator coordinate version of the
one-dimensionality statement. It is not yet a proof of equivariance
under every element of SO(3).
-/

namespace CRPCRD.SpatialClosure

abbrev Bivector3 := Fin 3 → ℝ

/-- Hodge identification from bivector coordinates to vector
coordinates. -/
def bivectorToVec3 : Bivector3 →ₗ[ℝ] Vec3 where
  toFun b := ![b 2, -b 1, b 0]
  map_add' b c := by
    ext i
    fin_cases i <;> simp
  map_smul' a b := by
    ext i
    fin_cases i <;> simp

/-- Inverse coordinate identification from vectors to bivectors. -/
def hodgeInverse3 : Vec3 →ₗ[ℝ] Bivector3 where
  toFun v := ![v 2, -v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' a v := by
    ext i
    fin_cases i <;> simp

theorem bivectorToVec3_hodgeInverse3 (v : Vec3) :
    bivectorToVec3 (hodgeInverse3 v) = v := by
  ext i
  fin_cases i <;> simp [bivectorToVec3, hodgeInverse3]

theorem hodgeInverse3_bivectorToVec3 (b : Bivector3) :
    hodgeInverse3 (bivectorToVec3 b) = b := by
  ext i
  fin_cases i <;> simp [bivectorToVec3, hodgeInverse3]

/-- The coordinate half-turn actions transported to the bivector
representation through the Hodge coordinate identification. -/
def bivectorHalfTurnX (b : Bivector3) : Bivector3 :=
  hodgeInverse3 (halfTurnX (bivectorToVec3 b))

def bivectorHalfTurnY (b : Bivector3) : Bivector3 :=
  hodgeInverse3 (halfTurnY (bivectorToVec3 b))

def bivectorHalfTurnZ (b : Bivector3) : Bivector3 :=
  hodgeInverse3 (halfTurnZ (bivectorToVec3 b))

def bivectorCycle3 (b : Bivector3) : Bivector3 :=
  hodgeInverse3 (cycle3 (bivectorToVec3 b))

/-- Equivariance under the coordinate generators forces a
bivector-to-vector linear map to be a scalar Hodge identification. -/
theorem equivariant_bivector3_map_is_scalar_hodge
    (T : Bivector3 →ₗ[ℝ] Vec3)
    (hC : ∀ b, T (bivectorCycle3 b) = cycle3 (T b))
    (hX : ∀ b, T (bivectorHalfTurnX b) = halfTurnX (T b))
    (hY : ∀ b, T (bivectorHalfTurnY b) = halfTurnY (T b))
    (hZ : ∀ b, T (bivectorHalfTurnZ b) = halfTurnZ (T b)) :
    ∃ c : ℝ, ∀ b, T b = c • bivectorToVec3 b := by
  let S : Vec3 →ₗ[ℝ] Vec3 := T.comp hodgeInverse3
  have hC' : ∀ v, S (cycle3 v) = cycle3 (S v) := by
    intro v
    change T (hodgeInverse3 (cycle3 v)) =
      cycle3 (T (hodgeInverse3 v))
    simpa [S, bivectorCycle3, bivectorToVec3_hodgeInverse3] using
      hC (hodgeInverse3 v)
  have hX' : ∀ v, S (halfTurnX v) = halfTurnX (S v) := by
    intro v
    change T (hodgeInverse3 (halfTurnX v)) =
      halfTurnX (T (hodgeInverse3 v))
    simpa [S, bivectorHalfTurnX, bivectorToVec3_hodgeInverse3] using
      hX (hodgeInverse3 v)
  have hY' : ∀ v, S (halfTurnY v) = halfTurnY (S v) := by
    intro v
    change T (hodgeInverse3 (halfTurnY v)) =
      halfTurnY (T (hodgeInverse3 v))
    simpa [S, bivectorHalfTurnY, bivectorToVec3_hodgeInverse3] using
      hY (hodgeInverse3 v)
  have hZ' : ∀ v, S (halfTurnZ v) = halfTurnZ (S v) := by
    intro v
    change T (hodgeInverse3 (halfTurnZ v)) =
      halfTurnZ (T (hodgeInverse3 v))
    simpa [S, bivectorHalfTurnZ, bivectorToVec3_hodgeInverse3] using
      hZ (hodgeInverse3 v)
  obtain ⟨c, hc⟩ :=
    coordinate_rotation_commutant_is_scalar S hC' hX' hY' hZ'
  refine ⟨c, ?_⟩
  intro b
  have hb := hc (bivectorToVec3 b)
  change T (hodgeInverse3 (bivectorToVec3 b)) =
    c • bivectorToVec3 b at hb
  simpa [hodgeInverse3_bivectorToVec3] using hb

end CRPCRD.SpatialClosure
