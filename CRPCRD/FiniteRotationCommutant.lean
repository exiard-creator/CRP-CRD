import Mathlib
import CRPCRD.FiniteSO3HalfTurns

/-!
# Commutant of the coordinate rotation subgroup

A real-linear endomorphism of the three-dimensional coordinate
representation that commutes with the three coordinate half-turns
and the cyclic coordinate rotation is a scalar multiple of the
identity. The module also defines proper rotations by preservation
of the Euclidean inner product and oriented cross product, then
derives the same scalar classification from equivariance under every
such proper rotation.
-/

namespace CRPCRD.SpatialClosure

def basisX3 : Vec3 := ![1, 0, 0]
def basisY3 : Vec3 := ![0, 1, 0]
def basisZ3 : Vec3 := ![0, 0, 1]

theorem linearMap_basisX3_has_no_yz
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hX : ∀ v, T (halfTurnX v) = halfTurnX (T v)) :
    T basisX3 1 = 0 ∧ T basisX3 2 = 0 := by
  have h := hX basisX3
  have hfix : halfTurnX basisX3 = basisX3 := by
    ext i
    fin_cases i <;> simp [halfTurnX, basisX3]
  rw [hfix] at h
  constructor
  · have hc := congrFun h 1
    simp [halfTurnX] at hc
    linarith
  · have hc := congrFun h 2
    simp [halfTurnX] at hc
    linarith

theorem linearMap_basisY3_has_no_xz
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hY : ∀ v, T (halfTurnY v) = halfTurnY (T v)) :
    T basisY3 0 = 0 ∧ T basisY3 2 = 0 := by
  have h := hY basisY3
  have hfix : halfTurnY basisY3 = basisY3 := by
    ext i
    fin_cases i <;> simp [halfTurnY, basisY3]
  rw [hfix] at h
  constructor
  · have hc := congrFun h 0
    simp [halfTurnY] at hc
    linarith
  · have hc := congrFun h 2
    simp [halfTurnY] at hc
    linarith

theorem linearMap_basisZ3_has_no_xy
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hZ : ∀ v, T (halfTurnZ v) = halfTurnZ (T v)) :
    T basisZ3 0 = 0 ∧ T basisZ3 1 = 0 := by
  have h := hZ basisZ3
  have hfix : halfTurnZ basisZ3 = basisZ3 := by
    ext i
    fin_cases i <;> simp [halfTurnZ, basisZ3]
  rw [hfix] at h
  constructor
  · have hc := congrFun h 0
    simp [halfTurnZ] at hc
    linarith
  · have hc := congrFun h 1
    simp [halfTurnZ] at hc
    linarith

/-- Commutation with the coordinate half-turns forces the matrix
of T to be diagonal in the standard coordinate basis. -/
theorem linearMap_coordinate_basis_diagonal
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hX : ∀ v, T (halfTurnX v) = halfTurnX (T v))
    (hY : ∀ v, T (halfTurnY v) = halfTurnY (T v))
    (hZ : ∀ v, T (halfTurnZ v) = halfTurnZ (T v)) :
    T basisX3 1 = 0 ∧ T basisX3 2 = 0 ∧
    T basisY3 0 = 0 ∧ T basisY3 2 = 0 ∧
    T basisZ3 0 = 0 ∧ T basisZ3 1 = 0 :=
  ⟨(linearMap_basisX3_has_no_yz T hX).1,
   (linearMap_basisX3_has_no_yz T hX).2,
   (linearMap_basisY3_has_no_xz T hY).1,
   (linearMap_basisY3_has_no_xz T hY).2,
   (linearMap_basisZ3_has_no_xy T hZ).1,
   (linearMap_basisZ3_has_no_xy T hZ).2⟩

/-- The cyclic rotation identifies the three diagonal coefficients. -/
theorem linearMap_diagonal_coefficients_equal
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hC : ∀ v, T (cycle3 v) = cycle3 (T v))
    (hX : ∀ v, T (halfTurnX v) = halfTurnX (T v))
    (hY : ∀ v, T (halfTurnY v) = halfTurnY (T v))
    (hZ : ∀ v, T (halfTurnZ v) = halfTurnZ (T v)) :
    T basisX3 0 = T basisY3 1 ∧
    T basisY3 1 = T basisZ3 2 := by
  have hdiag := linearMap_coordinate_basis_diagonal T hX hY hZ
  have hcX := hC basisX3
  have hcZ := hC basisZ3
  have hcycleX : cycle3 basisX3 = basisZ3 := by
    ext i
    fin_cases i <;> simp [cycle3, basisX3, basisZ3]
  have hcycleZ : cycle3 basisZ3 = basisY3 := by
    ext i
    fin_cases i <;> simp [cycle3, basisZ3, basisY3]
  rw [hcycleX] at hcX
  rw [hcycleZ] at hcZ
  constructor
  · have hcX2 := congrFun hcX 2
    simp [cycle3] at hcX2
    have hcZ1 := congrFun hcZ 1
    simp [cycle3] at hcZ1
    exact hcX2.symm.trans hcZ1.symm
  · have hc := congrFun hcZ 1
    simp [cycle3] at hc
    exact hc

/-- Every endomorphism commuting with the three coordinate
half-turns and the cyclic rotation is a scalar multiple of identity. -/
theorem coordinate_rotation_commutant_is_scalar
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hC : ∀ v, T (cycle3 v) = cycle3 (T v))
    (hX : ∀ v, T (halfTurnX v) = halfTurnX (T v))
    (hY : ∀ v, T (halfTurnY v) = halfTurnY (T v))
    (hZ : ∀ v, T (halfTurnZ v) = halfTurnZ (T v)) :
    ∃ c : ℝ, ∀ v, T v = c • v := by
  let c : ℝ := T basisX3 0
  have hdiag := linearMap_coordinate_basis_diagonal T hX hY hZ
  have hcoeff := linearMap_diagonal_coefficients_equal T hC hX hY hZ
  have hx : T basisX3 = c • basisX3 := by
    ext i
    fin_cases i
    · simp [c, basisX3]
    · simpa [basisX3] using hdiag.1
    · simpa [basisX3] using hdiag.2.1
  have hy : T basisY3 = c • basisY3 := by
    ext i
    fin_cases i
    · simpa [basisY3] using hdiag.2.2.1
    · simpa [c, basisY3] using hcoeff.1.symm
    · simpa [basisY3] using hdiag.2.2.2.1
  have hz : T basisZ3 = c • basisZ3 := by
    ext i
    fin_cases i
    · simpa [basisZ3] using hdiag.2.2.2.2.1
    · simpa [basisZ3] using hdiag.2.2.2.2.2
    · simpa [c, basisZ3] using (hcoeff.1.trans hcoeff.2).symm
  refine ⟨c, ?_⟩
  intro v
  have hv : v = v 0 • basisX3 + v 1 • basisY3 + v 2 • basisZ3 := by
    ext i
    fin_cases i <;> simp [basisX3, basisY3, basisZ3]
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hx, hy, hz]
  ext i
  fin_cases i <;> simp [basisX3, basisY3, basisZ3, c] <;> ring


/-- Linear-map versions of the four proper coordinate rotations. -/
def cycle3Linear : Vec3 →ₗ[ℝ] Vec3 where
  toFun := cycle3
  map_add' u v := by
    ext i
    fin_cases i <;> simp [cycle3] <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [cycle3] <;> ring

def halfTurnXLinear : Vec3 →ₗ[ℝ] Vec3 where
  toFun := halfTurnX
  map_add' u v := by
    ext i
    fin_cases i <;> simp [halfTurnX] <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [halfTurnX] <;> ring

def halfTurnYLinear : Vec3 →ₗ[ℝ] Vec3 where
  toFun := halfTurnY
  map_add' u v := by
    ext i
    fin_cases i <;> simp [halfTurnY] <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [halfTurnY] <;> ring

def halfTurnZLinear : Vec3 →ₗ[ℝ] Vec3 where
  toFun := halfTurnZ
  map_add' u v := by
    ext i
    fin_cases i <;> simp [halfTurnZ] <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [halfTurnZ] <;> ring

/-- In three dimensions, a proper rotation is characterized here as
a real-linear map preserving the Euclidean inner product and the
oriented cross product. The latter condition records orientation. -/
def IsProperRotation3 (R : Vec3 →ₗ[ℝ] Vec3) : Prop :=
  (∀ u v, dot3 (R u) (R v) = dot3 u v) ∧
  (∀ u v, R (cross3 u v) = cross3 (R u) (R v))

theorem cycle3Linear_isProperRotation3 :
    IsProperRotation3 cycle3Linear := by
  constructor
  · intro u v
    exact cycle3_preserves_dot u v
  · intro u v
    exact cycle3_cross3_covariant u v

theorem halfTurnXLinear_isProperRotation3 :
    IsProperRotation3 halfTurnXLinear := by
  constructor
  · intro u v
    exact halfTurnX_preserves_dot u v
  · intro u v
    exact halfTurnX_cross3_covariant u v

theorem halfTurnYLinear_isProperRotation3 :
    IsProperRotation3 halfTurnYLinear := by
  constructor
  · intro u v
    exact halfTurnY_preserves_dot u v
  · intro u v
    exact halfTurnY_cross3_covariant u v

theorem halfTurnZLinear_isProperRotation3 :
    IsProperRotation3 halfTurnZLinear := by
  constructor
  · intro u v
    exact halfTurnZ_preserves_dot u v
  · intro u v
    exact halfTurnZ_cross3_covariant u v

/-- Equivariance under every proper rotation in the three-dimensional
coordinate representation implies the scalar-identity classification.
The proof only needs the four explicit proper rotations above. -/
theorem properRotationEquivariant_endomorphism_is_scalar
    (T : Vec3 →ₗ[ℝ] Vec3)
    (hR : ∀ R : Vec3 →ₗ[ℝ] Vec3, IsProperRotation3 R →
      ∀ v, T (R v) = R (T v)) :
    ∃ c : ℝ, ∀ v, T v = c • v := by
  apply coordinate_rotation_commutant_is_scalar T
  · intro v
    simpa [cycle3Linear] using
      hR cycle3Linear cycle3Linear_isProperRotation3 v
  · intro v
    simpa [halfTurnXLinear] using
      hR halfTurnXLinear halfTurnXLinear_isProperRotation3 v
  · intro v
    simpa [halfTurnYLinear] using
      hR halfTurnYLinear halfTurnYLinear_isProperRotation3 v
  · intro v
    simpa [halfTurnZLinear] using
      hR halfTurnZLinear halfTurnZLinear_isProperRotation3 v

end CRPCRD.SpatialClosure
