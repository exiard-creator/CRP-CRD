import Mathlib
import CRPCRD.FiniteRotationCommutant

/-!
# Three-dimensional bivector-to-vector intertwiners

The four-dimensional stabilizer analysis is complemented
here by an explicit three-coordinate model of Λ²(ℝ³). The Hodge
identification sends the bivector coordinates (b₁₂,b₁₃,b₂₃) to
(b₂₃,-b₁₃,b₁₂). Any linear map from this bivector model to ℝ³ that
intertwines the three coordinate half-turns and the cyclic rotation
is a scalar multiple of this Hodge identification.

The module first proves the finite-generator coordinate version,
then strengthens it to the full proper-rotation hypothesis using
the characterization of proper rotations in FiniteRotationCommutant.
This is the SO(3)-level classification in the explicit coordinate
representation; the identification with arbitrary oriented
three-dimensional Euclidean spaces and their exterior powers remains
to be formalized.
-/

namespace CRPCRD.SpatialClosure

abbrev Bivector3 := Fin 3 → ℝ

/-- Hodge identification from bivector coordinates to vector
coordinates. -/
def bivectorToVec3 : Bivector3 →ₗ[ℝ] Vec3 where
  toFun b := ![b 2, -b 1, b 0]
  map_add' b c := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a b := by
    ext i
    fin_cases i <;> simp

/-- Inverse coordinate identification from vectors to bivectors. -/
def hodgeInverse3 : Vec3 →ₗ[ℝ] Bivector3 where
  toFun v := ![v 2, -v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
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


/-- Euclidean inner product on the three bivector coordinates. -/
def dotBivector3 (b c : Bivector3) : ℝ :=
  b 0 * c 0 + b 1 * c 1 + b 2 * c 2

def normSqBivector3 (b : Bivector3) : ℝ :=
  dotBivector3 b b

theorem bivectorToVec3_preserves_dot (b c : Bivector3) :
    dot3 (bivectorToVec3 b) (bivectorToVec3 c) =
      dotBivector3 b c := by
  simp [dot3, dotBivector3, bivectorToVec3]
  ring

theorem bivectorToVec3_preserves_normSq (b : Bivector3) :
    normSq3 (bivectorToVec3 b) = normSqBivector3 b :=
  bivectorToVec3_preserves_dot b b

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


/-- Explicit exterior-square coordinate action of the x-axis
half-turn: (b₁₂,b₁₃,b₂₃) ↦ (-b₁₂,-b₁₃,b₂₃). -/
theorem bivectorHalfTurnX_coordinates (b : Bivector3) :
    bivectorHalfTurnX b = ![-b 0, -b 1, b 2] := by
  ext i
  fin_cases i <;> simp [bivectorHalfTurnX, bivectorToVec3,
    hodgeInverse3, halfTurnX]

/-- Explicit exterior-square coordinate action of the y-axis
half-turn: (b₁₂,b₁₃,b₂₃) ↦ (-b₁₂,b₁₃,-b₂₃). -/
theorem bivectorHalfTurnY_coordinates (b : Bivector3) :
    bivectorHalfTurnY b = ![-b 0, b 1, -b 2] := by
  ext i
  fin_cases i <;> simp [bivectorHalfTurnY, bivectorToVec3,
    hodgeInverse3, halfTurnY]

/-- Explicit exterior-square coordinate action of the z-axis
half-turn: (b₁₂,b₁₃,b₂₃) ↦ (b₁₂,-b₁₃,-b₂₃). -/
theorem bivectorHalfTurnZ_coordinates (b : Bivector3) :
    bivectorHalfTurnZ b = ![b 0, -b 1, -b 2] := by
  ext i
  fin_cases i <;> simp [bivectorHalfTurnZ, bivectorToVec3,
    hodgeInverse3, halfTurnZ]

/-- Explicit exterior-square coordinate action induced by the
cyclic generator in the vector representation. -/
theorem bivectorCycle3_coordinates (b : Bivector3) :
    bivectorCycle3 b = ![b 2, -b 0, -b 1] := by
  ext i
  fin_cases i <;> simp [bivectorCycle3, bivectorToVec3,
    hodgeInverse3, cycle3] <;> ring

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


/-- Transport a proper vector rotation to the bivector coordinate
representation through the Hodge identification. -/
def bivectorAction3 (R : Vec3 →ₗ[ℝ] Vec3) (b : Bivector3) : Bivector3 :=
  hodgeInverse3 (R (bivectorToVec3 b))

/-- Full three-dimensional proper-rotation version of the
bivector-to-vector intertwiner classification. Equivariance under
every inner-product- and cross-product-preserving linear map implies
that the map is a scalar multiple of the Hodge identification. -/
theorem equivariant_bivector3_map_is_scalar_hodge_of_proper_rotations
    (T : Bivector3 →ₗ[ℝ] Vec3)
    (hR : ∀ R : Vec3 →ₗ[ℝ] Vec3, IsProperRotation3 R →
      ∀ b, T (bivectorAction3 R b) = R (T b)) :
    ∃ c : ℝ, ∀ b, T b = c • bivectorToVec3 b := by
  have hC : ∀ b, T (bivectorCycle3 b) = cycle3 (T b) := by
    intro b
    simpa [bivectorAction3, bivectorCycle3, cycle3Linear] using
      hR cycle3Linear cycle3Linear_isProperRotation3 b
  have hX : ∀ b, T (bivectorHalfTurnX b) = halfTurnX (T b) := by
    intro b
    simpa [bivectorAction3, bivectorHalfTurnX, halfTurnXLinear] using
      hR halfTurnXLinear halfTurnXLinear_isProperRotation3 b
  have hY : ∀ b, T (bivectorHalfTurnY b) = halfTurnY (T b) := by
    intro b
    simpa [bivectorAction3, bivectorHalfTurnY, halfTurnYLinear] using
      hR halfTurnYLinear halfTurnYLinear_isProperRotation3 b
  have hZ : ∀ b, T (bivectorHalfTurnZ b) = halfTurnZ (T b) := by
    intro b
    simpa [bivectorAction3, bivectorHalfTurnZ, halfTurnZLinear] using
      hR halfTurnZLinear halfTurnZLinear_isProperRotation3 b
  exact equivariant_bivector3_map_is_scalar_hodge T hC hX hY hZ


/-- The Hodge scalar in the proper-rotation classification is
unique. It can be recovered by evaluating the intertwiner on the
bivector corresponding to the first coordinate vector. -/
theorem equivariant_bivector3_map_hodge_scalar_unique
    (T : Bivector3 →ₗ[ℝ] Vec3)
    (hR : ∀ R : Vec3 →ₗ[ℝ] Vec3, IsProperRotation3 R →
      ∀ b, T (bivectorAction3 R b) = R (T b)) :
    ∃! c : ℝ, ∀ b, T b = c • bivectorToVec3 b := by
  obtain ⟨c, hc⟩ :=
    equivariant_bivector3_map_is_scalar_hodge_of_proper_rotations T hR
  refine ⟨c, hc, ?_⟩
  intro d hd
  have hvalue := (hd (hodgeInverse3 ![1, 0, 0])).symm.trans
    (hc (hodgeInverse3 ![1, 0, 0]))
  have hcoordinate := congrArg (fun v : Vec3 => v 0) hvalue
  simpa [hodgeInverse3, bivectorToVec3] using hcoordinate.symm

/-- A nonzero intertwiner in the three-dimensional classification
is an isomorphism of the finite coordinate spaces. The scalar
classification identifies the only possible kernel: it is trivial
exactly when the Hodge scalar is nonzero. -/
theorem equivariant_bivector3_map_injective_iff_hodge_scalar_nonzero
    (T : Bivector3 →ₗ[ℝ] Vec3)
    (hR : ∀ R : Vec3 →ₗ[ℝ] Vec3, IsProperRotation3 R →
      ∀ b, T (bivectorAction3 R b) = R (T b)) :
    Function.Injective T ↔
      ∃ c : ℝ, c ≠ 0 ∧
        ∀ b, T b = c • bivectorToVec3 b := by
  obtain ⟨c, hc⟩ :=
    equivariant_bivector3_map_hodge_scalar_unique T hR
  constructor
  · intro hinj
    have hcne : c ≠ 0 := by
      intro hczero
      have hzero : T (hodgeInverse3 ![1, 0, 0]) = 0 := by
        rw [hc.1, hczero]
        simp
      have hinput : hodgeInverse3 ![1, 0, 0] ≠ 0 := by
        intro hz
        have := congrArg bivectorToVec3 hz
        simp [bivectorToVec3_hodgeInverse3] at this
      apply hinput
      apply hinj
      simpa using hzero
    exact ⟨c, hcne, hc.1⟩
  · rintro ⟨d, hd, hrepresentation⟩
    intro x y hxy
    have hdx : d • bivectorToVec3 x = d • bivectorToVec3 y := by
      rw [← hrepresentation x, ← hrepresentation y, hxy]
    have hsub : d • (bivectorToVec3 x - bivectorToVec3 y) = 0 := by
      rw [smul_sub, hdx]
      simp
    have hdiff : bivectorToVec3 x - bivectorToVec3 y = 0 :=
      (smul_eq_zero.mp hsub).resolve_left hd
    have hvec : bivectorToVec3 x = bivectorToVec3 y :=
      sub_eq_zero.mp hdiff
    have := congrArg hodgeInverse3 hvec
    simpa [hodgeInverse3_bivectorToVec3] using this

/-- In the three-dimensional classification, the intertwiner is
nonzero exactly when its Hodge scalar is nonzero. -/
theorem equivariant_bivector3_map_nonzero_iff_hodge_scalar_nonzero
    (T : Bivector3 →ₗ[ℝ] Vec3)
    (hR : ∀ R : Vec3 →ₗ[ℝ] Vec3, IsProperRotation3 R →
      ∀ b, T (bivectorAction3 R b) = R (T b)) :
    (T ≠ 0) ↔
      ∃ c : ℝ, c ≠ 0 ∧
        ∀ b, T b = c • bivectorToVec3 b := by
  obtain ⟨c, hc⟩ :=
    equivariant_bivector3_map_is_scalar_hodge_of_proper_rotations
      T hR
  constructor
  · intro hT
    have hcne : c ≠ 0 := by
      intro hczero
      apply hT
      apply LinearMap.ext
      intro b
      rw [hc b, hczero]
      simp
    exact ⟨c, hcne, hc⟩
  · rintro ⟨d, hd, hrepresentation⟩ hTzero
    have hvalue := hrepresentation (hodgeInverse3 ![1, 0, 0])
    have hzero : T (hodgeInverse3 ![1, 0, 0]) = 0 := by
      rw [hTzero]
      simp
    have hvector : bivectorToVec3 (hodgeInverse3 ![1, 0, 0]) =
        ![1, 0, 0] := by
      exact bivectorToVec3_hodgeInverse3 ![1, 0, 0]
    rw [hvector] at hvalue
    have hfirst0 := congrArg
      (fun v : Vec3 => v 0) hzero
    have hfirst := congrArg
      (fun v : Vec3 => v 0) hvalue
    simp at hfirst0 hfirst
    exact hd (by linarith)

end CRPCRD.SpatialClosure
