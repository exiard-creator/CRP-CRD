import Mathlib
import CRPCRD.FiniteFourDimensionalBivectorNoReturn

/-!
# Coordinate universal property of alternating pair relations

Theorem 13.1 states that a bilinear alternating pair relation factors
uniquely through the second exterior power. This module gives the
explicit four-dimensional coordinate realization: the six
coefficients of u ∧ v are precisely the coefficients needed to
reconstruct any alternating bilinear readout from its values on the
six coordinate basis pairs.
-/

namespace CRPCRD.SpatialClosure

/-- The coordinate expansion of a vector in the standard basis. -/
theorem vec4_basis_expansion (v : Vec4) :
    v = v 0 • basis4_0 + v 1 • basis4_1 +
      v 2 • basis4_2 + v 3 • basis4_3 := by
  ext i
  fin_cases i <;> simp [basis4_0, basis4_1, basis4_2, basis4_3]

/-- The coordinate expansion of a four-dimensional bivector. -/
theorem bivector4_basis_expansion (b : Bivector4) :
    b = b 0 • bivector4_01 + b 1 • bivector4_02 +
      b 2 • bivector4_03 + b 3 • bivector4_12 +
      b 4 • bivector4_13 + b 5 • bivector4_23 := by
  ext i
  fin_cases i <;> simp [bivector4_01, bivector4_02, bivector4_03,
    bivector4_12, bivector4_13, bivector4_23]

/-- The unique candidate factor map associated with a bilinear
readout on coordinate vector pairs. -/
def alternatingPairFactor4
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W) :
    Bivector4 →ₗ[ℝ] W where
  toFun b :=
    b 0 • R basis4_0 basis4_1 +
    b 1 • R basis4_0 basis4_2 +
    b 2 • R basis4_0 basis4_3 +
    b 3 • R basis4_1 basis4_2 +
    b 4 • R basis4_1 basis4_3 +
    b 5 • R basis4_2 basis4_3
  map_add' b c := by
    change
      (b 0 + c 0) • R basis4_0 basis4_1 +
      (b 1 + c 1) • R basis4_0 basis4_2 +
      (b 2 + c 2) • R basis4_0 basis4_3 +
      (b 3 + c 3) • R basis4_1 basis4_2 +
      (b 4 + c 4) • R basis4_1 basis4_3 +
      (b 5 + c 5) • R basis4_2 basis4_3 =
      (b 0 • R basis4_0 basis4_1 + b 1 • R basis4_0 basis4_2 +
       b 2 • R basis4_0 basis4_3 + b 3 • R basis4_1 basis4_2 +
       b 4 • R basis4_1 basis4_3 + b 5 • R basis4_2 basis4_3) +
      (c 0 • R basis4_0 basis4_1 + c 1 • R basis4_0 basis4_2 +
       c 2 • R basis4_0 basis4_3 + c 3 • R basis4_1 basis4_2 +
       c 4 • R basis4_1 basis4_3 + c 5 • R basis4_2 basis4_3)
    simp only [add_smul]
    abel
  map_smul' a b := by
    change
      (a * b 0) • R basis4_0 basis4_1 +
      (a * b 1) • R basis4_0 basis4_2 +
      (a * b 2) • R basis4_0 basis4_3 +
      (a * b 3) • R basis4_1 basis4_2 +
      (a * b 4) • R basis4_1 basis4_3 +
      (a * b 5) • R basis4_2 basis4_3 =
      a • (b 0 • R basis4_0 basis4_1 + b 1 • R basis4_0 basis4_2 +
       b 2 • R basis4_0 basis4_3 + b 3 • R basis4_1 basis4_2 +
       b 4 • R basis4_1 basis4_3 + b 5 • R basis4_2 basis4_3)
    simp only [mul_smul, smul_add]

/-- The factor map reconstructs an alternating bilinear relation
from its six coordinate pair values. -/
theorem alternatingPairFactor4_factors
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W)
    (hzero : ∀ u, R u u = 0)
    (hskew : ∀ u v, R u v = -R v u)
    (u v : Vec4) :
    alternatingPairFactor4 R (wedge4 u v) = R u v := by
  have h00 := hzero basis4_0
  have h11 := hzero basis4_1
  have h22 := hzero basis4_2
  have h33 := hzero basis4_3
  have h10 := hskew basis4_1 basis4_0
  have h20 := hskew basis4_2 basis4_0
  have h30 := hskew basis4_3 basis4_0
  have h21 := hskew basis4_2 basis4_1
  have h31 := hskew basis4_3 basis4_1
  have h32 := hskew basis4_3 basis4_2
  have hLHS : alternatingPairFactor4 R (wedge4 u v) =
      (u 0 * v 1 - u 1 * v 0) • R basis4_0 basis4_1 +
      (u 0 * v 2 - u 2 * v 0) • R basis4_0 basis4_2 +
      (u 0 * v 3 - u 3 * v 0) • R basis4_0 basis4_3 +
      (u 1 * v 2 - u 2 * v 1) • R basis4_1 basis4_2 +
      (u 1 * v 3 - u 3 * v 1) • R basis4_1 basis4_3 +
      (u 2 * v 3 - u 3 * v 2) • R basis4_2 basis4_3 := by
    simp [alternatingPairFactor4, wedge4]
  have hRHS : R u v =
      v 0 • (u 0 • R basis4_0 basis4_0 + u 1 • R basis4_1 basis4_0 +
        u 2 • R basis4_2 basis4_0 + u 3 • R basis4_3 basis4_0) +
      v 1 • (u 0 • R basis4_0 basis4_1 + u 1 • R basis4_1 basis4_1 +
        u 2 • R basis4_2 basis4_1 + u 3 • R basis4_3 basis4_1) +
      v 2 • (u 0 • R basis4_0 basis4_2 + u 1 • R basis4_1 basis4_2 +
        u 2 • R basis4_2 basis4_2 + u 3 • R basis4_3 basis4_2) +
      v 3 • (u 0 • R basis4_0 basis4_3 + u 1 • R basis4_1 basis4_3 +
        u 2 • R basis4_2 basis4_3 + u 3 • R basis4_3 basis4_3) := by
    conv_lhs => rw [vec4_basis_expansion u, vec4_basis_expansion v]
    simp only [map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
  rw [hLHS, hRHS, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  module

/-- Uniqueness of the factor map: decomposable coordinate bivectors
span the six-dimensional bivector space. -/
theorem alternatingPairFactor4_unique
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W)
    (L : Bivector4 →ₗ[ℝ] W)
    (hL : ∀ u v, L (wedge4 u v) = R u v) :
    L = alternatingPairFactor4 R := by
  apply LinearMap.ext
  intro b
  rw [bivector4_basis_expansion b]
  simp only [map_add, map_smul]
  have h01 : L bivector4_01 = R basis4_0 basis4_1 := by
    rw [← wedge4_basis01]
    exact hL basis4_0 basis4_1
  have h02 : L bivector4_02 = R basis4_0 basis4_2 := by
    rw [← wedge4_basis02]
    exact hL basis4_0 basis4_2
  have h03 : L bivector4_03 = R basis4_0 basis4_3 := by
    rw [← wedge4_basis03]
    exact hL basis4_0 basis4_3
  have h12 : L bivector4_12 = R basis4_1 basis4_2 := by
    rw [← wedge4_basis12]
    exact hL basis4_1 basis4_2
  have h13 : L bivector4_13 = R basis4_1 basis4_3 := by
    rw [← wedge4_basis13]
    exact hL basis4_1 basis4_3
  have h23 : L bivector4_23 = R basis4_2 basis4_3 := by
    rw [← wedge4_basis23]
    exact hL basis4_2 basis4_3
  have hf01 : alternatingPairFactor4 R bivector4_01 =
      R basis4_0 basis4_1 := by
    simp [alternatingPairFactor4, bivector4_01, basis4_0, basis4_1]
  have hf02 : alternatingPairFactor4 R bivector4_02 =
      R basis4_0 basis4_2 := by
    simp [alternatingPairFactor4, bivector4_02, basis4_0, basis4_2]
  have hf03 : alternatingPairFactor4 R bivector4_03 =
      R basis4_0 basis4_3 := by
    simp [alternatingPairFactor4, bivector4_03, basis4_0, basis4_3]
  have hf12 : alternatingPairFactor4 R bivector4_12 =
      R basis4_1 basis4_2 := by
    simp [alternatingPairFactor4, bivector4_12, basis4_1, basis4_2]
  have hf13 : alternatingPairFactor4 R bivector4_13 =
      R basis4_1 basis4_3 := by
    simp [alternatingPairFactor4, bivector4_13, basis4_1, basis4_3]
  have hf23 : alternatingPairFactor4 R bivector4_23 =
      R basis4_2 basis4_3 := by
    simp [alternatingPairFactor4, bivector4_23, basis4_2, basis4_3]
  rw [hf01, hf02, hf03, hf12, hf13, hf23]
  rw [h01, h02, h03, h12, h13, h23]


/-- Coordinate form of the universal property of Λ²(ℝ⁴):
every bilinear alternating pair relation factors uniquely through
the six-dimensional bivector coordinate space. -/
theorem alternatingPairFactor4_existsUnique
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W)
    (hzero : ∀ u, R u u = 0)
    (hskew : ∀ u v, R u v = -R v u) :
    ∃! L : Bivector4 →ₗ[ℝ] W,
      ∀ u v, L (wedge4 u v) = R u v := by
  refine ⟨alternatingPairFactor4 R, ?_, ?_⟩
  · intro u v
    exact alternatingPairFactor4_factors R hzero hskew u v
  · intro L hL
    exact alternatingPairFactor4_unique R L hL

end CRPCRD.SpatialClosure
