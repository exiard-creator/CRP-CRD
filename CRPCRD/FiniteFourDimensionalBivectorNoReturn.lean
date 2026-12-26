import Mathlib
import CRPCRD.FiniteFourDimensionalStabilizer
import CRPCRD.FiniteGeneralDimensionalStabilizer

/-!
# Four-dimensional bivector-to-vector nonexistence

This module realizes the n = 4 stabilizer argument on all six
coordinate bivector basis elements. The bivector coordinates are
formed from wedge products of pairs of vectors. For each coordinate
plane, the quarter-turn in that plane and the quarter-turn in its
orthogonal complementary plane fix the corresponding basis
bivector. Equivariance then forces the output vector to be fixed by
two rotations whose planes cover all four coordinates, hence to be
zero. Linearity gives the zero map.

The statement is for the explicit coordinate generator family; the
extension to arbitrary oriented Euclidean isometries is not asserted
here.
-/

namespace CRPCRD.SpatialClosure

def basis4_0 : Vec4 := ![1, 0, 0, 0]
def basis4_1 : Vec4 := ![0, 1, 0, 0]
def basis4_2 : Vec4 := ![0, 0, 1, 0]
def basis4_3 : Vec4 := ![0, 0, 0, 1]

/-- Coordinates of the exterior product u ∧ v in Λ²(ℝ⁴). -/
def wedge4 (u v : Vec4) : Bivector4 :=
  ![u 0 * v 1 - u 1 * v 0,
    u 0 * v 2 - u 2 * v 0,
    u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1,
    u 1 * v 3 - u 3 * v 1,
    u 2 * v 3 - u 3 * v 2]


/-- The coordinate exterior product is alternating. -/
theorem wedge4_self (u : Vec4) : wedge4 u u = 0 := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

theorem wedge4_swap (u v : Vec4) : wedge4 u v = -wedge4 v u := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

/-- The exterior product is additive in its first input. -/
theorem wedge4_add_left (u v w : Vec4) :
    wedge4 (u + v) w = wedge4 u w + wedge4 v w := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

/-- The exterior product is additive in its second input. -/
theorem wedge4_add_right (u v w : Vec4) :
    wedge4 u (v + w) = wedge4 u v + wedge4 u w := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

/-- The exterior product is homogeneous in its first input. -/
theorem wedge4_smul_left (a : ℝ) (u v : Vec4) :
    wedge4 (a • u) v = a • wedge4 u v := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

/-- The exterior product is homogeneous in its second input. -/
theorem wedge4_smul_right (a : ℝ) (u v : Vec4) :
    wedge4 u (a • v) = a • wedge4 u v := by
  ext i
  fin_cases i <;> simp [wedge4] <;> ring

def bivector4_01 : Bivector4 := ![1, 0, 0, 0, 0, 0]
def bivector4_02 : Bivector4 := ![0, 1, 0, 0, 0, 0]
def bivector4_03 : Bivector4 := ![0, 0, 1, 0, 0, 0]
def bivector4_12 : Bivector4 := ![0, 0, 0, 1, 0, 0]
def bivector4_13 : Bivector4 := ![0, 0, 0, 0, 1, 0]
def bivector4_23 : Bivector4 := ![0, 0, 0, 0, 0, 1]

def quarterTurn4_01 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨0, by decide⟩ : Fin 4) ⟨1, by decide⟩ v
def quarterTurn4_23 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨2, by decide⟩ : Fin 4) ⟨3, by decide⟩ v
def quarterTurn4_02 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨0, by decide⟩ : Fin 4) ⟨2, by decide⟩ v
def quarterTurn4_03 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨0, by decide⟩ : Fin 4) ⟨3, by decide⟩ v
def quarterTurn4_12 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩ v
def quarterTurn4_13 (v : Vec4) : Vec4 :=
  coordinatePlaneQuarterTurn (⟨1, by decide⟩ : Fin 4) ⟨3, by decide⟩ v

theorem wedge4_basis01 :
    wedge4 basis4_0 basis4_1 = bivector4_01 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_0, basis4_1, bivector4_01]

theorem wedge4_basis02 :
    wedge4 basis4_0 basis4_2 = bivector4_02 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_0, basis4_2, bivector4_02]

theorem wedge4_basis03 :
    wedge4 basis4_0 basis4_3 = bivector4_03 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_0, basis4_3, bivector4_03]

theorem wedge4_basis12 :
    wedge4 basis4_1 basis4_2 = bivector4_12 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_1, basis4_2, bivector4_12]

theorem wedge4_basis13 :
    wedge4 basis4_1 basis4_3 = bivector4_13 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_1, basis4_3, bivector4_13]

theorem wedge4_basis23 :
    wedge4 basis4_2 basis4_3 = bivector4_23 := by
  ext i
  fin_cases i <;> simp [wedge4, basis4_2, basis4_3, bivector4_23]

/-- The 01 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_01_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_01 u) (quarterTurn4_01 v) = dot4 u v := by
  simp [dot4, quarterTurn4_01, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_01_fourth_power (v : Vec4) :
    quarterTurn4_01 (quarterTurn4_01 (quarterTurn4_01 (quarterTurn4_01 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_01, coordinatePlaneQuarterTurn]

/-- The 02 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_02_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_02 u) (quarterTurn4_02 v) = dot4 u v := by
  simp [dot4, quarterTurn4_02, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_02_fourth_power (v : Vec4) :
    quarterTurn4_02 (quarterTurn4_02 (quarterTurn4_02 (quarterTurn4_02 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_02, coordinatePlaneQuarterTurn]

/-- The 03 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_03_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_03 u) (quarterTurn4_03 v) = dot4 u v := by
  simp [dot4, quarterTurn4_03, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_03_fourth_power (v : Vec4) :
    quarterTurn4_03 (quarterTurn4_03 (quarterTurn4_03 (quarterTurn4_03 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_03, coordinatePlaneQuarterTurn]

/-- The 12 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_12_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_12 u) (quarterTurn4_12 v) = dot4 u v := by
  simp [dot4, quarterTurn4_12, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_12_fourth_power (v : Vec4) :
    quarterTurn4_12 (quarterTurn4_12 (quarterTurn4_12 (quarterTurn4_12 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_12, coordinatePlaneQuarterTurn]

/-- The 13 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_13_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_13 u) (quarterTurn4_13 v) = dot4 u v := by
  simp [dot4, quarterTurn4_13, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_13_fourth_power (v : Vec4) :
    quarterTurn4_13 (quarterTurn4_13 (quarterTurn4_13 (quarterTurn4_13 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_13, coordinatePlaneQuarterTurn]

/-- The 23 coordinate-plane quarter-turn is an isometry. -/
theorem quarterTurn4_23_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn4_23 u) (quarterTurn4_23 v) = dot4 u v := by
  simp [dot4, quarterTurn4_23, coordinatePlaneQuarterTurn]
  ring

theorem quarterTurn4_23_fourth_power (v : Vec4) :
    quarterTurn4_23 (quarterTurn4_23 (quarterTurn4_23 (quarterTurn4_23 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn4_23, coordinatePlaneQuarterTurn]

/-- Each pair of complementary quarter-turns fixes the relevant
oriented coordinate bivector. -/
theorem quarterTurn4_01_fixes_bivector01 :
    wedge4 (quarterTurn4_01 basis4_0) (quarterTurn4_01 basis4_1) =
      wedge4 basis4_0 basis4_1 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_01, coordinatePlaneQuarterTurn,
    basis4_0, basis4_1] <;> ring

theorem quarterTurn4_23_fixes_bivector01 :
    wedge4 (quarterTurn4_23 basis4_0) (quarterTurn4_23 basis4_1) =
      wedge4 basis4_0 basis4_1 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_23, coordinatePlaneQuarterTurn,
    basis4_0, basis4_1] <;> ring

theorem quarterTurn4_02_fixes_bivector02 :
    wedge4 (quarterTurn4_02 basis4_0) (quarterTurn4_02 basis4_2) =
      wedge4 basis4_0 basis4_2 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_02,
    coordinatePlaneQuarterTurn, basis4_0, basis4_2] <;> ring

theorem quarterTurn4_13_fixes_bivector02 :
    wedge4 (quarterTurn4_13 basis4_0) (quarterTurn4_13 basis4_2) =
      wedge4 basis4_0 basis4_2 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_13,
    coordinatePlaneQuarterTurn, basis4_0, basis4_2] <;> ring

theorem quarterTurn4_03_fixes_bivector03 :
    wedge4 (quarterTurn4_03 basis4_0) (quarterTurn4_03 basis4_3) =
      wedge4 basis4_0 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_03,
    coordinatePlaneQuarterTurn, basis4_0, basis4_3] <;> ring

theorem quarterTurn4_12_fixes_bivector03 :
    wedge4 (quarterTurn4_12 basis4_0) (quarterTurn4_12 basis4_3) =
      wedge4 basis4_0 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_12,
    coordinatePlaneQuarterTurn, basis4_0, basis4_3] <;> ring

theorem quarterTurn4_12_fixes_bivector12 :
    wedge4 (quarterTurn4_12 basis4_1) (quarterTurn4_12 basis4_2) =
      wedge4 basis4_1 basis4_2 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_12,
    coordinatePlaneQuarterTurn, basis4_1, basis4_2] <;> ring

theorem quarterTurn4_03_fixes_bivector12 :
    wedge4 (quarterTurn4_03 basis4_1) (quarterTurn4_03 basis4_2) =
      wedge4 basis4_1 basis4_2 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_03,
    coordinatePlaneQuarterTurn, basis4_1, basis4_2] <;> ring

theorem quarterTurn4_13_fixes_bivector13 :
    wedge4 (quarterTurn4_13 basis4_1) (quarterTurn4_13 basis4_3) =
      wedge4 basis4_1 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_13,
    coordinatePlaneQuarterTurn, basis4_1, basis4_3] <;> ring

theorem quarterTurn4_02_fixes_bivector13 :
    wedge4 (quarterTurn4_02 basis4_1) (quarterTurn4_02 basis4_3) =
      wedge4 basis4_1 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_02,
    coordinatePlaneQuarterTurn, basis4_1, basis4_3] <;> ring

theorem quarterTurn4_23_fixes_bivector23 :
    wedge4 (quarterTurn4_23 basis4_2) (quarterTurn4_23 basis4_3) =
      wedge4 basis4_2 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_23, coordinatePlaneQuarterTurn,
    basis4_2, basis4_3] <;> ring

theorem quarterTurn4_01_fixes_bivector23 :
    wedge4 (quarterTurn4_01 basis4_2) (quarterTurn4_01 basis4_3) =
      wedge4 basis4_2 basis4_3 := by
  ext i
  fin_cases i <;> simp [wedge4, quarterTurn4_01, coordinatePlaneQuarterTurn,
    basis4_2, basis4_3] <;> ring

/-- If a linear map intertwines all six coordinate-plane rotations
on wedge-generated bivectors, it vanishes on each bivector basis
element. -/
theorem equivariant_bivector4_map_vanishes_on_basis
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h01 : ∀ u v, T (wedge4 (quarterTurn4_01 u) (quarterTurn4_01 v)) =
      quarterTurn4_01 (T (wedge4 u v)))
    (h02 : ∀ u v, T (wedge4 (quarterTurn4_02 u) (quarterTurn4_02 v)) =
      quarterTurn4_02 (T (wedge4 u v)))
    (h03 : ∀ u v, T (wedge4 (quarterTurn4_03 u) (quarterTurn4_03 v)) =
      quarterTurn4_03 (T (wedge4 u v)))
    (h12 : ∀ u v, T (wedge4 (quarterTurn4_12 u) (quarterTurn4_12 v)) =
      quarterTurn4_12 (T (wedge4 u v)))
    (h13 : ∀ u v, T (wedge4 (quarterTurn4_13 u) (quarterTurn4_13 v)) =
      quarterTurn4_13 (T (wedge4 u v)))
    (h23 : ∀ u v, T (wedge4 (quarterTurn4_23 u) (quarterTurn4_23 v)) =
      quarterTurn4_23 (T (wedge4 u v))) :
    T bivector4_01 = 0 ∧ T bivector4_02 = 0 ∧
    T bivector4_03 = 0 ∧ T bivector4_12 = 0 ∧
    T bivector4_13 = 0 ∧ T bivector4_23 = 0 := by
  have hz01 : quarterTurn4_01 (T bivector4_01) = T bivector4_01 := by
    have hh := h01 basis4_0 basis4_1
    rw [quarterTurn4_01_fixes_bivector01, wedge4_basis01] at hh
    exact hh.symm
  have hz23 : quarterTurn4_23 (T bivector4_01) = T bivector4_01 := by
    have hh := h23 basis4_0 basis4_1
    rw [quarterTurn4_23_fixes_bivector01, wedge4_basis01] at hh
    exact hh.symm
  have h01a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨1, by decide⟩ (by decide)
    (T bivector4_01) hz01
  have h23a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨2, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_01) hz23
  have hzero01 : T bivector4_01 = 0 := by
    funext i
    fin_cases i
    · exact h01a.1
    · exact h01a.2
    · exact h23a.1
    · exact h23a.2
  have hz02 : quarterTurn4_02 (T bivector4_02) = T bivector4_02 := by
    have hh := h02 basis4_0 basis4_2
    rw [quarterTurn4_02_fixes_bivector02, wedge4_basis02] at hh
    exact hh.symm
  have hz13 : quarterTurn4_13 (T bivector4_02) = T bivector4_02 := by
    have hh := h13 basis4_0 basis4_2
    rw [quarterTurn4_13_fixes_bivector02, wedge4_basis02] at hh
    exact hh.symm
  have h02a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨2, by decide⟩ (by decide)
    (T bivector4_02) hz02
  have h13a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨1, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_02) hz13
  have hzero02 : T bivector4_02 = 0 := by
    funext i
    fin_cases i
    · exact h02a.1
    · exact h13a.1
    · exact h02a.2
    · exact h13a.2
  have hz03 : quarterTurn4_03 (T bivector4_03) = T bivector4_03 := by
    have hh := h03 basis4_0 basis4_3
    rw [quarterTurn4_03_fixes_bivector03, wedge4_basis03] at hh
    exact hh.symm
  have hz12 : quarterTurn4_12 (T bivector4_03) = T bivector4_03 := by
    have hh := h12 basis4_0 basis4_3
    rw [quarterTurn4_12_fixes_bivector03, wedge4_basis03] at hh
    exact hh.symm
  have h03a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_03) hz03
  have h12a := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩ (by decide)
    (T bivector4_03) hz12
  have hzero03 : T bivector4_03 = 0 := by
    funext i
    fin_cases i
    · exact h03a.1
    · exact h12a.1
    · exact h12a.2
    · exact h03a.2
  have hz12b : quarterTurn4_12 (T bivector4_12) = T bivector4_12 := by
    have hh := h12 basis4_1 basis4_2
    rw [quarterTurn4_12_fixes_bivector12, wedge4_basis12] at hh
    exact hh.symm
  have hz03b : quarterTurn4_03 (T bivector4_12) = T bivector4_12 := by
    have hh := h03 basis4_1 basis4_2
    rw [quarterTurn4_03_fixes_bivector12, wedge4_basis12] at hh
    exact hh.symm
  have h12b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩ (by decide)
    (T bivector4_12) hz12b
  have h03b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_12) hz03b
  have hzero12 : T bivector4_12 = 0 := by
    funext i
    fin_cases i
    · exact h03b.1
    · exact h12b.1
    · exact h12b.2
    · exact h03b.2
  have hz13b : quarterTurn4_13 (T bivector4_13) = T bivector4_13 := by
    have hh := h13 basis4_1 basis4_3
    rw [quarterTurn4_13_fixes_bivector13, wedge4_basis13] at hh
    exact hh.symm
  have hz02b : quarterTurn4_02 (T bivector4_13) = T bivector4_13 := by
    have hh := h02 basis4_1 basis4_3
    rw [quarterTurn4_02_fixes_bivector13, wedge4_basis13] at hh
    exact hh.symm
  have h13b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨1, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_13) hz13b
  have h02b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨2, by decide⟩ (by decide)
    (T bivector4_13) hz02b
  have hzero13 : T bivector4_13 = 0 := by
    funext i
    fin_cases i
    · exact h02b.1
    · exact h13b.1
    · exact h02b.2
    · exact h13b.2
  have hz23b : quarterTurn4_23 (T bivector4_23) = T bivector4_23 := by
    have hh := h23 basis4_2 basis4_3
    rw [quarterTurn4_23_fixes_bivector23, wedge4_basis23] at hh
    exact hh.symm
  have hz01b : quarterTurn4_01 (T bivector4_23) = T bivector4_23 := by
    have hh := h01 basis4_2 basis4_3
    rw [quarterTurn4_01_fixes_bivector23, wedge4_basis23] at hh
    exact hh.symm
  have h23b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨2, by decide⟩ : Fin 4) ⟨3, by decide⟩ (by decide)
    (T bivector4_23) hz23b
  have h01b := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by decide⟩ : Fin 4) ⟨1, by decide⟩ (by decide)
    (T bivector4_23) hz01b
  have hzero23 : T bivector4_23 = 0 := by
    funext i
    fin_cases i
    · exact h01b.1
    · exact h01b.2
    · exact h23b.1
    · exact h23b.2
  exact ⟨hzero01, hzero02, hzero03, hzero12, hzero13, hzero23⟩

/-- The six coordinate wedge bivectors span Λ²(ℝ⁴), so the
equivariant linear map vanishes identically. -/
theorem equivariant_bivector4_map_eq_zero
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h01 : ∀ u v, T (wedge4 (quarterTurn4_01 u) (quarterTurn4_01 v)) =
      quarterTurn4_01 (T (wedge4 u v)))
    (h02 : ∀ u v, T (wedge4 (quarterTurn4_02 u) (quarterTurn4_02 v)) =
      quarterTurn4_02 (T (wedge4 u v)))
    (h03 : ∀ u v, T (wedge4 (quarterTurn4_03 u) (quarterTurn4_03 v)) =
      quarterTurn4_03 (T (wedge4 u v)))
    (h12 : ∀ u v, T (wedge4 (quarterTurn4_12 u) (quarterTurn4_12 v)) =
      quarterTurn4_12 (T (wedge4 u v)))
    (h13 : ∀ u v, T (wedge4 (quarterTurn4_13 u) (quarterTurn4_13 v)) =
      quarterTurn4_13 (T (wedge4 u v)))
    (h23 : ∀ u v, T (wedge4 (quarterTurn4_23 u) (quarterTurn4_23 v)) =
      quarterTurn4_23 (T (wedge4 u v))) :
    T = 0 := by
  obtain ⟨h01b, h02b, h03b, h12b, h13b, h23b⟩ :=
    equivariant_bivector4_map_vanishes_on_basis T h01 h02 h03 h12 h13 h23
  apply LinearMap.ext
  intro b
  have hb : b =
      b 0 • bivector4_01 + b 1 • bivector4_02 +
      b 2 • bivector4_03 + b 3 • bivector4_12 +
      b 4 • bivector4_13 + b 5 • bivector4_23 := by
    ext i
    fin_cases i <;> simp [bivector4_01, bivector4_02, bivector4_03,
      bivector4_12, bivector4_13, bivector4_23]
  rw [hb]
  simp [h01b, h02b, h03b, h12b, h13b, h23b]


/-! UNVERIFIED: this finite-coordinate corollary is pending Muse validation. -/

/-- The bilinear alternating return map obtained from a linear map on
the six-coordinate bivector model vanishes if it is equivariant under
the six coordinate-plane quarter-turns. The equivariance assumptions
are only for the six explicitly listed coordinate-plane rotations;
this theorem makes no claim about arbitrary rotations. -/
theorem coordinate_equivariant_alternating_bilinear_return_eq_zero
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h01 : ∀ u v, T (wedge4 (quarterTurn4_01 u) (quarterTurn4_01 v)) =
      quarterTurn4_01 (T (wedge4 u v)))
    (h02 : ∀ u v, T (wedge4 (quarterTurn4_02 u) (quarterTurn4_02 v)) =
      quarterTurn4_02 (T (wedge4 u v)))
    (h03 : ∀ u v, T (wedge4 (quarterTurn4_03 u) (quarterTurn4_03 v)) =
      quarterTurn4_03 (T (wedge4 u v)))
    (h12 : ∀ u v, T (wedge4 (quarterTurn4_12 u) (quarterTurn4_12 v)) =
      quarterTurn4_12 (T (wedge4 u v)))
    (h13 : ∀ u v, T (wedge4 (quarterTurn4_13 u) (quarterTurn4_13 v)) =
      quarterTurn4_13 (T (wedge4 u v)))
    (h23 : ∀ u v, T (wedge4 (quarterTurn4_23 u) (quarterTurn4_23 v)) =
      quarterTurn4_23 (T (wedge4 u v))) :
    (fun u v => T (wedge4 u v)) = 0 := by
  have hT : T = 0 :=
    equivariant_bivector4_map_eq_zero T h01 h02 h03 h12 h13 h23
  funext u
  funext v
  simp [hT]

end CRPCRD.SpatialClosure
