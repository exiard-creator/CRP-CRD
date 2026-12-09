import Mathlib
import CRPCRD.LinearIndependence

/-!
# From abstract pair independence to a nonzero coordinate minor

This module supplies the missing coordinate bridge needed by the
three-dimensional generation argument in Proposition 13.9.
The proof is stated for the coefficient-based pair-independence
predicate already used by the project.
-/

namespace CRPCRD.SpatialClosure

/--
If the first two vectors are coefficient-independent, at least one
of their three 2×2 coordinate minors is nonzero.
-/
theorem nonzero_coordinate_minor_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    HasNonzeroCoordinateMinor a b := by
  have ha : a ≠ 0 := by
    intro hzero
    have hrel : smul3 1 a + smul3 0 b = 0 := by
      simp [hzero, smul3]
    have hcoeff := hind 1 0 hrel
    norm_num at hcoeff
  have hcoord : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply ha
    ext i
    fin_cases i <;> simp [h]
  have hminor0 :
      a 1 * b 2 - a 2 * b 1 = 0 ∧
      a 2 * b 0 - a 0 * b 2 = 0 ∧
      a 0 * b 1 - a 1 * b 0 = 0 := by
    by_contra h
    push_neg at h
    exact h (by
      change (a 1 * b 2 - a 2 * b 1 ≠ 0) ∨
        (a 2 * b 0 - a 0 * b 2 ≠ 0) ∨
        (a 0 * b 1 - a 1 * b 0 ≠ 0)
      exact Or.inl h.1)
  rcases hcoord with ha0 | ha1 | ha2
  · right
    right
    intro hzero
    have h01 := hminor0.2.2
    have h02 := hminor0.2.1
    let r : ℝ := b 0 / a 0
    have hb1 : b 1 = r * a 1 := by
      dsimp [r]
      field_simp [ha0]
      nlinarith
    have hb2 : b 2 = r * a 2 := by
      dsimp [r]
      field_simp [ha0]
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, r]
      · simp [smul3, hb1]
      · simp [smul3, hb2]
    apply hzero
    exact hzero
  · right
    left
    intro hzero
    have h01 := hminor0.2.2
    have h12 := hminor0.1
    let r : ℝ := b 1 / a 1
    have hb0 : b 0 = r * a 0 := by
      dsimp [r]
      field_simp [ha1]
      nlinarith
    have hb2 : b 2 = r * a 2 := by
      dsimp [r]
      field_simp [ha1]
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, hb0]
      · simp [smul3, r]
      · simp [smul3, hb2]
    apply hzero
    exact hzero
  · left
    intro hzero
    have h12 := hminor0.1
    have h20 := hminor0.2.1
    let r : ℝ := b 2 / a 2
    have hb0 : b 0 = r * a 0 := by
      dsimp [r]
      field_simp [ha2]
      nlinarith
    have hb1 : b 1 = r * a 1 := by
      dsimp [r]
      field_simp [ha2]
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, hb0]
      · simp [smul3, hb1]
      · simp [smul3, r]
    apply hzero
    exact hzero

/--
Proposition 13.9's pair-independence hypothesis now yields the
coordinate nondegeneracy condition used by the cross-product results.
-/
theorem cross3_ne_zero_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    cross3 a b ≠ 0 :=
  cross3_ne_zero_of_nonzero_coordinate_minor a b
    (nonzero_coordinate_minor_of_pairIndependent3 a b hind)

end CRPCRD.SpatialClosure
