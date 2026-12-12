import Mathlib

/-!
# Finite pinhole-stereo disparity

Coordinate formalization of equations (155)–(157) and
Proposition 14.1 in "Complementary Relational Dynamics and
Three-Dimensional Closure".

The result is purely geometric: it records the disparity convention
and its sign under exchange of the two viewpoints. It does not
formalize image matching, calibration uncertainty, or a physical
depth estimator.
-/

namespace CRPCRD

noncomputable section

/-- Left image coordinate for a rectified pinhole stereo pair. -/
def stereoLeftCoordinate (f X Z : ℝ) : ℝ :=
  f * X / Z

/-- Right image coordinate for a rectified pinhole stereo pair
with positive baseline B. -/
def stereoRightCoordinate (f B X Z : ℝ) : ℝ :=
  f * (X - B) / Z

/-- Disparity under the convention d = xL - xR. -/
def stereoDisparity (f B X Z : ℝ) : ℝ :=
  stereoLeftCoordinate f X Z -
    stereoRightCoordinate f B X Z

/-- Exchanging viewpoints reverses the signed disparity. -/
def stereoDisparityAfterExchange (f B X Z : ℝ) : ℝ :=
  stereoRightCoordinate f B X Z -
    stereoLeftCoordinate f X Z

/-- The pinhole disparity is exactly fB/Z. -/
theorem stereoDisparity_eq_fB_div_Z
    (f B X Z : ℝ) (hZ : Z ≠ 0) :
    stereoDisparity f B X Z = f * B / Z := by
  unfold stereoDisparity stereoLeftCoordinate stereoRightCoordinate
  field_simp
  <;> ring


/-- Rectified disparity is independent of the horizontal scene
coordinate X; X shifts both image coordinates equally. -/
theorem stereoDisparity_independent_X
    (f B X Y Z : ℝ) (hZ : Z ≠ 0) :
    stereoDisparity f B X Z =
      stereoDisparity f B Y Z := by
  rw [stereoDisparity_eq_fB_div_Z f B X Z hZ,
    stereoDisparity_eq_fB_div_Z f B Y Z hZ]

/-- Scaling baseline and depth by the same nonzero factor leaves
rectified disparity unchanged. -/
theorem stereoDisparity_scale_baseline_depth
    (f B X Z scale : ℝ) (hZ : Z ≠ 0) (hscale : scale ≠ 0) :
    stereoDisparity f (scale * B) X (scale * Z) =
      stereoDisparity f B X Z := by
  have hscaleZ : scale * Z ≠ 0 := mul_ne_zero hscale hZ
  rw [stereoDisparity_eq_fB_div_Z f (scale * B) X (scale * Z) hscaleZ,
    stereoDisparity_eq_fB_div_Z f B X Z hZ]
  field_simp [hZ, hscale]
  <;> ring


/-- The exchanged-view disparity is the negative of the original. -/
theorem stereoDisparityAfterExchange_eq_neg
    (f B X Z : ℝ) :
    stereoDisparityAfterExchange f B X Z =
      -stereoDisparity f B X Z := by
  unfold stereoDisparityAfterExchange stereoDisparity
  ring


/-- At finite nonzero depth, zero disparity is equivalent to a
degenerate zero focal-length/baseline product. -/
theorem stereoDisparity_eq_zero_iff_fB_eq_zero
    (f B X Z : ℝ) (hZ : Z ≠ 0) :
    stereoDisparity f B X Z = 0 ↔ f * B = 0 := by
  rw [stereoDisparity_eq_fB_div_Z f B X Z hZ]
  constructor
  · intro h
    simpa [hZ] using h
  · intro h
    simp [h]

/-- With positive focal length and baseline, a finite nonzero depth
cannot produce zero disparity. -/
theorem stereoDisparity_ne_zero
    (f B X Z : ℝ)
    (hf : 0 < f) (hB : 0 < B) (hZ : Z ≠ 0) :
    stereoDisparity f B X Z ≠ 0 := by
  intro hzero
  have hfb := (stereoDisparity_eq_zero_iff_fB_eq_zero
    f B X Z hZ).1 hzero
  exact (mul_ne_zero (ne_of_gt hf) (ne_of_gt hB)) hfb


/-- Under positive focal length, baseline, and depth, disparity is
strictly positive in the chosen left-minus-right convention. -/
theorem stereoDisparity_pos
    (f B X Z : ℝ)
    (hf : 0 < f) (hB : 0 < B) (hZ : 0 < Z) :
    0 < stereoDisparity f B X Z := by
  rw [stereoDisparity_eq_fB_div_Z f B X Z (ne_of_gt hZ)]
  exact div_pos (mul_pos hf hB) hZ

/-- Nonzero disparity reconstructs depth by the inverse formula
Z = fB/d. -/
theorem stereoDepth_reconstruction
    (f B X Z : ℝ)
    (hZ : Z ≠ 0) (hdisparity : stereoDisparity f B X Z ≠ 0) :
    Z = f * B / stereoDisparity f B X Z := by
  have hformula :=
    stereoDisparity_eq_fB_div_Z f B X Z hZ
  have hfb : f * B ≠ 0 := by
    intro hzero
    apply hdisparity
    rw [hformula, hzero]
    simp
  rw [hformula]
  field_simp [hZ, hfb]
  <;> ring

/-- The magnitude of disparity is unchanged by viewpoint exchange. -/
theorem stereoDisparityAfterExchange_abs
    (f B X Z : ℝ) :
    |stereoDisparityAfterExchange f B X Z| =
      |stereoDisparity f B X Z| := by
  rw [stereoDisparityAfterExchange_eq_neg]
  exact abs_neg _

/-- Swapping viewpoints twice restores the original disparity. -/
theorem stereoDisparity_doubleExchange
    (f B X Z : ℝ) :
    -stereoDisparityAfterExchange f B X Z =
      stereoDisparity f B X Z := by
  rw [stereoDisparityAfterExchange_eq_neg]
  ring

end

end CRPCRD
