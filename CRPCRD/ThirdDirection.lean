import Mathlib
import CRPCRD.NondegenerateGeneration

/-!
# The generated direction is outside the input span

This file formalizes the geometric argument stated in the proof of
Proposition 13.9: a nonzero cross product is orthogonal to both inputs,
so it cannot be a linear combination of them.

The result is stated using an explicit two-generator span predicate.
It does not yet package the result as a finrank theorem for the
Submodule.span; that final dimension statement remains a separate
formalization obligation.
-/

namespace CRPCRD.SpatialClosure

/-- Explicit membership in the real linear span of two vectors. -/
def InSpan2 (a b v : Vec3) : Prop :=
  ∃ x y : ℝ, v = smul3 x a + smul3 y b

/-- The coordinate dot product is symmetric. -/
theorem dot3_symm (a b : Vec3) : dot3 a b = dot3 b a := by
  simp [dot3]
  ring

/-- A nonzero coordinate vector has strictly positive squared norm. -/
theorem dot3_self_pos_of_ne_zero (v : Vec3) (hv : v ≠ 0) :
    0 < dot3 v v := by
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    funext i
    fin_cases i <;> simp [h]
  unfold dot3
  rcases hcoord with h0 | h1 | h2
  · nlinarith [sq_nonneg (v 1), sq_nonneg (v 2),
      mul_self_pos.mpr h0]
  · nlinarith [sq_nonneg (v 0), sq_nonneg (v 2),
      mul_self_pos.mpr h1]
  · nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
      mul_self_pos.mpr h2]

/-- Dotting a cross product with a linear combination of its inputs gives zero. -/
theorem dot3_cross_with_input_span_eq_zero (a b : Vec3) (x y : ℝ) :
    dot3 (cross3 a b) (smul3 x a + smul3 y b) = 0 := by
  simp [dot3, smul3, cross3]
  ring

/--
For a nonzero cross product, the generated vector is not in the
linear span of the two inputs.
-/
theorem cross3_not_mem_span2
    (a b : Vec3) (hminor : HasNonzeroCoordinateMinor a b) :
    ¬ InSpan2 a b (cross3 a b) := by
  intro hspan
  rcases hspan with ⟨x, y, hxy⟩
  have hzero :
      dot3 (cross3 a b) (cross3 a b) = 0 := by
    rw [hxy, dot3_symm]
    exact dot3_cross_with_input_span_eq_zero a b x y
  have hpos :
      0 < dot3 (cross3 a b) (cross3 a b) :=
    dot3_self_pos_of_ne_zero (cross3 a b)
      (cross3_ne_zero_of_nonzero_coordinate_minor a b hminor)
  linarith

end CRPCRD.SpatialClosure
