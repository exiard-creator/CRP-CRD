import Mathlib
import CRPCRD.CrossProduct

/-!
# Nondegenerate and degenerate cross-product generation

Coordinate-level formalization of the algebraic parts of
Propositions 13.9 and 13.10 in "CRP/CRD Three-Dimensional Closure".

The nondegeneracy hypothesis below is stated as an explicit nonzero
2x2 coordinate minor. This is a directly checkable coordinate condition.
Its equivalence to abstract linear independence of the pair is not
claimed in this file.
-/

namespace CRPCRD.SpatialClosure

/--
At least one 2x2 coordinate minor of the two input vectors is nonzero.
For vectors in R^3 this is the explicit coordinate nondegeneracy
condition used here.
-/
def HasNonzeroCoordinateMinor (a b : Vec3) : Prop :=
  (a 1 * b 2 - a 2 * b 1 ≠ 0) ∨
  (a 2 * b 0 - a 0 * b 2 ≠ 0) ∨
  (a 0 * b 1 - a 1 * b 0 ≠ 0)

/-- A nonzero coordinate minor forces the cross product to be nonzero. -/
theorem cross3_ne_zero_of_nonzero_coordinate_minor
    (a b : Vec3) (h : HasNonzeroCoordinateMinor a b) :
    cross3 a b ≠ 0 := by
  intro hc
  rcases h with h | h | h
  · have hz := congrFun hc 0
    exact h (by simpa [cross3] using hz)
  · have hz := congrFun hc 1
    exact h (by simpa [cross3] using hz)
  · have hz := congrFun hc 2
    exact h (by simpa [cross3] using hz)

/--
The explicit nonzero-minor condition is equivalent to nonvanishing of
the coordinate cross product.
-/
theorem cross3_ne_zero_iff_nonzero_coordinate_minor
    (a b : Vec3) :
    cross3 a b ≠ 0 ↔ HasNonzeroCoordinateMinor a b := by
  constructor
  · intro h
    by_contra hminor
    change ¬ ((a 1 * b 2 - a 2 * b 1 ≠ 0) ∨
      (a 2 * b 0 - a 0 * b 2 ≠ 0) ∨
      (a 0 * b 1 - a 1 * b 0 ≠ 0)) at hminor
    push_neg at hminor
    rcases hminor with ⟨h12, h20, h01⟩
    apply h
    ext i
    fin_cases i
    · simpa [cross3] using h12
    · simpa [cross3] using h20
    · simpa [cross3] using h01
  · exact cross3_ne_zero_of_nonzero_coordinate_minor a b

/--
The coordinate nondegeneracy condition generates a nonzero third
direction, orthogonal to both inputs.
-/
theorem nondegenerate_third_direction
    (a b : Vec3) (h : HasNonzeroCoordinateMinor a b) :
    cross3 a b ≠ 0 ∧
    dot3 a (cross3 a b) = 0 ∧
    dot3 b (cross3 a b) = 0 := by
  exact ⟨cross3_ne_zero_of_nonzero_coordinate_minor a b h,
    dot3_left_cross_eq_zero a b,
    dot3_right_cross_eq_zero a b⟩

/-- A zero first input produces a zero cross product. -/
theorem cross3_eq_zero_of_left_zero
    (b : Vec3) : cross3 0 b = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

/-- A zero second input produces a zero cross product. -/
theorem cross3_eq_zero_of_right_zero
    (a : Vec3) : cross3 a 0 = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

/-- A scalar-multiple pair produces a zero cross product. -/
theorem cross3_eq_zero_of_right_smul
    (a : Vec3) (r : ℝ) :
    cross3 a (smul3 r a) = 0 := by
  ext i
  fin_cases i <;> simp [cross3, smul3] <;> ring

/--
Coordinate form of the degeneracy conclusion in Proposition 13.10:
a zero input or a scalar-multiple pair generates no nonzero cross
product direction.
-/
theorem degenerate_inputs_no_third_direction
    (a b : Vec3)
    (h : a = 0 ∨ b = 0 ∨ ∃ r : ℝ, b = smul3 r a) :
    cross3 a b = 0 := by
  rcases h with ha | hb | ⟨r, hr⟩
  · subst a
    exact cross3_eq_zero_of_left_zero b
  · subst b
    exact cross3_eq_zero_of_right_zero a
  · rw [hr]
    exact cross3_eq_zero_of_right_smul a r

end CRPCRD.SpatialClosure
