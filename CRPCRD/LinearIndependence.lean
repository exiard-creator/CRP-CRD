import Mathlib
import CRPCRD.ThirdDirection

/-!
# Coefficient independence of the generated triple

This file formalizes the coefficient criterion for linear independence
of A, B, and A × B under the explicit nonzero-coordinate-minor
hypothesis. It is the algebraic independence step behind the
three-dimensional span conclusion in Proposition 13.9.

The predicates below spell out linear independence by its defining
coefficient condition for two- and three-element families. The
Submodule.finrank conclusion is kept separate.
-/

namespace CRPCRD.SpatialClosure

/-- Linearity of the coordinate inner product in its second argument. -/
theorem dot3_add_right (a b c : Vec3) :
    dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp [dot3]
  ring

/-- Scalar linearity of the coordinate inner product in its second argument. -/
theorem dot3_smul3_right (a : Vec3) (r : ℝ) (b : Vec3) :
    dot3 a (smul3 r b) = r * dot3 a b := by
  simp [dot3, smul3]
  ring

/-- The coefficient criterion for independence of a pair of vectors. -/
def PairIndependent3 (a b : Vec3) : Prop :=
  ∀ x y : ℝ, smul3 x a + smul3 y b = 0 → x = 0 ∧ y = 0

/-- The coefficient criterion for independence of a triple of vectors. -/
def TripleIndependent3 (a b c : Vec3) : Prop :=
  ∀ x y z : ℝ,
    smul3 x a + smul3 y b + smul3 z c = 0 →
      x = 0 ∧ y = 0 ∧ z = 0

/--
A nonzero 2×2 determinant forces both coefficients in a two-equation
homogeneous system to vanish.
-/
theorem coefficients_zero_of_det_ne_zero
    (x y p q r s : ℝ)
    (h₁ : x * p + y * q = 0)
    (h₂ : x * r + y * s = 0)
    (hdet : p * s - r * q ≠ 0) :
    x = 0 ∧ y = 0 := by
  have hp : s * (x * p + y * q) = 0 := by rw [h₁]; ring
  have hq : q * (x * r + y * s) = 0 := by rw [h₂]; ring
  have hx : x * (p * s - r * q) = 0 := by nlinarith [hp, hq]
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact h
    · exact (hdet h).elim
  have hyq : y * q = 0 := by rw [hx0] at h₁; nlinarith
  have hys : y * s = 0 := by rw [hx0] at h₂; nlinarith
  have hy0 : y = 0 := by
    by_contra hy
    have hq0 : q = 0 := (mul_eq_zero.mp hyq).resolve_left hy
    have hs0 : s = 0 := (mul_eq_zero.mp hys).resolve_left hy
    exact hdet (by simp [hq0, hs0])
  exact ⟨hx0, hy0⟩

/--
A nonzero coordinate minor gives the coefficient criterion for
linear independence of the two input vectors.
-/
theorem pairIndependent3_of_nonzero_coordinate_minor
    (a b : Vec3) (hminor : HasNonzeroCoordinateMinor a b) :
    PairIndependent3 a b := by
  intro x y h
  have h₀ : x * a 0 + y * b 0 = 0 := by
    have := congrFun h 0
    simpa [smul3] using this
  have h₁ : x * a 1 + y * b 1 = 0 := by
    have := congrFun h 1
    simpa [smul3] using this
  have h₂ : x * a 2 + y * b 2 = 0 := by
    have := congrFun h 2
    simpa [smul3] using this
  rcases hminor with hminor | hminor | hminor
  · exact coefficients_zero_of_det_ne_zero x y
      (a 1) (b 1) (a 2) (b 2) h₁ h₂ hminor
  · exact coefficients_zero_of_det_ne_zero x y
      (a 2) (b 2) (a 0) (b 0) h₂ h₀ hminor
  · exact coefficients_zero_of_det_ne_zero x y
      (a 0) (b 0) (a 1) (b 1) h₀ h₁ hminor

/--
The generated cross product completes the input pair to a
coefficient-independent triple.
-/
theorem tripleIndependent3_cross3
    (a b : Vec3) (hminor : HasNonzeroCoordinateMinor a b) :
    TripleIndependent3 a b (cross3 a b) := by
  intro x y z h
  have hc_ne : cross3 a b ≠ 0 :=
    cross3_ne_zero_of_nonzero_coordinate_minor a b hminor
  have hc_pos : 0 < dot3 (cross3 a b) (cross3 a b) :=
    dot3_self_pos_of_ne_zero (cross3 a b) hc_ne
  have hca : dot3 (cross3 a b) a = 0 := by
    rw [dot3_symm]
    exact dot3_left_cross_eq_zero a b
  have hcb : dot3 (cross3 a b) b = 0 := by
    rw [dot3_symm]
    exact dot3_right_cross_eq_zero a b
  have hdot :
      x * dot3 (cross3 a b) a +
      y * dot3 (cross3 a b) b +
      z * dot3 (cross3 a b) (cross3 a b) = 0 := by
    have h' := congrArg (fun v => dot3 (cross3 a b) v) h
    change dot3 (cross3 a b)
      (smul3 x a + smul3 y b + smul3 z (cross3 a b)) =
      dot3 (cross3 a b) 0 at h'
    rw [dot3_add_right, dot3_add_right,
      dot3_smul3_right, dot3_smul3_right, dot3_smul3_right] at h'
    simpa [dot3] using h'
  have hzprod :
      z * dot3 (cross3 a b) (cross3 a b) = 0 := by
    simpa [hca, hcb] using hdot
  have hz : z = 0 := by
    rcases mul_eq_zero.mp hzprod with hz | hnorm
    · exact hz
    · exfalso
      exact (ne_of_gt hc_pos) hnorm
  have hab : smul3 x a + smul3 y b = 0 := by
    simpa [smul3, hz] using h
  have hpair := pairIndependent3_of_nonzero_coordinate_minor a b hminor x y hab
  exact ⟨hpair.1, hpair.2, hz⟩


/-- The ordered family consisting of the two inputs and their cross product. -/
def tripleFamily3 (a b c : Vec3) : Fin 3 → Vec3 := ![a, b, c]

/--
The indexed family (A, B, A × B) is linearly independent in the
Mathlib sense, assuming a nonzero coordinate minor for A and B.
-/
theorem linearIndependent_tripleFamily3_of_nonzero_coordinate_minor
    (a b : Vec3) (hminor : HasNonzeroCoordinateMinor a b) :
    LinearIndependent ℝ (tripleFamily3 a b (cross3 a b)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  have hvec :
      smul3 (g 0) a + smul3 (g 1) b +
        smul3 (g 2) (cross3 a b) = 0 := by
    simpa [tripleFamily3, Fin.sum_univ_succ, smul3, add_assoc] using hsum
  have hcoeff :=
    tripleIndependent3_cross3 a b hminor (g 0) (g 1) (g 2) hvec
  fin_cases i
  · exact hcoeff.1
  · exact hcoeff.2.1
  · exact hcoeff.2.2

/--
The span of the indexed family (A, B, A × B) has dimension three.
This is the finite-dimensional span conclusion corresponding to
Proposition 13.9, under the explicit coordinate-minor hypothesis.
-/
theorem finrank_span_tripleFamily3_of_nonzero_coordinate_minor
    (a b : Vec3) (hminor : HasNonzeroCoordinateMinor a b) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (tripleFamily3 a b (cross3 a b)))) = 3 := by
  have hlin :=
    linearIndependent_tripleFamily3_of_nonzero_coordinate_minor a b hminor
  simpa [tripleFamily3] using
    (finrank_span_eq_card hlin)

end CRPCRD.SpatialClosure
