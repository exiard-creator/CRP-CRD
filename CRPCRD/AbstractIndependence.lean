import Mathlib
import CRPCRD.LinearIndependence

/-!
# From abstract pair independence to a nonzero coordinate minor

This module supplies the coordinate bridge needed by the
three-dimensional generation argument in Proposition 13.9.
-/

namespace CRPCRD.SpatialClosure


/-- The ordered two-element family (A, B). -/
def pairFamily3 (a b : Vec3) : Fin 2 → Vec3 := ![a, b]

/--
Mathlib's indexed linear-independence hypothesis implies the
coefficient criterion used by the coordinate bridge.
-/
theorem pairIndependent3_of_linearIndependent_pairFamily3
    (a b : Vec3)
    (hind : LinearIndependent ℝ (pairFamily3 a b)) :
    PairIndependent3 a b := by
  rw [Fintype.linearIndependent_iff] at hind
  intro x y h
  let g : Fin 2 → ℝ := ![x, y]
  have hsum :
      ∑ i : Fin 2, smul3 (g i) (pairFamily3 a b i) = 0 := by
    simpa [g, pairFamily3, Fin.sum_univ_succ] using h
  have hg := hind g hsum
  constructor
  · simpa [g] using congrFun hg 0
  · simpa [g] using congrFun hg 1

/--
If the first two vectors are coefficient-independent, at least one
of their three 2×2 coordinate minors is nonzero.
-/
theorem nonzero_coordinate_minor_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    HasNonzeroCoordinateMinor a b := by
  by_contra hnot
  have hminor0 :
      a 1 * b 2 - a 2 * b 1 = 0 ∧
      a 2 * b 0 - a 0 * b 2 = 0 ∧
      a 0 * b 1 - a 1 * b 0 = 0 := by
    simpa [HasNonzeroCoordinateMinor] using hnot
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
  rcases hcoord with ha0 | ha1 | ha2
  · let r : ℝ := b 0 / a 0
    have hb1 : b 1 = r * a 1 := by
      dsimp [r]
      have h01 := hminor0.2.2
      field_simp [ha0] at h01 ⊢
      nlinarith
    have hb2 : b 2 = r * a 2 := by
      dsimp [r]
      have h02 := hminor0.2.1
      field_simp [ha0] at h02 ⊢
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, r, ha0]
      · simp [smul3, hb1]
      · simp [smul3, hb2]
    have hrel : smul3 (-r) a + smul3 1 b = 0 := by
      ext i
      fin_cases i <;> simp [smul3, hvec] <;> ring
    have hcoeff := hind (-r) 1 hrel
    norm_num at hcoeff
  · let r : ℝ := b 1 / a 1
    have hb0 : b 0 = r * a 0 := by
      dsimp [r]
      have h01 := hminor0.2.2
      field_simp [ha1] at h01 ⊢
      nlinarith
    have hb2 : b 2 = r * a 2 := by
      dsimp [r]
      have h12 := hminor0.1
      field_simp [ha1] at h12 ⊢
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, hb0]
      · simp [smul3, r, ha1]
      · simp [smul3, hb2]
    have hrel : smul3 (-r) a + smul3 1 b = 0 := by
      ext i
      fin_cases i <;> simp [smul3, hvec] <;> ring
    have hcoeff := hind (-r) 1 hrel
    norm_num at hcoeff
  · let r : ℝ := b 2 / a 2
    have hb0 : b 0 = r * a 0 := by
      dsimp [r]
      have h20 := hminor0.2.1
      field_simp [ha2] at h20 ⊢
      nlinarith
    have hb1 : b 1 = r * a 1 := by
      dsimp [r]
      have h12 := hminor0.1
      field_simp [ha2] at h12 ⊢
      nlinarith
    have hvec : b = smul3 r a := by
      ext i
      fin_cases i
      · simp [smul3, hb0]
      · simp [smul3, hb1]
      · simp [smul3, r, ha2]
    have hrel : smul3 (-r) a + smul3 1 b = 0 := by
      ext i
      fin_cases i <;> simp [smul3, hvec] <;> ring
    have hcoeff := hind (-r) 1 hrel
    norm_num at hcoeff

/--
Proposition 13.9's pair-independence hypothesis yields the coordinate
nondegeneracy condition used by the cross-product results.
-/
theorem cross3_ne_zero_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    cross3 a b ≠ 0 :=
  cross3_ne_zero_of_nonzero_coordinate_minor a b
    (nonzero_coordinate_minor_of_pairIndependent3 a b hind)

/--
The indexed family (A, B, A × B) is linearly independent directly
from the abstract coefficient-independence hypothesis on A and B.
-/
theorem linearIndependent_tripleFamily3_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    LinearIndependent ℝ (tripleFamily3 a b (cross3 a b)) :=
  linearIndependent_tripleFamily3_of_nonzero_coordinate_minor a b
    (nonzero_coordinate_minor_of_pairIndependent3 a b hind)

/--
The span of (A, B, A × B) has dimension three under the abstract
pair-independence hypothesis, matching the algebraic conclusion
of Proposition 13.9 in the coordinate model.
-/
theorem finrank_span_tripleFamily3_of_pairIndependent3
    (a b : Vec3) (hind : PairIndependent3 a b) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (tripleFamily3 a b (cross3 a b)))) = 3 := by
  have hlin := linearIndependent_tripleFamily3_of_pairIndependent3 a b hind
  simpa [tripleFamily3] using (finrank_span_eq_card hlin)

/--
Proposition 13.9's full coordinate-model dimension conclusion from
Mathlib's standard linear-independence hypothesis on the input pair.
-/
theorem finrank_span_tripleFamily3_of_linearIndependent_pairFamily3
    (a b : Vec3)
    (hind : LinearIndependent ℝ (pairFamily3 a b)) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (tripleFamily3 a b (cross3 a b)))) = 3 :=
  finrank_span_tripleFamily3_of_pairIndependent3 a b
    (pairIndependent3_of_linearIndependent_pairFamily3 a b hind)

/--
Coordinate-model package of Proposition 13.9: for a linearly
independent input pair, the cross product is nonzero and orthogonal
to both inputs, and the generated triple spans a three-dimensional
space.
-/
theorem proposition13_9_coordinate_model
    (a b : Vec3)
    (hind : LinearIndependent ℝ (pairFamily3 a b)) :
    cross3 a b ≠ 0 ∧
    dot3 a (cross3 a b) = 0 ∧
    dot3 b (cross3 a b) = 0 ∧
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (tripleFamily3 a b (cross3 a b)))) = 3 := by
  refine ⟨cross3_ne_zero_of_pairIndependent3 a b
      (pairIndependent3_of_linearIndependent_pairFamily3 a b hind),
    dot3_left_cross_eq_zero a b,
    dot3_right_cross_eq_zero a b,
    finrank_span_tripleFamily3_of_linearIndependent_pairFamily3 a b hind⟩


end CRPCRD.SpatialClosure
