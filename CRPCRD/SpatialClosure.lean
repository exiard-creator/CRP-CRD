import Mathlib

/-!
# Three-dimensional closure: degree criterion

This file formalizes the degree-counting part of Theorem 13.7 in
"CRP/CRD Three-Dimensional Closure".

For two one-forms, the wedge product has degree 2. In dimension n,
the Hodge star sends a 2-form to a form of degree n - 2.
The output has degree 1 exactly when n = 3 (for n >= 2).

This is only the degree criterion. It does not prove that physical
space has dimension 3, nor does it establish the existence of a metric
or orientation from CRP/CRD.
-/

namespace CRPCRD.SpatialClosure

/-- Degree of the Hodge dual of a 2-form in dimension n. -/
def hodgeDegreeOfTwoForm (n : ℕ) : ℕ := n - 2

/--
The Hodge dual of a 2-form has degree 1 exactly in dimension 3,
assuming the dimension is at least 2.
-/
theorem sameTypeHodgeClosure_iff_threeDimensions
    (n : ℕ) (hn : 2 ≤ n) :
    hodgeDegreeOfTwoForm n = 1 ↔ n = 3 := by
  unfold hodgeDegreeOfTwoForm
  omega

/-- The forward direction of the same-type degree criterion. -/
theorem sameTypeHodgeClosure_dimension
    (n : ℕ) (hn : 2 ≤ n)
    (h : hodgeDegreeOfTwoForm n = 1) :
    n = 3 :=
  (sameTypeHodgeClosure_iff_threeDimensions n hn).mp h

/-- In dimension 3, the Hodge dual of a 2-form has degree 1. -/
theorem threeDimensions_give_sameTypeHodgeClosure :
    hodgeDegreeOfTwoForm 3 = 1 := by
  norm_num [hodgeDegreeOfTwoForm]

end CRPCRD.SpatialClosure
