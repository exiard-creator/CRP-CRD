import Mathlib

/-!
# General degree bookkeeping for Hodge complement

The Hodge star sends a k-form in n dimensions to degree n-k.
This module proves the corresponding degree arithmetic for arbitrary
natural dimensions and degrees. It does not construct a metric,
orientation, exterior algebra, or Hodge-star operator.
-/

namespace CRPCRD.SpatialClosure

/-- Degree assigned to the Hodge complement of a k-form in n dimensions. -/
def generalHodgeComplementDegree (n k : ℕ) : ℕ := n - k

/-- Applying degree complement twice returns the original degree,
provided the original degree does not exceed the dimension. -/
theorem generalHodgeComplementDegree_involution
    (n k : ℕ) (hk : k ≤ n) :
    generalHodgeComplementDegree n
      (generalHodgeComplementDegree n k) = k := by
  simp [generalHodgeComplementDegree]
  omega

/-- A k-form and its Hodge complement have the same degree exactly
when the ambient dimension is twice k. -/
theorem generalHodgeComplement_same_degree_iff
    (n k : ℕ) (hk : k ≤ n) :
    generalHodgeComplementDegree n k = k ↔ n = 2 * k := by
  simp [generalHodgeComplementDegree]
  omega

/-- For a two-form, one-form output is equivalent to dimension three
when the dimension is at least two. -/
theorem generalHodge_two_form_output_one_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    generalHodgeComplementDegree n 2 = 1 ↔ n = 3 := by
  simp [generalHodgeComplementDegree]
  omega

/-- The wedge of two one-forms has degree two; requiring its Hodge
output to be a one-form forces dimension three. -/
theorem wedge_two_one_forms_hodge_closure
    (n : ℕ) (hn : 2 ≤ n) :
    generalHodgeComplementDegree n (1 + 1) = 1 ↔ n = 3 := by
  simpa using generalHodge_two_form_output_one_iff_three n hn

/-- In dimension seven, the Hodge complement of a two-form has
degree five, so it cannot be a one-form. -/
theorem generalHodge_two_form_seven_dimensional :
    generalHodgeComplementDegree 7 2 = 5 ∧
      generalHodgeComplementDegree 7 2 ≠ 1 := by
  norm_num [generalHodgeComplementDegree]

end CRPCRD.SpatialClosure
