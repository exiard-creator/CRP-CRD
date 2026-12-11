import Mathlib

/-!
# Degree constraint for minimal Hodge return

The Hodge star sends a k-form in dimension n to an (n-k)-form.
For a two-form input to return as a one-form using only the metric,
orientation, wedge product, and Hodge star, the degrees must satisfy
n - 2 = 1. Under n ≥ 2 this is equivalent to n = 3. In dimension
seven the Hodge output has degree five, so the exceptional
seven-dimensional vector cross product requires additional structure
beyond this minimal Hodge construction.
-/

namespace CRPCRD.SpatialClosure

/-- Form degree after applying the Hodge star in dimension n. -/
def hodgeComplementDegree (n k : ℕ) : ℕ := n - k

/-- Degree bookkeeping for the Hodge star on two-forms. -/
theorem hodge_two_form_degree (n : ℕ) :
    hodgeComplementDegree n 2 = n - 2 := rfl

/-- For dimensions at least two, a Hodge dual of a two-form has
one-form degree exactly in dimension three. -/
theorem hodge_two_form_same_type_iff_three_dimensional
    (n : ℕ) (hn : 2 ≤ n) :
    hodgeComplementDegree n 2 = 1 ↔ n = 3 := by
  simp [hodgeComplementDegree]
  omega

/-- In dimension three, Hodge duality returns a two-form as a
one-form. -/
theorem hodge_two_form_degree_three :
    hodgeComplementDegree 3 2 = 1 := by
  norm_num [hodgeComplementDegree]

/-- In dimension seven, Hodge duality sends a two-form to a
five-form, not a one-form. -/
theorem hodge_two_form_degree_seven :
    hodgeComplementDegree 7 2 = 5 := by
  norm_num [hodgeComplementDegree]

theorem hodge_two_form_degree_seven_ne_one :
    hodgeComplementDegree 7 2 ≠ 1 := by
  norm_num [hodgeComplementDegree]

/-- The minimal same-type Hodge return condition excludes the
seven-dimensional branch. -/
theorem minimal_hodge_return_excludes_seven :
    ¬ hodgeComplementDegree 7 2 = 1 := by
  norm_num [hodgeComplementDegree]

/-- Under the minimal Hodge-only construction, same-type return of
a two-form as a one-form forces the spatial dimension to be three. -/
theorem minimal_hodge_return_forces_dimension_three
    (n : ℕ) (hn : 2 ≤ n)
    (hreturn : hodgeComplementDegree n 2 = 1) :
    n = 3 :=
  (hodge_two_form_same_type_iff_three_dimensional n hn).mp hreturn

end CRPCRD.SpatialClosure
