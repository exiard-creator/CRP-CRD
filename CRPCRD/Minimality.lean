import Mathlib
import CRPCRD.SpatialClosure

/-!
# Minimal primitive-structure condition and the 7D boundary

This file formalizes the degree/type consequence of Definition 20.1
and Proposition 20.2 in "CRP/CRD Three-Dimensional Closure".

Scope:
* A two-one-form input is first combined by the wedge product (degree 2).
* Under the minimal Hodge-only return rule, the output degree is n - 2.
* Requiring the output to be a one-form forces n = 3.
* In dimension 7, the Hodge output has degree 5, not degree 1.

This does NOT formalize the classification of all natural equivariant
maps, nor prove that every possible 7D cross product is impossible.
The paper itself notes that a 7D vector cross product can exist when
additional exceptional algebraic structure is supplied. The present
result excludes that branch only from the stated Hodge-only/minimal
return rule.
-/

namespace CRPCRD.Minimality

/-- The form degree returned by the Hodge star on a 2-form in dimension n. -/
def minimalHodgeReturnDegree (n : ℕ) : ℕ := n - 2

/--
A minimal Hodge-only return has the same one-form type as its inputs
exactly when the returned form degree is one.
-/
def HasSameOneFormTypeReturn (n : ℕ) : Prop :=
  minimalHodgeReturnDegree n = 1

/-- The minimal Hodge-only same-type condition selects dimension 3. -/
theorem minimal_same_type_return_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    HasSameOneFormTypeReturn n ↔ n = 3 := by
  exact CRPCRD.SpatialClosure.sameTypeHodgeClosure_iff_threeDimensions n hn

/-- In dimension 7, the Hodge dual of a 2-form has degree 5. -/
theorem seven_dimensional_hodge_return_degree :
    minimalHodgeReturnDegree 7 = 5 := by
  norm_num [minimalHodgeReturnDegree]

/-- Therefore the Hodge-only return in dimension 7 is not a one-form. -/
theorem seven_dimensions_no_minimal_same_type_return :
    ¬ HasSameOneFormTypeReturn 7 := by
  unfold HasSameOneFormTypeReturn
  rw [seven_dimensional_hodge_return_degree]
  norm_num

/--
Conditional form of Proposition 20.2:
if the return rule is restricted to the Hodge-only degree rule and
the output must be a one-form, then the dimension is 3.
-/
theorem proposition_20_2_conditional
    (n : ℕ) (hn : 2 ≤ n)
    (hminimal : HasSameOneFormTypeReturn n) :
    n = 3 :=
  (minimal_same_type_return_iff_three n hn).mp hminimal

end CRPCRD.Minimality
