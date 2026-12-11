import Mathlib

/-!
# The squared-radius additive equation for branch weights

This module isolates the functional-equation step in the proof of
Theorem 8.14 of "Complementary Relational Dynamics and Three-Dimensional
Closure".

The source obtains
  f (sqrt (r^2 + s^2)) = f r + f s
from orthogonal additivity, then defines g(x) = f(sqrt x).
The theorem below formalizes that this substitution makes g additive
on the nonnegative reals. It does not yet prove continuity-based
uniqueness of the additive function or derive radiality from unitary
invariance.
-/

namespace CRPCRD

/-- The profile obtained by expressing a radial branch weight in
squared-radius coordinates. -/
def squaredRadiusBranchProfile (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Real.sqrt x)

/--
The Pythagorean functional equation for f becomes ordinary additivity
for the squared-radius profile g(x) = f(sqrt x), on nonnegative inputs.
This is the exact substitution used between equations (51) and the
additive-function conclusion in the proof of Theorem 8.14.
-/
theorem squaredRadiusBranchProfile_add
    (f : ℝ → ℝ)
    (horth : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      f (Real.sqrt (r ^ 2 + s ^ 2)) = f r + f s)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    squaredRadiusBranchProfile f (x + y) =
      squaredRadiusBranchProfile f x +
        squaredRadiusBranchProfile f y := by
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  calc
    squaredRadiusBranchProfile f (x + y) =
        f (Real.sqrt (x + y)) := rfl
    _ = f (Real.sqrt ((Real.sqrt x) ^ 2 +
          (Real.sqrt y) ^ 2)) := by rw [hsx, hsy]
    _ = f (Real.sqrt x) + f (Real.sqrt y) :=
      horth (Real.sqrt x) (Real.sqrt y)
        (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    _ = squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y := rfl

/-- Unit-radius normalization transfers to unit squared radius. -/
theorem squaredRadiusBranchProfile_one
    (f : ℝ → ℝ) (hunit : f 1 = 1) :
    squaredRadiusBranchProfile f 1 = 1 := by
  simpa [squaredRadiusBranchProfile] using hunit

/-- Nonnegativity of f transfers to the squared-radius profile
on its natural nonnegative domain. -/
theorem squaredRadiusBranchProfile_nonneg
    (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ r → 0 ≤ f r)
    (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ squaredRadiusBranchProfile f x := by
  exact hf (Real.sqrt x) (Real.sqrt_nonneg x)

end CRPCRD
