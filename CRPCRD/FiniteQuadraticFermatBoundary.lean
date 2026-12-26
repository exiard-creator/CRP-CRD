import Mathlib

namespace CRPCRD

/-- Finite-coordinate quadratic magnitude, the sum of coordinate squares. -/
def finiteQuadraticMagnitude {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 2

/-- The finite-coordinate bilinear pairing used for orthogonality. -/
def finiteRealPairing {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

/-- Finite-dimensional Pythagorean identity under the explicit
orthogonality hypothesis. This is the algebraic exponent-two case
from an inner-product space; it makes no claim about higher powers. -/
theorem finitePythagorean_identity
    {n : ℕ} (x y : Fin n → ℝ)
    (hxy : finiteRealPairing x y = 0) :
    finiteQuadraticMagnitude (x + y) =
      finiteQuadraticMagnitude x + finiteQuadraticMagnitude y := by
  unfold finiteQuadraticMagnitude finiteRealPairing at *
  simp only [Pi.add_apply]
  calc
    (∑ i, (x i + y i) ^ 2) =
        ∑ i, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, x i ^ 2) + (∑ i, y i ^ 2) +
          2 * (∑ i, x i * y i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.mul_sum]
          ring
    _ = (∑ i, x i ^ 2) + (∑ i, y i ^ 2) := by rw [hxy, mul_zero, add_zero]

/-- Finite-coordinate parallelogram identity. No orthogonality premise
is needed; this is the quadratic norm identity underlying §18. -/
theorem finiteParallelogram_identity
    {n : ℕ} (x y : Fin n → ℝ) :
    finiteQuadraticMagnitude (x + y) +
        finiteQuadraticMagnitude (x - y) =
      2 * finiteQuadraticMagnitude x +
        2 * finiteQuadraticMagnitude y := by
  unfold finiteQuadraticMagnitude
  simp only [Pi.add_apply, Pi.sub_apply]
  calc
    (∑ i, (x i + y i) ^ 2) + (∑ i, (x i - y i) ^ 2) =
        ∑ i, (2 * x i ^ 2 + 2 * y i ^ 2) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = 2 * (∑ i, x i ^ 2) + 2 * (∑ i, y i ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Zero coordinates give the familiar degenerate integer pure-power
solution. The theorem records the zero-input boundary only; it is not
a nonzero Fermat solution. -/
theorem integerPurePower_zero_insertion
    (n : ℕ) (x : ℤ) :
    x ^ n + 0 ^ n = x ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

end CRPCRD
