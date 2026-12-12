import Mathlib

/-!
# Finite complex positive kernels with nonnegative sampling weights

A finite complex-valued specialization of Proposition 4.3 in
"Omnidirectional Complementary Relational Dynamics".

The quadratic form uses the Hermitian (sesquilinear) convention
  sum_i sum_j conj(c_i) * K(i,j) * c_j.
For nonnegative sampling weights w_i, the sampled kernel is
  sqrt(w_i) * K(i,j) * sqrt(w_j).
Its quadratic form is exactly the original kernel quadratic form
evaluated at the weighted coefficients sqrt(w_i) * c_i.

The source paper's displayed formulas (34) and (36) omit the
conjugation on the first coefficient/function, while the proof of
Proposition 4.3 explicitly uses c* G c. This module follows that
sesquilinear convention indicated by the proof; it does not claim
that the unconjugated formulas as printed are positive for arbitrary
complex coefficients.
-/

namespace CRPCRD.Omnidirectional

/-- The Hermitian quadratic form associated with a finite complex kernel. -/
def finiteComplexKernelQuadratic {N : ℕ}
    (K : Fin N → Fin N → ℂ) (c : Fin N → ℂ) : ℂ :=
  ∑ i, ∑ j, Complex.conj (c i) * K i j * c j

/-- A finite Hermitian positive kernel, using the sesquilinear convention. -/
structure FiniteComplexPositiveKernel (N : ℕ) where
  kernel : Fin N → Fin N → ℂ
  hermitian : ∀ i j, kernel j i = Complex.conj (kernel i j)
  positive : ∀ c,
    0 ≤ (finiteComplexKernelQuadratic kernel c).re ∧
      (finiteComplexKernelQuadratic kernel c).im = 0


/-- Every diagonal entry of a finite Hermitian positive kernel is
real and nonnegative. This follows by testing positivity on the
coordinate vector supported at the selected sample. -/
theorem finiteComplexPositiveKernel_diagonal_nonneg {N : ℕ}
    (K : FiniteComplexPositiveKernel N) (i : Fin N) :
    0 ≤ (K.kernel i i).re ∧ (K.kernel i i).im = 0 := by
  classical
  let e : Fin N → ℂ := fun j => if j = i then 1 else 0
  have hq : finiteComplexKernelQuadratic K.kernel e =
      K.kernel i i := by
    simp [finiteComplexKernelQuadratic, e]
  rw [← hq]
  exact K.positive e

/-- Hermiticity also forces every diagonal entry to equal its own
complex conjugate. -/
theorem finiteComplexPositiveKernel_diagonal_conj {N : ℕ}
    (K : FiniteComplexPositiveKernel N) (i : Fin N) :
    K.kernel i i = Complex.conj (K.kernel i i) :=
  K.hermitian i i


/-- Nonnegative sampling weights on a finite set. -/
structure FiniteNonnegativeWeights (N : ℕ) where
  value : Fin N → ℝ
  nonneg : ∀ i, 0 ≤ value i

/-- The weighted finite sample of a complex kernel. -/
def finiteWeightedSampleKernel {N : ℕ}
    (K : Fin N → Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) : Fin N → Fin N → ℂ :=
  fun i j =>
    (Real.sqrt (w.value i) : ℂ) * K i j *
      (Real.sqrt (w.value j) : ℂ)

/-- The weighted sampled kernel remains Hermitian. -/
theorem finiteWeightedSampleKernel_hermitian {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i j : Fin N) :
    finiteWeightedSampleKernel K.kernel w j i =
      Complex.conj (finiteWeightedSampleKernel K.kernel w i j) := by
  simp [finiteWeightedSampleKernel, K.hermitian, Complex.conj_mul]
  ring

/--
The sampled quadratic form is the original kernel quadratic form
with each coefficient multiplied by the square root of its weight.
-/
theorem finiteWeightedSampleKernel_quadratic_eq {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c =
      finiteComplexKernelQuadratic K.kernel
        (fun i => (Real.sqrt (w.value i) : ℂ) * c i) := by
  unfold finiteComplexKernelQuadratic finiteWeightedSampleKernel
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Complex.conj_mul, Complex.conj_ofReal]
  ring

/-- Nonnegative sampling preserves positivity of a finite complex kernel. -/
theorem finiteWeightedSampleKernel_positive {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c).im = 0 := by
  rw [finiteWeightedSampleKernel_quadratic_eq]
  exact K.positive (fun i => (Real.sqrt (w.value i) : ℂ) * c i)

end CRPCRD.Omnidirectional
