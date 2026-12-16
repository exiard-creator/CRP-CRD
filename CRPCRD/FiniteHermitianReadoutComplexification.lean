import Mathlib
import CRPCRD.FiniteHermitianRealLinearReadout

/-!
# Hermitian decomposition for complexifying a real-linear readout

This module records the canonical decomposition of an arbitrary complex
matrix into its Hermitian and skew-Hermitian-derived Hermitian parts.
The reconstruction identity is the algebraic starting point for the
complex-linear extension of the real-linear readout.

The readout-to-structure bridge and the three pure-state/star conditions
are not yet established in this module.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hermitian part of a complex matrix: (A + A†)/2. -/
def finiteComplexifiedHermitianPart
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ)

/-- Hermitian matrix corresponding to the anti-Hermitian part:
(A - A†)/(2i). -/
def finiteComplexifiedSkewHermitianPart
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((-Complex.I) / 2 : ℂ) • (A - Aᴴ)

/-- Every complex matrix is the sum of its Hermitian part and i times
the Hermitian matrix associated with its anti-Hermitian part. -/
theorem finiteComplexifiedMatrix_decomposition
    (A : Matrix ι ι ℂ) :
    A = finiteComplexifiedHermitianPart A +
      Complex.I • finiteComplexifiedSkewHermitianPart A := by
  ext i j
  simp [finiteComplexifiedHermitianPart,
    finiteComplexifiedSkewHermitianPart, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply]
  ring


/-- The Hermitian component of a matrix is Hermitian. -/
theorem finiteComplexifiedHermitianPart_isHermitian
    (A : Matrix ι ι ℂ) :
    (finiteComplexifiedHermitianPart A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [finiteComplexifiedHermitianPart, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, Complex.conj_mul,
    Complex.conj_ofReal]
  ring

/-- The Hermitian matrix associated with the skew-Hermitian component
is Hermitian. -/
theorem finiteComplexifiedSkewHermitianPart_isHermitian
    (A : Matrix ι ι ℂ) :
    (finiteComplexifiedSkewHermitianPart A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [finiteComplexifiedSkewHermitianPart,
    Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Complex.conj_mul, Complex.conj_ofReal]
  ring

/-- Taking the adjoint fixes the Hermitian component. -/
theorem finiteComplexifiedHermitianPart_adjoint
    (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart Aᴴ =
      finiteComplexifiedHermitianPart A := by
  ext i j
  simp [finiteComplexifiedHermitianPart,
    Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.conj_mul, Complex.conj_ofReal]
  ring

/-- Taking the adjoint negates the Hermitian matrix associated with
the skew-Hermitian component. -/
theorem finiteComplexifiedSkewHermitianPart_adjoint
    (A : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart Aᴴ =
      -finiteComplexifiedSkewHermitianPart A := by
  ext i j
  simp [finiteComplexifiedSkewHermitianPart,
    Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Complex.conj_mul, Complex.conj_ofReal]
  ring


/-- The diagonal entries of a Hermitian matrix have zero imaginary part. -/
theorem finiteHermitian_diagonal_im_eq_zero
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (i : ι) :
    (A i i).im = 0 := by
  have hdiag : star (A i i) = A i i := by
    simpa using hA.apply i i
  exact (Complex.conj_eq_iff_im.mp hdiag.symm)

/-- The trace of a Hermitian matrix has zero imaginary part. This is
proved entrywise from the Hermitian condition and finite-sum additivity. -/
theorem finiteHermitian_trace_im_eq_zero
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (Matrix.trace A).im = 0 := by
  have hdiag : ∀ i : ι, (A i i).im = 0 :=
    fun i => finiteHermitian_diagonal_im_eq_zero A hA i
  rw [Matrix.trace]
  simp only [Complex.im_sum]
  exact Finset.sum_eq_zero fun i hi => hdiag i

/-- The complex trace of a Hermitian matrix is the real number given
by its real part. -/
theorem finiteHermitian_trace_eq_realPart
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    Matrix.trace A = ((Matrix.trace A).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [finiteHermitian_trace_im_eq_zero A hA]


/-- Package the Hermitian component with its certified real trace. -/
def finiteComplexifiedHermitianPart_realTrace
    (A : Matrix ι ι ℂ) : FiniteHermitianRealTraceMatrix ι where
  matrix := finiteComplexifiedHermitianPart A
  hermitian := finiteComplexifiedHermitianPart_isHermitian A
  traceReal := (Matrix.trace (finiteComplexifiedHermitianPart A)).re
  trace_eq := finiteHermitian_trace_eq_realPart
    (finiteComplexifiedHermitianPart A)
    (finiteComplexifiedHermitianPart_isHermitian A)

/-- Package the Hermitian matrix associated with the skew-Hermitian
component with its certified real trace. -/
def finiteComplexifiedSkewHermitianPart_realTrace
    (A : Matrix ι ι ℂ) : FiniteHermitianRealTraceMatrix ι where
  matrix := finiteComplexifiedSkewHermitianPart A
  hermitian := finiteComplexifiedSkewHermitianPart_isHermitian A
  traceReal := (Matrix.trace (finiteComplexifiedSkewHermitianPart A)).re
  trace_eq := finiteHermitian_trace_eq_realPart
    (finiteComplexifiedSkewHermitianPart A)
    (finiteComplexifiedSkewHermitianPart_isHermitian A)

/-- Complexification of the real-linear Hermitian readout, defined
using the canonical Hermitian and skew-Hermitian-derived components. -/
def finiteHermitianComplexifiedReadout
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (A : Matrix ι ι ℂ) : ℂ :=
  (finiteHermitianRealLinearReadout R hn
    (finiteComplexifiedHermitianPart_realTrace A) : ℂ) +
  Complex.I * (finiteHermitianRealLinearReadout R hn
    (finiteComplexifiedSkewHermitianPart_realTrace A) : ℂ)


end

end CRPCRD
