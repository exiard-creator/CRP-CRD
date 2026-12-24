import Mathlib
import CRPCRD.FiniteHermitianRealLinearReadout

/-!
# Hermitian decomposition for complexifying a real-linear readout

This module records the canonical decomposition of an arbitrary complex
matrix into its Hermitian and skew-Hermitian-derived Hermitian parts.
The reconstruction identity is the algebraic starting point for the
complex-linear extension of the real-linear readout.

This module constructs the complex-linear extension from the
real-linear Hermitian readout and proves its additivity, scalar
homogeneity, and adjoint compatibility. Pure-state positivity and
the representing effect are established in the downstream modules.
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
  simp only [finiteComplexifiedHermitianPart,
    finiteComplexifiedSkewHermitianPart, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring


/-- The Hermitian component of a matrix is Hermitian. -/
theorem finiteComplexifiedHermitianPart_isHermitian
    (A : Matrix ι ι ℂ) :
    (finiteComplexifiedHermitianPart A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [finiteComplexifiedHermitianPart, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply,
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
    Matrix.smul_apply, Complex.conj_ofReal]
  ring

/-- Taking the adjoint fixes the Hermitian component. -/
theorem finiteComplexifiedHermitianPart_adjoint
    (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart Aᴴ =
      finiteComplexifiedHermitianPart A := by
  ext i j
  simp [finiteComplexifiedHermitianPart,
    Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.conj_ofReal]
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
    Matrix.smul_apply, Complex.conj_ofReal]
  ring


/-- The diagonal entries of a Hermitian matrix have zero imaginary part. -/
theorem finiteHermitian_diagonal_im_eq_zero
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (i : ι) :
    (A i i).im = 0 := by
  have hdiag : star (A i i) = A i i := by
    simpa using hA.apply i i
  exact (Complex.conj_eq_iff_im.mp
    (by simpa only [Complex.star_def] using hdiag))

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


/-- The Hermitian component is additive. -/
theorem finiteComplexifiedHermitianPart_add
    (A B : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart (A + B) =
      finiteComplexifiedHermitianPart A +
        finiteComplexifiedHermitianPart B := by
  ext i j
  simp [finiteComplexifiedHermitianPart, Matrix.add_apply,
    Matrix.smul_apply]
  ring

/-- The skew-Hermitian-derived Hermitian component is additive. -/
theorem finiteComplexifiedSkewHermitianPart_add
    (A B : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart (A + B) =
      finiteComplexifiedSkewHermitianPart A +
        finiteComplexifiedSkewHermitianPart B := by
  ext i j
  simp [finiteComplexifiedSkewHermitianPart, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- The Hermitian component commutes with real scalar multiplication. -/
theorem finiteComplexifiedHermitianPart_real_smul
    (r : ℝ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart ((r : ℂ) • A) =
      (r : ℂ) • finiteComplexifiedHermitianPart A := by
  ext i j
  simp [finiteComplexifiedHermitianPart, Matrix.smul_apply,
    Matrix.add_apply, Complex.conj_ofReal]
  ring

/-- The skew-Hermitian-derived component commutes with real scalar
multiplication. -/
theorem finiteComplexifiedSkewHermitianPart_real_smul
    (r : ℝ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart ((r : ℂ) • A) =
      (r : ℂ) • finiteComplexifiedSkewHermitianPart A := by
  ext i j
  simp [finiteComplexifiedSkewHermitianPart, Matrix.smul_apply,
    Matrix.sub_apply, Complex.conj_ofReal]
  ring

/-- Multiplication by a complex scalar acts on the two Hermitian
components by the usual real-imaginary rotation. -/
theorem finiteComplexifiedHermitianPart_complex_smul
    (z : ℂ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart (z • A) =
      (z.re : ℂ) • finiteComplexifiedHermitianPart A -
        (z.im : ℂ) • finiteComplexifiedSkewHermitianPart A := by
  rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
    apply Complex.ext <;> simp]
  ext i j
  simp [finiteComplexifiedHermitianPart,
    finiteComplexifiedSkewHermitianPart, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply]
  ring

/-- Multiplication by a complex scalar acts on the two Hermitian
components by the usual real-imaginary rotation. -/
theorem finiteComplexifiedSkewHermitianPart_complex_smul
    (z : ℂ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart (z • A) =
      (z.im : ℂ) • finiteComplexifiedHermitianPart A +
        (z.re : ℂ) • finiteComplexifiedSkewHermitianPart A := by
  rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
    apply Complex.ext <;> simp]
  ext i j
  simp only [finiteComplexifiedHermitianPart,
    finiteComplexifiedSkewHermitianPart, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_mul, star_add, star_sub,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_add, add_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The packaged Hermitian component of a sum is the sum of the
packaged components. -/
theorem finiteComplexifiedHermitianPart_realTrace_add
    (A B : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart_realTrace (A + B) =
      finiteHermitianRealTraceAdd
        (finiteComplexifiedHermitianPart_realTrace A)
        (finiteComplexifiedHermitianPart_realTrace B) := by
  have hmatrix := finiteComplexifiedHermitianPart_add A B
  apply FiniteHermitianRealTraceMatrix.ext
  · exact hmatrix
  · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hmatrix

/-- The packaged skew component of a sum is the sum of the
packaged components. -/
theorem finiteComplexifiedSkewHermitianPart_realTrace_add
    (A B : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart_realTrace (A + B) =
      finiteHermitianRealTraceAdd
        (finiteComplexifiedSkewHermitianPart_realTrace A)
        (finiteComplexifiedSkewHermitianPart_realTrace B) := by
  have hmatrix := finiteComplexifiedSkewHermitianPart_add A B
  apply FiniteHermitianRealTraceMatrix.ext
  · exact hmatrix
  · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hmatrix

/-- The packaged Hermitian component respects real scalar multiplication. -/
theorem finiteComplexifiedHermitianPart_realTrace_smul
    (r : ℝ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart_realTrace ((r : ℂ) • A) =
      finiteHermitianRealTraceSMul r
        (finiteComplexifiedHermitianPart_realTrace A) := by
  have hmatrix := finiteComplexifiedHermitianPart_real_smul r A
  apply FiniteHermitianRealTraceMatrix.ext
  · exact hmatrix
  · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hmatrix

/-- The packaged skew component respects real scalar multiplication. -/
theorem finiteComplexifiedSkewHermitianPart_realTrace_smul
    (r : ℝ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart_realTrace ((r : ℂ) • A) =
      finiteHermitianRealTraceSMul r
        (finiteComplexifiedSkewHermitianPart_realTrace A) := by
  have hmatrix := finiteComplexifiedSkewHermitianPart_real_smul r A
  apply FiniteHermitianRealTraceMatrix.ext
  · exact hmatrix
  · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hmatrix

/-- The packaged Hermitian component of a complex scalar multiple
is the corresponding real-linear combination of the two packages. -/
theorem finiteComplexifiedHermitianPart_realTrace_complex_smul
    (z : ℂ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedHermitianPart_realTrace (z • A) =
      finiteHermitianRealTraceAdd
        (finiteHermitianRealTraceSMul z.re
          (finiteComplexifiedHermitianPart_realTrace A))
        (finiteHermitianRealTraceSMul (-z.im)
          (finiteComplexifiedSkewHermitianPart_realTrace A)) := by
  have hmatrix := finiteComplexifiedHermitianPart_complex_smul z A
  apply FiniteHermitianRealTraceMatrix.ext
  · simpa [finiteHermitianRealTraceAdd, finiteHermitianRealTraceSMul,
      Complex.ofReal_neg, neg_smul] using hmatrix
  · apply FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq
    simpa [finiteHermitianRealTraceAdd, finiteHermitianRealTraceSMul,
      Complex.ofReal_neg, neg_smul] using hmatrix
  
/-- The packaged skew component of a complex scalar multiple is the
corresponding real-linear combination of the two packages. -/
theorem finiteComplexifiedSkewHermitianPart_realTrace_complex_smul
    (z : ℂ) (A : Matrix ι ι ℂ) :
    finiteComplexifiedSkewHermitianPart_realTrace (z • A) =
      finiteHermitianRealTraceAdd
        (finiteHermitianRealTraceSMul z.im
          (finiteComplexifiedHermitianPart_realTrace A))
        (finiteHermitianRealTraceSMul z.re
          (finiteComplexifiedSkewHermitianPart_realTrace A)) := by
  have hmatrix := finiteComplexifiedSkewHermitianPart_complex_smul z A
  apply FiniteHermitianRealTraceMatrix.ext
  · simpa [finiteHermitianRealTraceAdd, finiteHermitianRealTraceSMul] using hmatrix
  · apply FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq
    simpa [finiteHermitianRealTraceAdd, finiteHermitianRealTraceSMul] using hmatrix

/-- The complexified readout is additive. -/
theorem finiteHermitianComplexifiedReadout_add
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (A B : Matrix ι ι ℂ) :
    finiteHermitianComplexifiedReadout R hn (A + B) =
      finiteHermitianComplexifiedReadout R hn A +
        finiteHermitianComplexifiedReadout R hn B := by
  simp only [finiteHermitianComplexifiedReadout,
    finiteComplexifiedHermitianPart_realTrace_add,
    finiteComplexifiedSkewHermitianPart_realTrace_add]
  rw [finiteHermitianRealLinearReadout_add,
    finiteHermitianRealLinearReadout_add]
  push_cast
  ring

/-- The complexified readout sends the zero matrix to zero.
This follows from additivity, without unfolding the affine shift
construction or its maximally mixed reference state. -/
theorem finiteHermitianComplexifiedReadout_zero
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    finiteHermitianComplexifiedReadout R hn (0 : Matrix ι ι ℂ) = 0 := by
  have h := finiteHermitianComplexifiedReadout_add R hn
    (0 : Matrix ι ι ℂ) 0
  have h' := congrArg
    (fun z : ℂ => z - finiteHermitianComplexifiedReadout R hn 0) h
  simpa using h'.symm


/-- The complexified readout is homogeneous for real scalars. -/
theorem finiteHermitianComplexifiedReadout_real_smul
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (r : ℝ) (A : Matrix ι ι ℂ) :
    finiteHermitianComplexifiedReadout R hn ((r : ℂ) • A) =
      (r : ℂ) * finiteHermitianComplexifiedReadout R hn A := by
  simp only [finiteHermitianComplexifiedReadout,
    finiteComplexifiedHermitianPart_realTrace_smul,
    finiteComplexifiedSkewHermitianPart_realTrace_smul]
  rw [finiteHermitianRealLinearReadout_smul,
    finiteHermitianRealLinearReadout_smul]
  push_cast
  ring

/-- The complexified readout is homogeneous for arbitrary complex scalars,
by decomposing the scalar into its real and imaginary parts. -/
theorem finiteHermitianComplexifiedReadout_smul
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (z : ℂ) (A : Matrix ι ι ℂ) :
    finiteHermitianComplexifiedReadout R hn (z • A) =
      z * finiteHermitianComplexifiedReadout R hn A := by
  simp only [finiteHermitianComplexifiedReadout,
    finiteComplexifiedHermitianPart_realTrace_complex_smul,
    finiteComplexifiedSkewHermitianPart_realTrace_complex_smul]
  rw [finiteHermitianRealLinearReadout_add,
    finiteHermitianRealLinearReadout_add,
    finiteHermitianRealLinearReadout_smul,
    finiteHermitianRealLinearReadout_smul,
    finiteHermitianRealLinearReadout_smul,
    finiteHermitianRealLinearReadout_smul]
  push_cast
  rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
    apply Complex.ext <;> simp]
  simp only [Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_add, add_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The complexified readout is compatible with conjugate transpose. -/
theorem finiteHermitianComplexifiedReadout_adjoint
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (A : Matrix ι ι ℂ) :
    finiteHermitianComplexifiedReadout R hn Aᴴ =
      star (finiteHermitianComplexifiedReadout R hn A) := by
  simp only [finiteHermitianComplexifiedReadout,
    finiteComplexifiedHermitianPart_adjoint,
    finiteComplexifiedSkewHermitianPart_adjoint]
  have hneg :
      finiteHermitianRealLinearReadout R hn
        (finiteHermitianRealTraceSMul (-1)
          (finiteComplexifiedSkewHermitianPart_realTrace A)) =
      - finiteHermitianRealLinearReadout R hn
          (finiteComplexifiedSkewHermitianPart_realTrace A) := by
    rw [finiteHermitianRealLinearReadout_smul]
    norm_num
  have hmatrixHermitian := finiteComplexifiedHermitianPart_adjoint A
  have hpackHermitian :
      finiteComplexifiedHermitianPart_realTrace Aᴴ =
        finiteComplexifiedHermitianPart_realTrace A := by
    apply FiniteHermitianRealTraceMatrix.ext
    · exact hmatrixHermitian
    · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hmatrixHermitian
  have hmatrixSkew := finiteComplexifiedSkewHermitianPart_adjoint A
  have hpack :
      finiteComplexifiedSkewHermitianPart_realTrace Aᴴ =
        finiteHermitianRealTraceSMul (-1)
          (finiteComplexifiedSkewHermitianPart_realTrace A) := by
    apply FiniteHermitianRealTraceMatrix.ext
    · simpa [finiteHermitianRealTraceSMul] using hmatrixSkew
    · apply FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq
      simpa [finiteHermitianRealTraceSMul] using hmatrixSkew
  rw [hpackHermitian, hpack, hneg]
  simp [Complex.conj_ofReal]


end

end CRPCRD
