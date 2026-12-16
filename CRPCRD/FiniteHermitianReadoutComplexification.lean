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


end

end CRPCRD
