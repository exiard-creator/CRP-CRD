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

end

end CRPCRD
