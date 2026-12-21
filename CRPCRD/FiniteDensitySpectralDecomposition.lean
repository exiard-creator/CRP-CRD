import Mathlib
import CRPCRD.FiniteAffineQuantumReadout

/-!
# Spectral data for finite density operators

This module isolates the finite-dimensional Hermitian spectral theorem
needed for the spectral route to Theorem 8.17. For every density
operator it exposes the Mathlib eigenvalue function, proves that all
eigenvalues are nonnegative, records unitary diagonalization, and
proves that the eigenvalues sum to one.

The next step for the affine-readout theorem is to package the
eigenvector columns as normalized rank-one density operators, prove
the corresponding finite convex-mixture identity, and apply the
binary affine law (53) by finite induction. That final affine
reduction is not claimed here. No existing definitions are changed.
This module has not been verified by a Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real eigenvalue indexed by i for a finite density operator. -/
def finiteDensitySpectralEigenvalue
    (ρ : FiniteGeneralDensityState ι) (i : ι) : ℝ :=
  ρ.positive.isHermitian.eigenvalues i

/-- Every eigenvalue of a finite density operator is nonnegative. -/
theorem finiteDensitySpectralEigenvalue_nonneg
    (ρ : FiniteGeneralDensityState ι) (i : ι) :
    0 ≤ finiteDensitySpectralEigenvalue ρ i :=
  ρ.positive.eigenvalues_nonneg i

/-- The unitary diagonalization of a finite density operator,
using Mathlib's Hermitian spectral theorem. -/
theorem finiteDensityState_spectral_diagonalization
    (ρ : FiniteGeneralDensityState ι) :
    ρ.matrix =
      (ρ.positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal
          (fun i => (finiteDensitySpectralEigenvalue ρ i : ℂ)) *
        star (ρ.positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
  simpa [finiteDensitySpectralEigenvalue] using
    ρ.positive.isHermitian.spectral_theorem

/-- The eigenvalues of a finite density operator sum to one. -/
theorem finiteDensitySpectralEigenvalue_sum
    (ρ : FiniteGeneralDensityState ι) :
    ∑ i, finiteDensitySpectralEigenvalue ρ i = 1 := by
  let U : Matrix ι ι ℂ := ρ.positive.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i =>
      (ρ.positive.isHermitian.eigenvalues i : ℂ))
  have hU : star U * U = 1 := by
    simpa [U] using
      (Matrix.mem_unitaryGroup_iff).mp
        ρ.positive.isHermitian.eigenvectorUnitary.2
  have htrace :
      Matrix.trace ρ.matrix =
        ∑ i, (ρ.positive.isHermitian.eigenvalues i : ℂ) := by
    calc
      Matrix.trace ρ.matrix = Matrix.trace (U * D * star U) := by
        rw [ρ.positive.isHermitian.spectral_theorem]
        rfl
      _ = Matrix.trace (star U * U * D) := by
        rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace D := by
        rw [hU, one_mul]
      _ = ∑ i, (ρ.positive.isHermitian.eigenvalues i : ℂ) := by
        simp [D, Matrix.trace, Matrix.diagonal]
  have hreal := congrArg Complex.re htrace
  have hsum :
      (∑ i, ρ.positive.isHermitian.eigenvalues i) = 1 := by
    simpa [ρ.trace_one, Complex.re_sum] using hreal.symm
  simpa [finiteDensitySpectralEigenvalue] using hsum

end

end CRPCRD
