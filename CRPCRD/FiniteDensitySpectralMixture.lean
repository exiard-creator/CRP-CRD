import Mathlib
import CRPCRD.FiniteDensitySpectralDecomposition

/-!
# Spectral rank-one decomposition of finite density operators

For each eigenvector column of the Hermitian spectral unitary, this
module constructs the associated normalized rank-one density operator.
It proves the exact finite spectral convex decomposition. It also
records the resulting finite-sum formula for readouts that already
have a complex-linear extension.

This is not yet the affine-extension theorem of Theorem 8.17:
the binary affine law (53) for an arbitrary function defined only on
density operators is not replaced by complex linearity here. In
particular, this module does not claim the unrestricted effect
representation. The code is unverified pending the pinned Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The i-th eigenvector column of the unitary in the Hermitian
spectral theorem for a finite density operator. -/
def finiteDensitySpectralVector
    (ρ : FiniteGeneralDensityState ι) (i : ι) : ι → ℂ :=
  fun j => ρ.positive.isHermitian.eigenvectorUnitary j i

/-- Each spectral eigenvector column has unit squared norm. -/
theorem finiteDensitySpectralVector_normSq
    (ρ : FiniteGeneralDensityState ι) (i : ι) :
    dotProduct (star (finiteDensitySpectralVector ρ i))
      (finiteDensitySpectralVector ρ i) = 1 := by
  let U : Matrix ι ι ℂ := ρ.positive.isHermitian.eigenvectorUnitary
  have hU : star U * U = 1 := by
    exact (Matrix.mem_unitaryGroup_iff').mp
      ρ.positive.isHermitian.eigenvectorUnitary.2
  have hentry := congrArg (fun A : Matrix ι ι ℂ => A i i) hU
  simpa [U, finiteDensitySpectralVector, Matrix.mul_apply,
    dotProduct] using hentry

/-- The rank-one projector associated with a spectral eigenvector
is a normalized finite density operator. -/
def finiteDensitySpectralPureState
    (ρ : FiniteGeneralDensityState ι) (i : ι) :
    FiniteGeneralDensityState ι where
  matrix :=
    Matrix.vecMulVec (finiteDensitySpectralVector ρ i)
      (star (finiteDensitySpectralVector ρ i))
  positive := by
    refine ⟨?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro a b
      simp [Matrix.vecMulVec, Matrix.conjTranspose_apply, star_mul,
        mul_comm]
    · intro x
      let z : ℂ := dotProduct
        (star (finiteDensitySpectralVector ρ i)) x
      have hquad :
          dotProduct (star x)
            ((Matrix.vecMulVec (finiteDensitySpectralVector ρ i)
              (star (finiteDensitySpectralVector ρ i))) *ᵥ x) =
            star z * z := by
        simp [z, Matrix.vecMulVec, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul, map_sum, star_mul,
          mul_assoc, mul_left_comm, mul_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      rw [hquad]
      exact star_mul_self_nonneg z
  trace_one := by
    have hn := finiteDensitySpectralVector_normSq ρ i
    have hcomm :
        (∑ x, finiteDensitySpectralVector ρ i x *
          star (finiteDensitySpectralVector ρ i x)) =
        (∑ x, star (finiteDensitySpectralVector ρ i x) *
          finiteDensitySpectralVector ρ i x) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    simpa [Matrix.trace, Matrix.vecMulVec, dotProduct] using hcomm.trans hn

/-- Every finite density operator is the exact finite convex sum of
the rank-one density operators associated with its spectral
eigenvectors. The coefficients are its nonnegative eigenvalues and
sum to one. -/
theorem finiteDensityState_spectral_convex_decomposition
    (ρ : FiniteGeneralDensityState ι) :
    ρ.matrix =
      ∑ i, (finiteDensitySpectralEigenvalue ρ i : ℂ) •
        (finiteDensitySpectralPureState ρ i).matrix := by
  rw [finiteDensityState_spectral_diagonalization]
  ext a b
  simp [Matrix.mul_apply, Matrix.diagonal, Matrix.vecMulVec,
    finiteDensitySpectralVector, Matrix.star_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply,
    Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A readout that already has a complex-linear extension obeys the
spectral finite-mixture formula. This theorem is deliberately
conditional on that extension; the abstract affine case is a
separate obligation. -/
theorem finiteAffineQuantumReadoutValue_spectral_sum
    (R : FiniteAffineQuantumReadout ι)
    (ρ : FiniteGeneralDensityState ι) :
    finiteAffineQuantumReadoutValue R ρ =
      ∑ i, finiteDensitySpectralEigenvalue ρ i *
        finiteAffineQuantumReadoutValue R
          (finiteDensitySpectralPureState ρ i) := by
  rw [finiteAffineQuantumReadoutValue,
    finiteDensityState_spectral_convex_decomposition]
  simp only [map_sum, map_smul]
  simp [finiteAffineQuantumReadoutValue,
    Complex.re_ofReal_mul]

end

end CRPCRD
