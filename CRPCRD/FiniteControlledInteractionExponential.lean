import Mathlib

/-!
# Finite controlled interaction exponentials

This module gives a finite-matrix proof of the controlled exponential
identity for a product interaction Hamiltonian. The environment
Hamiltonian is finite-dimensional and Hermitian; the system observable
is diagonal with real eigenvalues. The full space is indexed by
environment coordinates × pointer labels, so Matrix.blockDiagonal
is the literal finite direct-sum decomposition.

No infinite-dimensional functional calculus is asserted.
-/

namespace CRPCRD

open scoped Matrix

noncomputable section

variable {ι ε : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ε] [DecidableEq ε]

/-- Finite data for a product interaction Hamiltonian
H_int = g A ⊗ B, with A diagonal in the pointer basis. -/
structure FiniteControlledInteractionData where
  coupling : ℝ
  hbar : ℝ
  hbar_ne_zero : hbar ≠ 0
  eigenvalue : ι → ℝ
  environment : Matrix ε ε ℂ
  environment_hermitian : environmentᴴ = environment

/-- The full finite interaction Hamiltonian, represented as a
pointer-block-diagonal matrix on environment × pointer coordinates. -/
def finiteControlledInteractionHamiltonian
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    Matrix (ε × ι) (ε × ι) ℂ :=
  Matrix.blockDiagonal fun i =>
    (D.coupling * D.eigenvalue i : ℂ) • D.environment

/-- The dimensionless skew-Hermitian generator -i H_int / hbar. -/
def finiteControlledInteractionGenerator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    Matrix (ε × ι) (ε × ι) ℂ :=
  (-Complex.I / (D.hbar : ℂ)) •
    finiteControlledInteractionHamiltonian D

/-- The conditional environment generator in pointer sector i. -/
def finiteControlledConditionalGenerator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε))
    (i : ι) : Matrix ε ε ℂ :=
  (-Complex.I / (D.hbar : ℂ)) •
    ((D.coupling * D.eigenvalue i : ℂ) • D.environment)

/-- The conditional environment propagator is the finite matrix
exponential of the corresponding sector generator. -/
def finiteControlledConditionalPropagator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε))
    (i : ι) : Matrix ε ε ℂ :=
  NormedSpace.exp ℂ (finiteControlledConditionalGenerator D i)

/-- The full controlled propagator, written blockwise. -/
def finiteControlledBlockPropagator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    Matrix (ε × ι) (ε × ι) ℂ :=
  Matrix.blockDiagonal fun i =>
    finiteControlledConditionalPropagator D i

/-- The full generator is exactly the block diagonal family of the
conditional generators. -/
theorem finiteControlledInteractionGenerator_eq_blockDiagonal
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    finiteControlledInteractionGenerator D =
      Matrix.blockDiagonal
        (finiteControlledConditionalGenerator D) := by
  rw [finiteControlledInteractionGenerator,
    finiteControlledInteractionHamiltonian,
    ← Matrix.blockDiagonal_smul]
  rfl

/-- The exponential of the full interaction generator is precisely
the controlled block propagator. This is the finite-matrix identity
corresponding to equation (70) of Proposition 8.23. -/
theorem finiteControlledInteraction_exponential_eq_blockPropagator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    NormedSpace.exp ℂ (finiteControlledInteractionGenerator D) =
      finiteControlledBlockPropagator D := by
  rw [finiteControlledInteractionGenerator_eq_blockDiagonal,
    finiteControlledBlockPropagator,
    Matrix.exp_blockDiagonal]
  apply congrArg Matrix.blockDiagonal
  funext i
  change (NormedSpace.exp ℂ (finiteControlledConditionalGenerator D)) i =
    NormedSpace.exp ℂ (finiteControlledConditionalGenerator D i)
  have hsum : Summable (fun n : ℕ =>
      ((Nat.factorial n : ℂ)⁻¹) • (finiteControlledConditionalGenerator D) ^ n) := by
    apply Pi.summable.mpr
    intro i
    simpa only [Pi.smul_apply, Pi.pow_apply] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ)
        (finiteControlledConditionalGenerator D i))
  simp_rw [NormedSpace.exp_eq_tsum]
  rw [Pi.tsum_apply hsum]
  simp only [Pi.smul_apply, Pi.pow_apply]

/-- The full interaction Hamiltonian is Hermitian. -/
theorem finiteControlledInteractionHamiltonian_hermitian
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    (finiteControlledInteractionHamiltonian D)ᴴ =
      finiteControlledInteractionHamiltonian D := by
  rw [finiteControlledInteractionHamiltonian,
    Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext i
  simp [D.environment_hermitian]

/-- The full time-evolution generator is skew-Hermitian. -/
theorem finiteControlledInteractionGenerator_skewHermitian
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    (finiteControlledInteractionGenerator D)ᴴ =
      - finiteControlledInteractionGenerator D := by
  rw [finiteControlledInteractionGenerator,
    Matrix.conjTranspose_smul,
    finiteControlledInteractionHamiltonian_hermitian]
  ext i j
  simp [Complex.conj_I]
  <;> ring

/-- A finite matrix exponential of a skew-Hermitian matrix satisfies
both unitary identities. -/
theorem finiteControlledExp_skewHermitian_unitary
    (A : Matrix (ε × ι) (ε × ι) ℂ)
    (hA : Aᴴ = -A) :
    (NormedSpace.exp ℂ A)ᴴ * NormedSpace.exp ℂ A = 1 ∧
      NormedSpace.exp ℂ A * (NormedSpace.exp ℂ A)ᴴ = 1 := by
  have hcomm : Commute (-A) A := by
    simp only [Commute, SemiconjBy, mul_neg, neg_mul]
  constructor
  · rw [← Matrix.exp_conjTranspose ℂ A, hA]
    rw [← Matrix.exp_add_of_commute ℂ (-A) A hcomm]
    simp
  · rw [← Matrix.exp_conjTranspose ℂ A, hA]
    rw [← Matrix.exp_add_of_commute ℂ A (-A) hcomm.symm]
    simp

/-- The full finite controlled evolution matrix is unitary. -/
theorem finiteControlledInteraction_propagator_unitary
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    (NormedSpace.exp ℂ (finiteControlledInteractionGenerator D))ᴴ *
        NormedSpace.exp ℂ (finiteControlledInteractionGenerator D) = 1 ∧
      NormedSpace.exp ℂ (finiteControlledInteractionGenerator D) *
        (NormedSpace.exp ℂ (finiteControlledInteractionGenerator D))ᴴ = 1 :=
  finiteControlledExp_skewHermitian_unitary
    (finiteControlledInteractionGenerator D)
    (finiteControlledInteractionGenerator_skewHermitian D)

/-- The block controlled propagator is unitary as well, by its
identification with the full interaction exponential. -/
theorem finiteControlledBlockPropagator_unitary
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε)) :
    (finiteControlledBlockPropagator D)ᴴ *
        finiteControlledBlockPropagator D = 1 ∧
      finiteControlledBlockPropagator D *
        (finiteControlledBlockPropagator D)ᴴ = 1 := by
  rw [← finiteControlledInteraction_exponential_eq_blockPropagator]
  exact finiteControlledInteraction_propagator_unitary D

end

end CRPCRD
