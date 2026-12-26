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
  letI : SeminormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedAlgebra
  rw [finiteControlledInteractionGenerator_eq_blockDiagonal,
    finiteControlledBlockPropagator,
    Matrix.exp_blockDiagonal,
    Pi.exp_def]
  rfl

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

/-!
### Finite-dimensional Schrödinger propagator

For a finite complex coordinate space, a Hermitian Hamiltonian generates
a unitary propagator through the exponential of \(-itH\). This is the
finite-matrix, dimensionless-time (\(\hbar=1\)) evolution statement;
it does not assert an unbounded-operator or infinite-dimensional result.
-/

/-- A Hermitian finite matrix generates a unitary Schrödinger propagator
at every real time. Both left and right unitary identities are included. -/
theorem finiteHermitianHamiltonian_schrodinger_propagator_unitary
    (H : Matrix (ε × ι) (ε × ι) ℂ)
    (hH : Hᴴ = H) (t : ℝ) :
    (NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H))ᴴ *
        NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H) = 1 ∧
      NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H) *
        (NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H))ᴴ = 1 := by
  apply finiteControlledExp_skewHermitian_unitary
  rw [Matrix.conjTranspose_smul, hH]
  ext i j
  simp [Complex.conj_I]
  <;> ring

/-- A Hermitian observable commuting with a finite Hermitian
Hamiltonian is exactly conserved by its Schrödinger propagator:
U(t)ᴴ O U(t) = O for every real time t. This is a finite-coordinate
symmetry-conservation statement; no infinite-dimensional dynamics
are asserted. -/
theorem finiteHermitianHamiltonian_conservedObservable
    (H O : Matrix (ε × ι) (ε × ι) ℂ)
    (hH : Hᴴ = H) (hO : Oᴴ = O)
    (hHO : H * O = O * H) (t : ℝ) :
    let U := NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H)
    Uᴴ * O * U = O := by
  let U := NormedSpace.exp ℂ ((-Complex.I * (t : ℂ)) • H)
  let A := (-Complex.I * (t : ℂ)) • H
  letI : SeminormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedAlgebra
  have hAskew : Aᴴ = -A := by
    dsimp [A]
    rw [Matrix.conjTranspose_smul, hH]
    ext i j
    simp [Complex.conj_I]
    <;> ring
  have hunitary := finiteControlledExp_skewHermitian_unitary A hAskew
  have hgenComm : Commute A O := by
    dsimp [A]
    simp [Commute, SemiconjBy, hHO]
  have hUComm : U * O = O * U := by
    have h := hgenComm.exp_left ℂ
    change U * O = O * U at h
    exact h
  calc
    Uᴴ * O * U = Uᴴ * (O * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (U * O) := by rw [← hUComm]
    _ = (Uᴴ * U) * O := by rw [← Matrix.mul_assoc]
    _ = O := by rw [hunitary.1]; simp


/-- A block-diagonal observable that is Hermitian and commutes with
the environment Hamiltonian in each pointer sector is conserved by
the full finite controlled interaction evolution. The observable may
differ between pointer sectors. -/
theorem finiteControlledInteraction_conservedBlockObservable
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε))
    (O : ι → Matrix ε ε ℂ)
    (hO : ∀ i, (O i)ᴴ = O i)
    (hcomm : ∀ i, D.environment * O i = O i * D.environment)
    (t : ℝ) :
    let H := finiteControlledInteractionHamiltonian D
    let B := Matrix.blockDiagonal O
    let U := NormedSpace.exp ℂ
      ((-Complex.I * ((t / D.hbar : ℝ) : ℂ)) • H)
    Uᴴ * B * U = B := by
  let H := finiteControlledInteractionHamiltonian D
  let B := Matrix.blockDiagonal O
  let Hblocks := fun i =>
    (D.coupling * D.eigenvalue i : ℂ) • D.environment
  have hH : Hᴴ = H := by
    simpa [H] using finiteControlledInteractionHamiltonian_hermitian D
  have hB : Bᴴ = B := by
    show (Matrix.blockDiagonal O)ᴴ = Matrix.blockDiagonal O
    rw [Matrix.blockDiagonal_conjTranspose]
    have : (fun i => (O i)ᴴ) = O := funext hO
    rw [this]
  have hHB : H * B = B * H := by
    change Matrix.blockDiagonal Hblocks * Matrix.blockDiagonal O =
      Matrix.blockDiagonal O * Matrix.blockDiagonal Hblocks
    calc
      Matrix.blockDiagonal Hblocks * Matrix.blockDiagonal O =
          Matrix.blockDiagonal (fun i => Hblocks i * O i) := by
            rw [← Matrix.blockDiagonal_mul]
      _ = Matrix.blockDiagonal (fun i => O i * Hblocks i) := by
            have hfun : (fun i => Hblocks i * O i) =
                (fun i => O i * Hblocks i) := by
              funext i
              show ((D.coupling * D.eigenvalue i : ℂ) • D.environment) * O i =
                O i * ((D.coupling * D.eigenvalue i : ℂ) • D.environment)
              rw [Matrix.smul_mul, Matrix.mul_smul]
              exact congrArg
                (fun X : Matrix ε ε ℂ =>
                  (D.coupling * D.eigenvalue i : ℂ) • X) (hcomm i)
            rw [hfun]
      _ = Matrix.blockDiagonal O * Matrix.blockDiagonal Hblocks := by
            rw [Matrix.blockDiagonal_mul]
  simpa [H, B] using
    finiteHermitianHamiltonian_conservedObservable H B hH hB hHB
      (t / D.hbar)


/-- A block-diagonal operator, not necessarily Hermitian, is
conserved by the finite controlled interaction evolution whenever
each block commutes with the environment Hamiltonian. This extends
the observable conservation law to arbitrary complex operators.

**Assumptions:** the existing finite controlled-interaction data,
nonzero real `D.hbar`, an arbitrary family of complex square
matrices `O i`, and sectorwise commutation with the environment
Hamiltonian. No Hermiticity or normality assumption on the blocks
is imposed. -/
theorem finiteControlledInteraction_conservedBlockOperator
    (D : FiniteControlledInteractionData (ι := ι) (ε := ε))
    (O : ι → Matrix ε ε ℂ)
    (hcomm : ∀ i, D.environment * O i = O i * D.environment)
    (t : ℝ) :
    let H := finiteControlledInteractionHamiltonian D
    let B := Matrix.blockDiagonal O
    let U := NormedSpace.exp ℂ
      ((-Complex.I * ((t / D.hbar : ℝ) : ℂ)) • H)
    Uᴴ * B * U = B := by
  let H := finiteControlledInteractionHamiltonian D
  let B := Matrix.blockDiagonal O
  let Hblocks := fun i =>
    (D.coupling * D.eigenvalue i : ℂ) • D.environment
  have hH : Hᴴ = H := by
    simpa [H] using finiteControlledInteractionHamiltonian_hermitian D
  have hHB : H * B = B * H := by
    change Matrix.blockDiagonal Hblocks * Matrix.blockDiagonal O =
      Matrix.blockDiagonal O * Matrix.blockDiagonal Hblocks
    calc
      Matrix.blockDiagonal Hblocks * Matrix.blockDiagonal O =
          Matrix.blockDiagonal (fun i => Hblocks i * O i) := by
            rw [← Matrix.blockDiagonal_mul]
      _ = Matrix.blockDiagonal (fun i => O i * Hblocks i) := by
            have hfun : (fun i => Hblocks i * O i) =
                (fun i => O i * Hblocks i) := by
              funext i
              show ((D.coupling * D.eigenvalue i : ℂ) • D.environment) * O i =
                O i * ((D.coupling * D.eigenvalue i : ℂ) • D.environment)
              rw [Matrix.smul_mul, Matrix.mul_smul]
              exact congrArg
                (fun X : Matrix ε ε ℂ =>
                  (D.coupling * D.eigenvalue i : ℂ) • X) (hcomm i)
            rw [hfun]
      _ = Matrix.blockDiagonal O * Matrix.blockDiagonal Hblocks := by
            rw [Matrix.blockDiagonal_mul]
  let U := NormedSpace.exp ℂ
    ((-Complex.I * ((t / D.hbar : ℝ) : ℂ)) • H)
  let A := (-Complex.I * ((t / D.hbar : ℝ) : ℂ)) • H
  letI : SeminormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ε ε ℂ) :=
    Matrix.linftyOpNormedAlgebra
  have hAskew : Aᴴ = -A := by
    dsimp [A]
    rw [Matrix.conjTranspose_smul, hH]
    ext i j
    simp [Complex.conj_I]
    <;> ring
  have hunitary := finiteControlledExp_skewHermitian_unitary A hAskew
  have hgenComm : Commute A B := by
    dsimp [A]
    simp [Commute, SemiconjBy, hHB]
  have hUComm : U * B = B * U := by
    have h := hgenComm.exp_left ℂ
    change U * B = B * U at h
    exact h
  calc
    Uᴴ * B * U = Uᴴ * (B * U) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (U * B) := by rw [← hUComm]
    _ = (Uᴴ * U) * B := by rw [← Matrix.mul_assoc]
    _ = B := by rw [hunitary.1]; simp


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
