import Mathlib
import CRPCRD.FiniteGeneralQuantumMeasurement

/-!
# Finite-dimensional affine quantum readouts and effect representation

This module addresses the finite-dimensional matrix core of Section 8,
Theorem 8.17 and Corollary 8.18 of "Complementary Relational Dynamics
and Three-Dimensional Closure".

A readout is represented together with its complex-linear extension
from the Hermitian matrix space to all matrices. Its star-compatibility
and pure-state probability bounds are explicit hypotheses. The module
constructs the representing matrix from the values on matrix units,
proves the trace-pairing representation, and records the polarization
identity showing that pure rank-one restrictions determine all matrix
coefficients uniquely.

This does not yet prove that every abstract affine function defined
only on trace-one density matrices admits such a complex-linear
extension. That affine-extension lemma is a remaining obligation
before claiming the unrestricted formulation of Theorem 8.17.
All matrices are finite-dimensional. No infinite-dimensional result
is included. This module has not been checked by a Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite-dimensional density matrix. -/
structure FiniteGeneralDensityState (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  matrix : Matrix ι ι ℂ
  positive : Matrix.PosSemidef matrix
  trace_one : Matrix.trace matrix = 1

/-- A complex-linear extension of a scalar probability readout.
The star law makes its restriction to Hermitian matrices real.
The pure-state bounds encode positivity and normalization. -/
structure FiniteAffineQuantumReadout (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  functional : Matrix ι ι ℂ →ₗ[ℂ] ℂ
  star_compatible : ∀ A, functional Aᴴ = star (functional A)
  pure_nonneg : ∀ ψ : ι → ℂ,
    0 ≤ functional (Matrix.vecMulVec ψ (star ψ))
  pure_le_normSq : ∀ ψ : ι → ℂ,
    functional (Matrix.vecMulVec ψ (star ψ)) ≤
      dotProduct (star ψ) ψ

/-- The readout value on a density matrix. -/
def finiteAffineQuantumReadoutValue
    (R : FiniteAffineQuantumReadout ι)
    (ρ : FiniteGeneralDensityState ι) : ℝ :=
  (R.functional ρ.matrix).re

/-- The linear extension is real-valued on Hermitian matrices. -/
theorem finiteAffineQuantumReadout_real_on_hermitian
    (R : FiniteAffineQuantumReadout ι)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (R.functional A).im = 0 := by
  have h := R.star_compatible A
  rw [hA.eq] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The density-state readout is affine under real convex mixtures.
The matrix on the right is the corresponding convex mixture. -/
theorem finiteAffineQuantumReadout_affine
    (R : FiniteAffineQuantumReadout ι)
    (ρ σ : FiniteGeneralDensityState ι) (t : ℝ) :
    (R.functional ((t : ℂ) • ρ.matrix +
      ((1 - t : ℝ) : ℂ) • σ.matrix)).re =
      t * (R.functional ρ.matrix).re +
        (1 - t) * (R.functional σ.matrix).re := by
  simp [map_add, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Matrix reconstructed from the linear readout on matrix units.
The transposed matrix-unit index is chosen for the trace pairing
Tr(A E). -/
def finiteAffineReadoutEffect
    (R : FiniteAffineQuantumReadout ι) : Matrix ι ι ℂ :=
  fun i j => R.functional (Matrix.stdBasisMatrix j i 1)

/-- The linear readout is exactly the trace pairing with its
reconstructed matrix. -/
theorem finiteAffineReadout_trace_representation
    (R : FiniteAffineQuantumReadout ι) (A : Matrix ι ι ℂ) :
    R.functional A =
      Matrix.trace (A * finiteAffineReadoutEffect R) := by
  calc
    R.functional A =
        R.functional
          (∑ i, ∑ j, Matrix.stdBasisMatrix i j (A i j)) := by
            exact congrArg R.functional (Matrix.matrix_eq_sum_stdBasisMatrix A)
    _ = ∑ i, ∑ j, R.functional
          (Matrix.stdBasisMatrix i j (A i j)) := by
            simp only [map_sum]
    _ = ∑ i, ∑ j, A i j *
          R.functional (Matrix.stdBasisMatrix i j 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            have hunit :
                Matrix.stdBasisMatrix i j (A i j) =
                  (A i j) • Matrix.stdBasisMatrix i j 1 := by
              ext a b
              simp [Matrix.stdBasisMatrix, Pi.single_apply]
            rw [hunit, map_smul]
            simp only [smul_eq_mul]
    _ = Matrix.trace (A * finiteAffineReadoutEffect R) := by
      simp [Matrix.trace, Matrix.mul_apply, finiteAffineReadoutEffect, Finset.mul_sum]

/-- The representing matrix is Hermitian, as forced by
star-compatibility of the scalar readout. -/
theorem finiteAffineReadoutEffect_isHermitian
    (R : FiniteAffineQuantumReadout ι) :
    (finiteAffineReadoutEffect R).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (R.functional (Matrix.stdBasisMatrix i j 1)) =
    R.functional (Matrix.stdBasisMatrix j i 1)
  have h := R.star_compatible (Matrix.stdBasisMatrix i j 1)
  have hmat :
      (Matrix.stdBasisMatrix i j (1 : ℂ))ᴴ =
        Matrix.stdBasisMatrix j i 1 := by
    ext a b
    simp [Matrix.conjTranspose, Matrix.stdBasisMatrix, and_comm]
  rw [hmat] at h
  exact h.symm

/-- The trace pairing with a rank-one pure-state matrix is the
quadratic Born expression. -/
theorem finiteTrace_rankOne_mul
    (E : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    Matrix.trace (Matrix.vecMulVec ψ (star ψ) * E) =
      dotProduct (star ψ) (E *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec,
    Matrix.mulVec, dotProduct]
  calc
    (∑ i, ∑ j, ψ i * star ψ j * E j i) =
        ∑ i, ∑ j, star ψ i * E i j * ψ j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ∑ i, star ψ i * (∑ j, E i j * ψ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

/-- Pure-state restrictions of the affine readout are exactly the
quadratic form of its reconstructed effect. -/
theorem finiteAffineReadout_pure_trace
    (R : FiniteAffineQuantumReadout ι) (ψ : ι → ℂ) :
    R.functional (Matrix.vecMulVec ψ (star ψ)) =
      dotProduct (star ψ) (finiteAffineReadoutEffect R *ᵥ ψ) := by
  rw [finiteAffineReadout_trace_representation]
  exact finiteTrace_rankOne_mul _ _

/-- The reconstructed matrix is positive semidefinite. -/
theorem finiteAffineReadoutEffect_posSemidef
    (R : FiniteAffineQuantumReadout ι) :
    Matrix.PosSemidef (finiteAffineReadoutEffect R) := by
  refine ⟨finiteAffineReadoutEffect_isHermitian R, ?_⟩
  intro ψ
  have h := R.pure_nonneg ψ
  rw [finiteAffineReadout_pure_trace] at h
  exact h

/-- The complement of the reconstructed effect is positive
semidefinite, so the matrix is a Hermitian effect. -/
theorem finiteAffineReadoutEffect_complement_posSemidef
    (R : FiniteAffineQuantumReadout ι) :
    Matrix.PosSemidef (1 - finiteAffineReadoutEffect R) := by
  refine ⟨Matrix.isHermitian_one.sub
    (finiteAffineReadoutEffect_isHermitian R), ?_⟩
  intro ψ
  have h := R.pure_le_normSq ψ
  rw [finiteAffineReadout_pure_trace] at h
  have hmul :
      (1 - finiteAffineReadoutEffect R) *ᵥ ψ =
        ψ - finiteAffineReadoutEffect R *ᵥ ψ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.one_apply]
    calc
      ψ i - ∑ x, finiteAffineReadoutEffect R i x * ψ x =
          (∑ x, (if i = x then (1 : ℂ) else 0) * ψ x) -
            ∑ x, finiteAffineReadoutEffect R i x * ψ x := by
              congr 1
              simp [Finset.sum_ite_eq', eq_comm]
      _ = ∑ x, (if i = x then (1 : ℂ) else 0) * ψ x -
            ∑ x, finiteAffineReadoutEffect R i x * ψ x := by
              rw [Finset.sum_sub_distrib]
              apply congrArg₂ (fun p q => p - q)
              · rfl
              · rfl
      _ = ∑ x, ((if i = x then (1 : ℂ) else 0) -
            finiteAffineReadoutEffect R i x) * ψ x := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [sub_mul]
  have hsub :
      dotProduct (star ψ)
        ((1 - finiteAffineReadoutEffect R) *ᵥ ψ) =
      dotProduct (star ψ) ψ -
        dotProduct (star ψ) (finiteAffineReadoutEffect R *ᵥ ψ) := by
    rw [hmul]
    simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  exact sub_nonneg.mpr h

/-- The reconstructed effect packages as a general finite Hermitian
effect. -/
def finiteAffineReadout_asEffect
    (R : FiniteAffineQuantumReadout ι) :
    FiniteHermitianEffect ι where
  toMatrix := finiteAffineReadoutEffect R
  positive := finiteAffineReadoutEffect_posSemidef R
  complement_positive :=
    finiteAffineReadoutEffect_complement_posSemidef R


/-- The real part of the trace of a positive-semidefinite complex
matrix is nonnegative, by testing its quadratic form on basis vectors. -/
theorem finiteAffineTrace_re_nonneg
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    0 ≤ (Matrix.trace A).re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i hi
  have h := hA.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Every density-state value of a finite affine readout is a
probability in [0,1]. The lower and upper bounds follow by applying
trace positivity to E and I−E, respectively. -/
theorem finiteAffineQuantumReadoutValue_mem_Icc
    (R : FiniteAffineQuantumReadout ι)
    (ρ : FiniteGeneralDensityState ι) :
    finiteAffineQuantumReadoutValue R ρ ∈ Set.Icc (0 : ℝ) 1 := by
  let E := finiteAffineReadoutEffect R
  let S := (finiteAffineReadoutEffect_posSemidef R).sqrt
  have hSρS : Matrix.PosSemidef (S * ρ.matrix * S) := by
    have h := ρ.positive.mul_mul_conjTranspose_same S
    simpa [S, (finiteAffineReadoutEffect_posSemidef R).posSemidef_sqrt.isHermitian.eq]
      using h
  have hLower : 0 ≤ (Matrix.trace (ρ.matrix * E)).re := by
    have htrace :
        Matrix.trace (ρ.matrix * E) =
          Matrix.trace (S * ρ.matrix * S) := by
      calc
        Matrix.trace (ρ.matrix * E) =
            Matrix.trace (ρ.matrix * (S * S)) := by
              simp [E, S, (finiteAffineReadoutEffect_posSemidef R).sqrt_mul_self]
        _ = Matrix.trace ((ρ.matrix * S) * S) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace (S * (ρ.matrix * S)) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (S * ρ.matrix * S) := by
              simp [Matrix.mul_assoc]
    rw [htrace]
    exact finiteAffineTrace_re_nonneg _ hSρS
  have hCompS :
      Matrix.PosSemidef
        (((finiteAffineReadoutEffect_complement_posSemidef R).sqrt) *
          ρ.matrix *
          ((finiteAffineReadoutEffect_complement_posSemidef R).sqrt)) := by
    have h := ρ.positive.mul_mul_conjTranspose_same
      (finiteAffineReadoutEffect_complement_posSemidef R).sqrt
    simpa [(finiteAffineReadoutEffect_complement_posSemidef R).posSemidef_sqrt.isHermitian.eq]
      using h
  have hUpperTrace :
      0 ≤ (Matrix.trace (ρ.matrix * (1 - E))).re := by
    have htrace :
        Matrix.trace (ρ.matrix * (1 - E)) =
          Matrix.trace
            (((finiteAffineReadoutEffect_complement_posSemidef R).sqrt) *
              ρ.matrix *
              ((finiteAffineReadoutEffect_complement_posSemidef R).sqrt)) := by
      calc
        Matrix.trace (ρ.matrix * (1 - E)) =
            Matrix.trace
              (ρ.matrix *
                ((finiteAffineReadoutEffect_complement_posSemidef R).sqrt *
                  (finiteAffineReadoutEffect_complement_posSemidef R).sqrt)) := by
                    simp [E, (finiteAffineReadoutEffect_complement_posSemidef R).sqrt_mul_self]
        _ = Matrix.trace
              ((ρ.matrix *
                (finiteAffineReadoutEffect_complement_posSemidef R).sqrt) *
                (finiteAffineReadoutEffect_complement_posSemidef R).sqrt) := by
                    simp [Matrix.mul_assoc]
        _ = Matrix.trace
              (((finiteAffineReadoutEffect_complement_posSemidef R).sqrt) *
                (ρ.matrix *
                  (finiteAffineReadoutEffect_complement_posSemidef R).sqrt)) :=
                    Matrix.trace_mul_comm _ _
        _ = Matrix.trace
              (((finiteAffineReadoutEffect_complement_posSemidef R).sqrt) *
                ρ.matrix *
                ((finiteAffineReadoutEffect_complement_posSemidef R).sqrt)) := by
                    simp [Matrix.mul_assoc]
    rw [htrace]
    exact finiteAffineTrace_re_nonneg _ hCompS
  have hValue :
      finiteAffineQuantumReadoutValue R ρ =
        (Matrix.trace (ρ.matrix * E)).re := by
    simp [finiteAffineQuantumReadoutValue, E,
      finiteAffineReadout_trace_representation]
  have hUpper :
      (Matrix.trace (ρ.matrix * (1 - E))).re =
        1 - finiteAffineQuantumReadoutValue R ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re, hValue, ρ.trace_one]
    simp
  constructor
  · rw [hValue]
    exact hLower
  · have hprob : 0 ≤ 1 - finiteAffineQuantumReadoutValue R ρ := by
      rw [← hUpper]
      exact hUpperTrace
    linarith

/-- The real polarization difference of two rank-one matrices.
This identity is stated for arbitrary vectors, so the basis-vector
polarization below does not need a coordinate-by-coordinate split. -/
theorem finiteVecMulVec_real_polarization
    (u v : ι → ℂ) :
    Matrix.vecMulVec (u + v) (star (u + v)) -
      Matrix.vecMulVec (u - v) (star (u - v)) =
      (2 : ℂ) •
        (Matrix.vecMulVec u (star v) +
          Matrix.vecMulVec v (star u)) := by
  ext a b
  simp [Matrix.vecMulVec, Pi.add_apply, Pi.sub_apply,
    star_add, star_sub]
  ring

/-- The phase-shifted polarization difference isolates the
antisymmetric cross term. -/
theorem finiteVecMulVec_phase_polarization
    (u v : ι → ℂ) :
    Matrix.vecMulVec (u + Complex.I • v)
        (star (u + Complex.I • v)) -
      Matrix.vecMulVec (u - Complex.I • v)
        (star (u - Complex.I • v)) =
      (2 * Complex.I : ℂ) •
        (Matrix.vecMulVec v (star u) -
          Matrix.vecMulVec u (star v)) := by
  ext a b
  simp [Matrix.vecMulVec, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, Complex.conj_I, star_add, star_sub, star_mul]
  ring

/-- Polarization identity: every complex matrix unit is a linear
combination of four rank-one pure-state matrices. The proof first
establishes the two vector-level polarization identities and then
specializes them to coordinate vectors. -/
theorem finiteMatrixUnit_polarization
    (i j : ι) :
    Matrix.stdBasisMatrix i j 1 =
      (1 / 4 : ℂ) •
        ((Matrix.vecMulVec
            ((Pi.single i (1 : ℂ) : ι → ℂ) + (Pi.single j (1 : ℂ) : ι → ℂ))
            (star ((Pi.single i (1 : ℂ) : ι → ℂ) + (Pi.single j (1 : ℂ) : ι → ℂ))) -
          Matrix.vecMulVec
            ((Pi.single i (1 : ℂ) : ι → ℂ) - (Pi.single j (1 : ℂ) : ι → ℂ))
            (star ((Pi.single i (1 : ℂ) : ι → ℂ) - (Pi.single j (1 : ℂ) : ι → ℂ)))) +
          Complex.I •
            (Matrix.vecMulVec
              ((Pi.single i (1 : ℂ) : ι → ℂ) + Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))
              (star ((Pi.single i (1 : ℂ) : ι → ℂ) + Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))) -
            Matrix.vecMulVec
              ((Pi.single i (1 : ℂ) : ι → ℂ) - Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))
              (star ((Pi.single i (1 : ℂ) : ι → ℂ) - Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))))) := by
  let ei : ι → ℂ := Pi.single i 1
  let ej : ι → ℂ := Pi.single j 1
  rw [finiteVecMulVec_real_polarization,
    finiteVecMulVec_phase_polarization]
  by_cases hij : i = j
  · subst j
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
          Pi.single_apply, Complex.I_sq]
        <;> ring
      · have hbi : i ≠ b := Ne.symm hb
        simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
          Pi.single_apply, hb, hbi, Complex.I_sq]
        <;> ring
    · have hai : i ≠ a := Ne.symm ha
      by_cases hb : b = i
      · subst b
        simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
          Pi.single_apply, ha, hai, Complex.I_sq]
        <;> ring
      · have hbi : i ≠ b := Ne.symm hb
        simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
          Pi.single_apply, ha, hai, hb, hbi, Complex.I_sq]
        <;> ring
  · have hji : j ≠ i := Ne.symm hij
    ext a b
    by_cases hai : a = i
    · subst a
      by_cases hbi : b = i
      · subst b
        simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
          Pi.single_apply, hij, hji, Complex.I_sq]
        <;> ring
      · by_cases hbj : b = j
        · subst b
          simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
            Pi.single_apply, hij, hji, Complex.I_sq]
          <;> ring
        · simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
            Pi.single_apply, hbi, hbj, hij, hji, Complex.I_sq]
          <;> ring
    · by_cases haj : a = j
      · subst a
        by_cases hbi : b = i
        · subst b
          simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
            Pi.single_apply, hij, hji, Complex.I_sq]
          <;> ring
        · by_cases hbj : b = j
          · subst b
            simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
              Pi.single_apply, hij, hji, Complex.I_sq]
            <;> ring
          · simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
              Pi.single_apply, hbi, hbj, hij, hji, Complex.I_sq]
            <;> ring
      · by_cases hbi : b = i
        · subst b
          simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
            Pi.single_apply, hai, haj, hij, hji, Complex.I_sq]
          <;> ring
        · by_cases hbj : b = j
          · subst b
            simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
              Pi.single_apply, hai, haj, hij, hji, Complex.I_sq]
            <;> ring
          · simp [Matrix.vecMulVec, Matrix.stdBasisMatrix, ei, ej,
              Pi.single_apply, hai, haj, hbi, hbj, hij, hji,
              Complex.I_sq]
            <;> ring


/-- Two complex-linear readouts agreeing on every pure rank-one
projector agree on every matrix. This is the finite-dimensional
polarization/linear-span uniqueness step. -/
theorem finiteAffineReadout_functional_unique_of_pure
    (R S : FiniteAffineQuantumReadout ι)
    (h : ∀ ψ : ι → ℂ,
      R.functional (Matrix.vecMulVec ψ (star ψ)) =
        S.functional (Matrix.vecMulVec ψ (star ψ))) :
    R.functional = S.functional := by
  apply LinearMap.ext
  intro A
  have hA := Matrix.matrix_eq_sum_stdBasisMatrix A
  rw [hA]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hb :
      R.functional (Matrix.stdBasisMatrix i j 1) =
        S.functional (Matrix.stdBasisMatrix i j 1) := by
    rw [finiteMatrixUnit_polarization]
    have h₁ := h (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
    have h₂ := h (Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ))
    have h₃ := h ((Pi.single i (1 : ℂ) : ι → ℂ) +
      Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))
    have h₄ := h ((Pi.single i (1 : ℂ) : ι → ℂ) -
      Complex.I • (Pi.single j (1 : ℂ) : ι → ℂ))
    simp only [map_smul, map_add, map_sub, smul_eq_mul]
    linear_combination (1 / 4 : ℂ) * h₁ -
      (1 / 4 : ℂ) * h₂ + (Complex.I / 4) * h₃ -
      (Complex.I / 4) * h₄
  have hunit :
      Matrix.stdBasisMatrix i j (A i j) =
        (A i j) • Matrix.stdBasisMatrix i j 1 := by
    ext a b
    simp [Matrix.stdBasisMatrix, Pi.single_apply]
  rw [hunit]
  simp only [map_smul, hb, smul_eq_mul]


/-- The mixed-state scalar readout is the real trace pairing
Tr(ρE) with the reconstructed effect. -/
theorem finiteAffineQuantumReadoutValue_eq_trace
    (R : FiniteAffineQuantumReadout ι)
    (ρ : FiniteGeneralDensityState ι) :
    finiteAffineQuantumReadoutValue R ρ =
      (Matrix.trace
        (ρ.matrix * finiteAffineReadoutEffect R)).re := by
  simp [finiteAffineQuantumReadoutValue,
    finiteAffineReadout_trace_representation]

/-- Uniqueness of the representing Hermitian effect from its
restriction to all pure rank-one states. The polarization identity
recovers each off-diagonal matrix unit. -/
theorem finiteAffineReadoutEffect_unique_of_pure
    (R S : FiniteAffineQuantumReadout ι)
    (h : ∀ ψ : ι → ℂ,
      R.functional (Matrix.vecMulVec ψ (star ψ)) =
        S.functional (Matrix.vecMulVec ψ (star ψ))) :
    finiteAffineReadoutEffect R = finiteAffineReadoutEffect S := by
  have hfun := finiteAffineReadout_functional_unique_of_pure R S h
  ext i j
  simp [finiteAffineReadoutEffect, hfun]

end

end CRPCRD
