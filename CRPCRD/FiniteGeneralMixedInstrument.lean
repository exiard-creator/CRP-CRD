import Mathlib
import CRPCRD.FiniteGeneralQuantumMeasurement
import CRPCRD.FiniteAffineQuantumReadout

/-!
# General finite-dimensional mixed-state measurement instruments

This module formalizes the finite-dimensional mixed-state extension
of Section 8, Theorem 8.19 and Proposition 8.20. For the square-root
Kraus family of a finite POVM it defines the selective map
ρ ↦ Kₖ ρ Kₖ†, proves positivity, identifies its trace with the
outcome probability, constructs the normalized conditional density
matrix for positive-probability outcomes, and proves trace preservation
of the nonselective sum.

The module is finite-dimensional and uses matrix trace only. It does
not assert an infinite-dimensional trace-class or measure-theoretic
extension. The code has not been verified by the pinned Lean build.
-/ 

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The selective, unnormalized mixed-state output for outcome k. -/
def finiteGeneralSelectiveMatrix
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  finiteGeneralPOVMKraus M k * ρ.matrix *
    (finiteGeneralPOVMKraus M k)ᴴ

/-- Selective Kraus update preserves positive semidefiniteness. -/
theorem finiteGeneralSelectiveMatrix_posSemidef
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralSelectiveMatrix M k ρ) :=
  ρ.positive.mul_mul_conjTranspose_same
    (finiteGeneralPOVMKraus M k)

/-- Trace of a positive-semidefinite matrix is real. -/
theorem finiteGeneralTrace_im_eq_zero
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    (Matrix.trace A).im = 0 := by
  have htrace := Matrix.trace_conjTranspose A
  rw [hA.isHermitian.eq] at htrace
  exact Complex.conj_eq_iff_im.mp htrace.symm

/-- Trace of a positive-semidefinite matrix is nonnegative. -/
theorem finiteGeneralTrace_re_nonneg
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    0 ≤ (Matrix.trace A).re := by
  rw [Matrix.trace]
  apply Finset.sum_nonneg
  intro i hi
  have h := hA.re_dotProduct_nonneg (Pi.single i 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- The scalar probability of outcome k on a mixed density matrix. -/
def finiteGeneralMixedOutcomeProbability
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) : ℝ :=
  (Matrix.trace (finiteGeneralSelectiveMatrix M k ρ)).re

/-- The mixed-state outcome probability is nonnegative. -/
theorem finiteGeneralMixedOutcomeProbability_nonneg
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ finiteGeneralMixedOutcomeProbability M k ρ :=
  finiteGeneralTrace_re_nonneg _ (finiteGeneralSelectiveMatrix_posSemidef M k ρ)

/-- The trace of the selective output is the real probability,
embedded into ℂ. -/
theorem finiteGeneralSelectiveMatrix_trace
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralSelectiveMatrix M k ρ) =
      (finiteGeneralMixedOutcomeProbability M k ρ : ℂ) := by
  apply Complex.ext
  · rfl
  · exact finiteGeneralTrace_im_eq_zero _

/-- The selective trace equals Tr(ρ Eₖ), the general mixed-state
Born rule for the corresponding POVM effect. -/
theorem finiteGeneralSelectiveMatrix_trace_eq_effect
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralSelectiveMatrix M k ρ) =
      Matrix.trace (ρ.matrix * M.effects k) := by
  unfold finiteGeneralSelectiveMatrix
  calc
    Matrix.trace
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace
        ((finiteGeneralPOVMKraus M k)ᴴ *
          (finiteGeneralPOVMKraus M k * ρ.matrix)) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace
        (ρ.matrix *
          ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace (ρ.matrix * M.effects k) := by
          rw [(M.effects_positive k).sqrt.isHermitian,
            (M.effects_positive k).sqrt_mul_self]


/-- The scalar mixed-state outcome probability is exactly the real
part of the general Born trace Tr(ρEₖ). -/
theorem finiteGeneralMixedOutcomeProbability_eq_effectTrace
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralMixedOutcomeProbability M k ρ =
      (Matrix.trace (ρ.matrix * M.effects k)).re := by
  unfold finiteGeneralMixedOutcomeProbability
  rw [← finiteGeneralSelectiveMatrix_trace_eq_effect]

/-- The nonselective mixed-state output, summing all outcomes. -/
def finiteGeneralNonselectiveMatrix
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  ∑ k, finiteGeneralSelectiveMatrix M k ρ

/-- The nonselective map preserves positive semidefiniteness. -/
theorem finiteGeneralNonselectiveMatrix_posSemidef
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralNonselectiveMatrix M ρ) := by
  unfold finiteGeneralNonselectiveMatrix
  have hsum : ∀ s : Finset κ,
      Matrix.PosSemidef (∑ k in s, finiteGeneralSelectiveMatrix M k ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (finiteGeneralSelectiveMatrix_posSemidef M a ρ).add ih
  exact hsum Finset.univ

/-- The trace of the nonselective output equals the input trace:
the Kraus completeness relation gives trace preservation. -/
theorem finiteGeneralNonselectiveMatrix_trace
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralNonselectiveMatrix M ρ) =
      Matrix.trace ρ.matrix := by
  unfold finiteGeneralNonselectiveMatrix
  rw [Matrix.trace_sum]
  calc
    (∑ k, Matrix.trace
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          (finiteGeneralPOVMKraus M k)ᴴ)) =
      ∑ k, Matrix.trace
        (ρ.matrix *
          ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc,
                Matrix.trace_mul_comm]
    _ = Matrix.trace
        (ρ.matrix *
          (∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace ρ.matrix := by
          rw [finiteGeneralPOVMKraus_completeness, mul_one]

/-- The nonselective output of a density matrix is again a density
matrix; this is the trace-preserving instrument theorem. -/
def finiteGeneralNonselectiveDensity
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) : FiniteGeneralDensityState ι where
  matrix := finiteGeneralNonselectiveMatrix M ρ
  positive := finiteGeneralNonselectiveMatrix_posSemidef M ρ
  trace_one := by
    rw [finiteGeneralNonselectiveMatrix_trace]
    exact ρ.trace_one

/-- A positive real scalar multiple preserves positive
semidefiniteness of a complex matrix. -/
theorem finitePosSemidef_ofReal_smul
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A)
    (r : ℝ) (hr : 0 ≤ r) :
    Matrix.PosSemidef ((r : ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [Matrix.smul_apply, Complex.conj_ofReal, hA.isHermitian.apply]
  · intro ψ
    simp only [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg (Complex.ofReal_nonneg.mpr hr) (hA.2 ψ)

/-- Normalized conditional mixed state for a strictly positive
outcome probability. -/
def finiteGeneralConditionalDensity
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability M k ρ) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / finiteGeneralMixedOutcomeProbability M k ρ : ℝ) : ℂ) •
      finiteGeneralSelectiveMatrix M k ρ
  positive := finitePosSemidef_ofReal_smul _ 
    (finiteGeneralSelectiveMatrix_posSemidef M k ρ) _ (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, finiteGeneralSelectiveMatrix_trace]
    simp [finiteGeneralMixedOutcomeProbability, hp.ne']

/-- The conditional mixed state has trace one, while its outcome
probability remains a separate scalar readout. -/
theorem finiteGeneralConditionalDensity_trace_one
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability M k ρ) :
    Matrix.trace (finiteGeneralConditionalDensity M k ρ hp).matrix = 1 :=
  (finiteGeneralConditionalDensity M k ρ hp).trace_one

end

end CRPCRD
