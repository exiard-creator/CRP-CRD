import Mathlib
import CRPCRD.FiniteDensityAffineExtension

/-!
# Operator-level compatibility of affine shifts

A shift witness records a density state whose affine rescaling gives
a prescribed trace-one Hermitian matrix A. This module proves that
any two such witnesses are related by the binary density mixture
required by the shift-independence calculation, and hence give the
same corrected readout value.

The existence of a shift witness for every Hermitian trace-one matrix
is not proved here. Consequently this module does not yet define an
unconditional extension on the entire trace-one Hermitian hyperplane,
nor a real-linear functional on all Hermitian matrices.

No existing definitions or claims are modified. The code is
unverified pending a local Lean 4.19.0 / Mathlib 4.19.0 build.
The user-managed error/ directory is not part of this change.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equality of density states follows from equality of their
underlying matrices; the remaining structure fields are proofs. -/
private theorem finiteGeneralDensityState_ext
    {ρ σ : FiniteGeneralDensityState ι}
    (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ with
  | mk ρ hρ htρ =>
    cases σ with
    | mk σ hσ htσ =>
      dsimp at h
      cases h
      rfl


/-- A density-state witness for a nonnegative affine shift of a
trace-one Hermitian matrix A, relative to a fixed density state τ
and positive dimension parameter n. -/
structure FiniteDensityAffineShiftWitness
    (A : Matrix ι ι ℂ)
    (τ : FiniteGeneralDensityState ι)
    (n : ℝ) where
  shift : ℝ
  state : FiniteGeneralDensityState ι
  shift_nonneg : 0 ≤ shift
  denominator_pos : 0 < 1 + n * shift
  shift_equation :
    A =
      ((1 + n * shift : ℝ) : ℂ) • state.matrix -
        ((n * shift : ℝ) : ℂ) • τ.matrix

/-- The corrected affine readout value computed from one admissible
shift witness. -/
def finiteDensityAffineShiftWitnessValue
    (R : FiniteDensityDomainAffineReadout ι)
    (τ : FiniteGeneralDensityState ι) (n : ℝ)
    {A : Matrix ι ι ℂ}
    (W : FiniteDensityAffineShiftWitness A τ n) : ℝ :=
  (1 + n * W.shift) * R.value W.state -
    n * W.shift * R.value τ

/-- The two shifted density states satisfy the binary-mixture
relation obtained by solving their common operator shift equation. -/
theorem finiteDensityAffineShiftWitness_mixture
    {A : Matrix ι ι ℂ}
    (τ : FiniteGeneralDensityState ι) (n : ℝ) (hn : 0 < n)
    (Ws Wt : FiniteDensityAffineShiftWitness A τ n)
    (hts : Wt.shift ≤ Ws.shift) :
    Ws.state =
      finiteDensityConvexMix Wt.state τ
        ((1 + n * Wt.shift) / (1 + n * Ws.shift))
        (by
          apply div_nonneg
          · positivity
          · exact le_of_lt Ws.denominator_pos)
        (by
          apply (div_le_one Ws.denominator_pos).2
          nlinarith [hn, Wt.shift_nonneg, Ws.shift_nonneg, hts]) := by
  have hshift :
      ((1 + n * Ws.shift : ℝ) : ℂ) • Ws.state.matrix -
          ((n * Ws.shift : ℝ) : ℂ) • τ.matrix =
        ((1 + n * Wt.shift : ℝ) : ℂ) • Wt.state.matrix -
          ((n * Wt.shift : ℝ) : ℂ) • τ.matrix :=
    Ws.shift_equation.symm.trans Wt.shift_equation
  apply finiteGeneralDensityState_ext
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hshift
  simp only [Matrix.sub_apply, Matrix.smul_apply] at hij
  simp only [finiteDensityConvexMix, Matrix.add_apply,
    Matrix.smul_apply]
  have hden : (1 + n * Ws.shift : ℝ) ≠ 0 :=
    ne_of_gt Ws.denominator_pos
  push_cast
  field_simp [hden]
  linear_combination hij

/-- Any two admissible nonnegative shifts of the same operator give
the same corrected affine readout value. The binary-mixture premise
is derived from the two operator shift equations rather than supplied
separately. -/
theorem finiteDensityAffineShiftWitnessValue_independent
    (R : FiniteDensityDomainAffineReadout ι)
    {A : Matrix ι ι ℂ}
    (τ : FiniteGeneralDensityState ι) (n : ℝ) (hn : 0 < n)
    (Ws Wt : FiniteDensityAffineShiftWitness A τ n)
    (hts : Wt.shift ≤ Ws.shift) :
    finiteDensityAffineShiftWitnessValue R τ n Ws =
      finiteDensityAffineShiftWitnessValue R τ n Wt := by
  have hrel := finiteDensityAffineShiftWitness_mixture τ n hn Ws Wt hts
  simpa [finiteDensityAffineShiftWitnessValue,
    finiteDensityAffineShiftValue] using
    finiteDensityAffineShiftValue_independent
      R τ Ws.state Wt.state n Ws.shift Wt.shift hn
      Wt.shift_nonneg hts hrel

end

end CRPCRD
