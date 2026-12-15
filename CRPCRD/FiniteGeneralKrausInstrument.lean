import Mathlib
import CRPCRD.FiniteGeneralMixedInstrument

/-!
# General finite-dimensional Kraus instruments

This module formalizes the arbitrary finite Kraus-family form in
Section 8, Proposition 8.20. Unlike the square-root POVM
specialization, each outcome may have an independent finite Kraus
index. It defines the selective mixed-state operation, its outcome
probability and conditional density state, and the nonselective
operation. Positivity of selective and nonselective outputs and
trace preservation of the total operation are proved from the
Kraus completeness relation.

The module is finite-dimensional. It does not claim an
infinite-dimensional trace-class extension. Complete positivity in
the fully ancilla-amplified sense and the unitary apparatus dilation
for an arbitrary multi-Kraus family are not claimed here. This code
has not been verified by a Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite Kraus instrument with outcome index κ and an
independent finite Kraus index α. -/
structure FiniteGeneralKrausInstrument where
  operators : κ → α → Matrix ι ι ℂ
  completeness :
    ∑ k, ∑ a, (operators k a)ᴴ * operators k a = 1

/-- The POVM effect associated with outcome k. -/
def finiteGeneralKrausInstrumentEffect
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) : Matrix ι ι ℂ :=
  ∑ a, (M.operators k a)ᴴ * M.operators k a

/-- The effects induced by a finite Kraus instrument sum to identity. -/
theorem finiteGeneralKrausInstrumentEffect_sum
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α)) :
    ∑ k, finiteGeneralKrausInstrumentEffect M k = 1 := by
  simpa [finiteGeneralKrausInstrumentEffect] using M.completeness

/-- The unnormalized selective output for outcome k, retaining all
Kraus branches belonging to that outcome. -/
def finiteGeneralKrausInstrumentSelectiveMatrix
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  ∑ a, M.operators k a * ρ.matrix * (M.operators k a)ᴴ

/-- Each selective mixed-state output is positive semidefinite. -/
theorem finiteGeneralKrausInstrumentSelectiveMatrix_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralKrausInstrumentSelectiveMatrix M k ρ) := by
  unfold finiteGeneralKrausInstrumentSelectiveMatrix
  have hsum : ∀ s : Finset α,
      Matrix.PosSemidef
        (∑ a in s, M.operators k a * ρ.matrix * (M.operators k a)ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (ρ.positive.mul_mul_conjTranspose_same
          (M.operators k a)).add ih
  exact hsum Finset.univ

/-- The outcome probability for an arbitrary finite Kraus
instrument, evaluated on a mixed density matrix. -/
def finiteGeneralKrausInstrumentOutcomeProbability
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) : ℝ :=
  (Matrix.trace (finiteGeneralKrausInstrumentSelectiveMatrix M k ρ)).re

/-- Every selective outcome probability is nonnegative. -/
theorem finiteGeneralKrausInstrumentOutcomeProbability_nonneg
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    0 ≤ finiteGeneralKrausInstrumentOutcomeProbability M k ρ :=
  finiteGeneralTrace_re_nonneg _
    (finiteGeneralKrausInstrumentSelectiveMatrix_posSemidef M k ρ)

/-- The selective output trace is the trace pairing with the
outcome effect, hence the mixed-state Born rule. -/
theorem finiteGeneralKrausInstrumentSelectiveMatrix_trace
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralKrausInstrumentSelectiveMatrix M k ρ) =
      Matrix.trace (ρ.matrix * finiteGeneralKrausInstrumentEffect M k) := by
  unfold finiteGeneralKrausInstrumentSelectiveMatrix
    finiteGeneralKrausInstrumentEffect
  rw [Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    Matrix.trace
        (M.operators k a * ρ.matrix * (M.operators k a)ᴴ) =
      Matrix.trace
        ((M.operators k a)ᴴ * (M.operators k a * ρ.matrix)) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace
        (ρ.matrix * ((M.operators k a)ᴴ * M.operators k a)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- The nonselective output sums all outcomes and all Kraus
branches. -/
def finiteGeneralKrausInstrumentNonselectiveMatrix
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  ∑ k, finiteGeneralKrausInstrumentSelectiveMatrix M k ρ

/-- The nonselective output remains positive semidefinite. -/
theorem finiteGeneralKrausInstrumentNonselectiveMatrix_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralKrausInstrumentNonselectiveMatrix M ρ) := by
  unfold finiteGeneralKrausInstrumentNonselectiveMatrix
  have hsum : ∀ s : Finset κ,
      Matrix.PosSemidef
        (∑ k in s, finiteGeneralKrausInstrumentSelectiveMatrix M k ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact (finiteGeneralKrausInstrumentSelectiveMatrix_posSemidef
          M k ρ).add ih
  exact hsum Finset.univ

/-- The nonselective Kraus operation preserves trace. This is the
trace-preserving part of Proposition 8.20 for an arbitrary finite
family Mₖα. -/
theorem finiteGeneralKrausInstrumentNonselectiveMatrix_trace
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralKrausInstrumentNonselectiveMatrix M ρ) =
      Matrix.trace ρ.matrix := by
  unfold finiteGeneralKrausInstrumentNonselectiveMatrix
  rw [Matrix.trace_sum]
  calc
    (∑ k, Matrix.trace
        (finiteGeneralKrausInstrumentSelectiveMatrix M k ρ)) =
      ∑ k, Matrix.trace
        (ρ.matrix * finiteGeneralKrausInstrumentEffect M k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact finiteGeneralKrausInstrumentSelectiveMatrix_trace M k ρ
    _ = Matrix.trace
        (ρ.matrix * (∑ k, finiteGeneralKrausInstrumentEffect M k)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace ρ.matrix := by
          rw [finiteGeneralKrausInstrumentEffect_sum, Matrix.mul_one]

/-- The total finite Kraus operation maps a density matrix to a
density matrix. -/
def finiteGeneralKrausInstrumentNonselectiveDensity
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (ρ : FiniteGeneralDensityState ι) : FiniteGeneralDensityState ι where
  matrix := finiteGeneralKrausInstrumentNonselectiveMatrix M ρ
  positive := finiteGeneralKrausInstrumentNonselectiveMatrix_posSemidef M ρ
  trace_one := by
    rw [finiteGeneralKrausInstrumentNonselectiveMatrix_trace]
    exact ρ.trace_one

/-- The normalized conditional mixed state after outcome k, when
that outcome has strictly positive probability. -/
def finiteGeneralKrausInstrumentConditionalDensity
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / finiteGeneralKrausInstrumentOutcomeProbability M k ρ : ℝ) : ℂ) •
      finiteGeneralKrausInstrumentSelectiveMatrix M k ρ
  positive := finitePosSemidef_ofReal_smul _
    (finiteGeneralKrausInstrumentSelectiveMatrix_posSemidef M k ρ) _
    (by positivity)
  trace_one := by
    have htrace :
        Matrix.trace (finiteGeneralKrausInstrumentSelectiveMatrix M k ρ) =
          (finiteGeneralKrausInstrumentOutcomeProbability M k ρ : ℂ) := by
      apply Complex.ext
      · rfl
      · exact finiteGeneralTrace_im_eq_zero _
          (finiteGeneralKrausInstrumentSelectiveMatrix_posSemidef M k ρ)
    rw [Matrix.trace_smul, htrace]
    simp [finiteGeneralKrausInstrumentOutcomeProbability, hp.ne']

end

end CRPCRD
