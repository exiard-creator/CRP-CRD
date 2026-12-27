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
infinite-dimensional trace-class extension. Complete positivity is proved by checking every finite ancilla amplification in Kraus form.
The unitary apparatus dilation for an arbitrary multi-Kraus family remains an open extension step. This code
has not been verified by a Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder
open Kronecker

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


/-- The nonselective Kraus map on an arbitrary complex matrix,
without imposing positivity or trace normalization on the input. -/
def finiteGeneralKrausInstrumentApply
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, ∑ a, M.operators k a * X * (M.operators k a)ᴴ

/-- The Heisenberg-picture map dual to the nonselective
Schrödinger-picture Kraus map, acting on arbitrary complex matrices. -/
def finiteGeneralKrausInstrumentHeisenbergApply
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, ∑ a, (M.operators k a)ᴴ * Y * M.operators k a

/-- Finite-dimensional Schrödinger-Heisenberg duality for a general
multi-Kraus instrument. For arbitrary complex input and observable
matrices, the trace pairing is preserved by passing to the adjoint
Kraus map; neither matrix is required to be positive or normalized. -/
theorem finiteGeneralKrausInstrumentApply_trace_pairing
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (X Y : Matrix ι ι ℂ) :
    Matrix.trace (Y * finiteGeneralKrausInstrumentApply M X) =
      Matrix.trace (finiteGeneralKrausInstrumentHeisenbergApply M Y * X) := by
  unfold finiteGeneralKrausInstrumentApply
    finiteGeneralKrausInstrumentHeisenbergApply
  calc
    Matrix.trace (Y * (∑ k, ∑ a,
        M.operators k a * X * (M.operators k a)ᴴ)) =
      ∑ k, Matrix.trace (Y * (∑ a,
        M.operators k a * X * (M.operators k a)ᴴ)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ k, ∑ a, Matrix.trace
        (Y * (M.operators k a * X * (M.operators k a)ᴴ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ k, ∑ a, Matrix.trace
        ((M.operators k a)ᴴ * Y * M.operators k a * X) := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro a ha
          calc
            Matrix.trace
                (Y * (M.operators k a * X * (M.operators k a)ᴴ)) =
              Matrix.trace
                ((Y * (M.operators k a * X)) *
                  (M.operators k a)ᴴ) := by
                    rw [← Matrix.mul_assoc]
            _ = Matrix.trace
                ((M.operators k a)ᴴ *
                  (Y * (M.operators k a * X))) := by
                    rw [Matrix.trace_mul_comm]
            _ = Matrix.trace
                ((M.operators k a)ᴴ * Y * M.operators k a * X) := by
                    simp only [Matrix.mul_assoc]
    _ = Matrix.trace
        ((∑ k, ∑ a,
          (M.operators k a)ᴴ * Y * M.operators k a) * X) := by
            rw [Matrix.sum_mul, Matrix.trace_sum]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Matrix.sum_mul, Matrix.trace_sum]

/-- The Heisenberg-picture map is unital by the instrument's
Kraus-completeness identity. -/
theorem finiteGeneralKrausInstrumentHeisenbergApply_one
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α)) :
    finiteGeneralKrausInstrumentHeisenbergApply M 1 = 1 := by
  simp [finiteGeneralKrausInstrumentHeisenbergApply, M.completeness]

/-- The Heisenberg-picture Kraus map amplified by an identity
channel on an arbitrary finite ancilla. The Kraus operators act by
their adjoints on the observable side. -/
def finiteGeneralKrausInstrumentHeisenbergAmplification
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (ι × β) (ι × β) ℂ) :
    Matrix (ι × β) (ι × β) ℂ :=
  ∑ k, ∑ a,
    (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
      (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ

/-- The Heisenberg-picture map of a finite multi-Kraus instrument is
completely positive: every finite-dimensional identity amplification
preserves positive semidefiniteness.

**Assumptions:** a finite outcome type, a finite Kraus-index type,
a finite system coordinate type, and an arbitrary finite ancilla
type. The input observable matrix must be positive semidefinite.
No trace normalization or additional condition on the Kraus
operators is needed for positivity. -/
theorem finiteGeneralKrausInstrumentHeisenbergAmplification_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (ι × β) (ι × β) ℂ)
    (hY : Matrix.PosSemidef Y) :
    Matrix.PosSemidef
      (finiteGeneralKrausInstrumentHeisenbergAmplification M Y) := by
  classical
  unfold finiteGeneralKrausInstrumentHeisenbergAmplification
  have hinner (k : κ) :
      Matrix.PosSemidef
        (∑ a,
          (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
            (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
    have hsum : ∀ s : Finset α,
        Matrix.PosSemidef
          (∑ a in s,
            (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
              (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp
          exact Matrix.PosSemidef.zero
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hY.mul_mul_conjTranspose_same
            ((M.operators k a)ᴴ ⊗ₖ (1 : Matrix β β ℂ))).add ih
    exact hsum Finset.univ
  have hsum : ∀ s : Finset κ,
      Matrix.PosSemidef
        (∑ k in s, ∑ a,
          (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
            (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact (hinner k).add ih
  exact hsum Finset.univ


/-- The selective Heisenberg-picture operation for one outcome,
amplified by the identity on an arbitrary finite ancilla. It sums
only over the Kraus indices belonging to the selected outcome. -/
def finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (ι × β) (ι × β) ℂ) :
    Matrix (ι × β) (ι × β) ℂ :=
  ∑ a,
    (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
      (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ

/-- Every finite-ancilla amplification of an outcome-selective
Heisenberg Kraus operation is completely positive.

**Assumptions:** finite system, outcome, Kraus-index, and ancilla
types; an arbitrary selected outcome; and a positive-semidefinite
input observable. No completeness, outcome normalization, or trace
normalization is needed for this positivity statement. -/
theorem finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Matrix (ι × β) (ι × β) ℂ)
    (hY : Matrix.PosSemidef Y) :
    Matrix.PosSemidef
      (finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification
        M k Y) := by
  classical
  unfold finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification
  have hsum : ∀ s : Finset α,
      Matrix.PosSemidef
        (∑ a in s,
          (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * Y *
            (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hY.mul_mul_conjTranspose_same
          ((M.operators k a)ᴴ ⊗ₖ (1 : Matrix β β ℂ))).add ih
  exact hsum Finset.univ


/-- The selected-outcome Heisenberg amplification sends the identity
observable to the selected outcome effect tensored with the ancilla
identity.

**Assumptions:** finite system, outcome, Kraus-index, and ancilla
types, and an arbitrary selected outcome. No Kraus-completeness or
outcome-normalization assumption is needed; the identity is mapped
to the (possibly subunital) selected effect. -/
theorem finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification_one
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) {β : Type*} [Fintype β] [DecidableEq β] :
    finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification M k
        (1 : Matrix (ι × β) (ι × β) ℂ) =
      (finiteGeneralKrausInstrumentEffect M k) ⊗ₖ
        (1 : Matrix β β ℂ) := by
  classical
  have hterm (a : α) :
      (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) *
          (1 : Matrix (ι × β) (ι × β) ℂ) *
          (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ =
        ((M.operators k a)ᴴ * M.operators k a) ⊗ₖ
          (1 : Matrix β β ℂ) := by
    rw [Matrix.mul_one]
    ext ⟨i, b⟩ ⟨j, c⟩
    by_cases hbc : b = c
    · subst c
      simp [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, hbc, Ne.symm hbc,
        Finset.sum_mul, Finset.mul_sum, Matrix.one_apply]
  unfold finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  ext ⟨i, b⟩ ⟨j, c⟩
  by_cases hbc : b = c
  · subst c
    simp [finiteGeneralKrausInstrumentEffect, Matrix.sum_apply,
      Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · simp [finiteGeneralKrausInstrumentEffect, Matrix.sum_apply,
      Matrix.kronecker_apply, hbc, Ne.symm hbc, Matrix.one_apply]

/-- The ancilla-amplified Heisenberg map is unital on every finite
ancilla. Together with the preceding complete-positivity theorem,
this identifies the amplified adjoint map as a unital positive map
at every finite matrix level.

**Assumptions:** a finite system, outcome, and Kraus-index type,
together with an arbitrary finite ancilla. The only operator
normalization used is the instrument's Kraus-completeness identity.
-/
theorem finiteGeneralKrausInstrumentHeisenbergAmplification_one
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    {β : Type*} [Fintype β] [DecidableEq β] :
    finiteGeneralKrausInstrumentHeisenbergAmplification M
        (1 : Matrix (ι × β) (ι × β) ℂ) = 1 := by
  classical
  have hterm (k : κ) (a : α) :
      (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)) *
          (1 : Matrix (ι × β) (ι × β) ℂ) *
          (((M.operators k a)ᴴ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ =
        ((M.operators k a)ᴴ * M.operators k a) ⊗ₖ
          (1 : Matrix β β ℂ) := by
    rw [Matrix.mul_one]
    ext ⟨i, b⟩ ⟨j, c⟩
    by_cases hbc : b = c
    · subst c
      simp [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, hbc, Ne.symm hbc,
        Finset.sum_mul, Finset.mul_sum, Matrix.one_apply]
  unfold finiteGeneralKrausInstrumentHeisenbergAmplification
  rw [Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun a _ => hterm k a))]
  ext ⟨i, b⟩ ⟨j, c⟩
  by_cases hbc : b = c
  · subst c
    have hcomp := congrFun (congrFun M.completeness i) j
    simp only [Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.one_apply_eq, mul_one]
    simpa [Matrix.sum_apply, Matrix.one_apply] using hcomp
  · simp [Matrix.sum_apply, hbc, Ne.symm hbc]


/-- The finite nonselective Kraus map preserves the trace of every
complex matrix. The only structural assumption is the instrument's
Kraus completeness identity; X need not be positive or normalized. -/
theorem finiteGeneralKrausInstrumentApply_trace
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (X : Matrix ι ι ℂ) :
    Matrix.trace (finiteGeneralKrausInstrumentApply M X) =
      Matrix.trace X := by
  unfold finiteGeneralKrausInstrumentApply
  rw [Matrix.trace_sum]
  calc
    (∑ k, Matrix.trace
        (∑ a, M.operators k a * X * (M.operators k a)ᴴ)) =
      ∑ k, Matrix.trace
        (X * (∑ a, (M.operators k a)ᴴ * M.operators k a)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.trace_sum]
          calc
            (∑ a, Matrix.trace
                (M.operators k a * X * (M.operators k a)ᴴ)) =
              ∑ a, Matrix.trace
                (X * ((M.operators k a)ᴴ * M.operators k a)) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  calc
                    Matrix.trace
                        (M.operators k a * X * (M.operators k a)ᴴ) =
                      Matrix.trace
                        ((M.operators k a)ᴴ *
                          (M.operators k a * X)) := by
                            rw [Matrix.trace_mul_comm]
                    _ = Matrix.trace
                        (X * ((M.operators k a)ᴴ * M.operators k a)) := by
                            rw [← Matrix.mul_assoc,
                              Matrix.trace_mul_comm]
            _ = Matrix.trace
                (X * (∑ a, (M.operators k a)ᴴ * M.operators k a)) := by
                  rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace (X * (∑ k, ∑ a,
          (M.operators k a)ᴴ * M.operators k a)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace (X * 1) := by rw [M.completeness]
    _ = Matrix.trace X := by rw [Matrix.mul_one]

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
        (((M.operators k a)ᴴ * M.operators k a) * ρ.matrix) := by
          rw [← Matrix.mul_assoc]
    _ = Matrix.trace
        (ρ.matrix * ((M.operators k a)ᴴ * M.operators k a)) :=
          Matrix.trace_mul_comm _ _

/-- The probability of a Kraus-instrument outcome is the
Born trace pairing of the input state with that outcome's effect. -/
theorem finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralKrausInstrumentOutcomeProbability M k ρ =
      (Matrix.trace
        (ρ.matrix * finiteGeneralKrausInstrumentEffect M k)).re := by
  unfold finiteGeneralKrausInstrumentOutcomeProbability
  rw [finiteGeneralKrausInstrumentSelectiveMatrix_trace]

/-- Born's rule for an arbitrary finite event of a finite
multi-Kraus instrument. Summing the probabilities of the selected
outcomes is equivalent to pairing the input density matrix with the
sum of their effects. This is the coarse-grained event version of the
single-outcome Born rule; it does not require the event to be nonempty.

**Assumptions:** a finite Kraus instrument with its built-in
completeness identity, a finite density input, and an arbitrary
finite event subset of the outcome type. -/
theorem finiteGeneralKrausInstrumentEventProbability_eq_effectTrace
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s, finiteGeneralKrausInstrumentOutcomeProbability M k ρ) =
      (Matrix.trace
        (ρ.matrix * (∑ k ∈ s, finiteGeneralKrausInstrumentEffect M k))).re := by
  calc
    (∑ k ∈ s, finiteGeneralKrausInstrumentOutcomeProbability M k ρ) =
        ∑ k ∈ s,
          (Matrix.trace (ρ.matrix * finiteGeneralKrausInstrumentEffect M k)).re := by
            apply Finset.sum_congr rfl
            intro k hk
            exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
              M k ρ
    _ = (Matrix.trace
        (ρ.matrix * (∑ k ∈ s, finiteGeneralKrausInstrumentEffect M k))).re := by
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- Finite additivity of the event probability of a Kraus
instrument: probabilities of two disjoint finite outcome events add
when the events are united. This is the finite-event analogue of
additivity of a probability measure, with no assumptions on the
individual outcome probabilities beyond those supplied by the
instrument and density-state structures.

**Assumptions:** a finite Kraus instrument, a finite density input,
and disjoint finite subsets of the outcome type. -/
theorem finiteGeneralKrausInstrumentEventProbability_union
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s t : Finset κ) (hst : Disjoint s t)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s ∪ t,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) =
      (∑ k ∈ s, finiteGeneralKrausInstrumentOutcomeProbability M k ρ) +
        ∑ k ∈ t, finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
  exact Finset.sum_union hst

/-- Event probabilities are monotone under inclusion of finite
outcome events. Thus enlarging the set of accepted outcomes cannot
decrease the probability assigned by a finite Kraus instrument.

**Assumptions:** a finite Kraus instrument, a finite density input,
and inclusion of one finite outcome event in another. The
nonnegativity needed for monotonicity follows from positivity of
each selective Kraus output. -/
theorem finiteGeneralKrausInstrumentEventProbability_mono
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s t : Finset κ) (hst : s ⊆ t)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) ≤
      ∑ k ∈ t,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hst
  intro k hk hnot
  exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ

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

/-- The probabilities of all outcomes of a finite multi-Kraus
instrument sum to one. The Kraus index may vary independently within
each outcome. -/
theorem finiteGeneralKrausInstrumentOutcomeProbability_sum_eq_one
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, finiteGeneralKrausInstrumentOutcomeProbability M k ρ) = 1 := by
  calc
    (∑ k, finiteGeneralKrausInstrumentOutcomeProbability M k ρ) =
        (Matrix.trace (finiteGeneralKrausInstrumentNonselectiveMatrix M ρ)).re := by
          simp [finiteGeneralKrausInstrumentOutcomeProbability,
            finiteGeneralKrausInstrumentNonselectiveMatrix,
            Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace ρ.matrix).re := by
          rw [finiteGeneralKrausInstrumentNonselectiveMatrix_trace]
    _ = 1 := by
          rw [ρ.trace_one]
          norm_num

/-- The probability of a finite outcome event and of its
complement sum to one. This is the complement law for the discrete
probability measure induced by a finite multi-Kraus instrument.

**Assumptions:** a finite Kraus instrument with its built-in
completeness identity, a finite density input, and an arbitrary
finite event subset of the outcome type. No nonempty-event,
strict-positivity, or nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentEventProbability_complement
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ sᶜ,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) =
      1 - ∑ k ∈ s,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
  classical
  have hdis : Disjoint s sᶜ := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkComp
    exact (Finset.mem_compl.mp hkComp) hkS
  have hunion : s ∪ sᶜ = Finset.univ := by
    ext k
    simp
  have htotal :
      (∑ k ∈ s ∪ sᶜ,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ) = 1 := by
    rw [hunion]
    simpa using finiteGeneralKrausInstrumentOutcomeProbability_sum_eq_one M ρ
  rw [finiteGeneralKrausInstrumentEventProbability_union M s sᶜ hdis ρ] at htotal
  linarith


/-- Every finite outcome event of a finite multi-Kraus instrument
has probability in the unit interval. The lower bound follows from
positivity of each selective output; the upper bound follows by
applying the same nonnegativity argument to the complementary event
and using the finite-event complement law.

**Assumptions:** a finite Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite subset of the outcome type. No nonempty-event,
strict-positivity, or nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentEventProbability_mem_unitInterval
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    0 ≤ (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) ∧
    (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) ≤ 1 := by
  classical
  have hnonneg :
      0 ≤ (∑ k ∈ s,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ) := by
    apply Finset.sum_nonneg
    intro k hk
    exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ
  have hcomp_nonneg :
      0 ≤ (∑ k ∈ sᶜ,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ) := by
    apply Finset.sum_nonneg
    intro k hk
    exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ
  have hcomp :=
    finiteGeneralKrausInstrumentEventProbability_complement M s ρ
  constructor
  · exact hnonneg
  · linarith


/-- A finite event occurs with certainty exactly when its
complementary event has probability zero. This characterizes
probability-one coarse-grained outcomes without requiring each
individual outcome in the selected event to have positive
probability.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset of the outcome type. No nonempty-event or
strict-positivity assumption is required. -/
theorem finiteGeneralKrausInstrumentEventProbability_eq_one_iff_complement_eq_zero
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) = 1 ↔
    (∑ k ∈ sᶜ,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) = 0 := by
  have hcomp :=
    finiteGeneralKrausInstrumentEventProbability_complement M s ρ
  constructor
  · intro h
    rw [hcomp]
    linarith
  · intro h
    rw [hcomp] at h
    linarith


/-- A finite event has zero probability exactly when every
outcome contained in that event has zero probability. This identifies
the support of the instrument's finite outcome distribution without
requiring strict positivity of any branch.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. The equivalence uses nonnegativity of each
selective outcome probability; no nonempty-event assumption is needed. -/
theorem finiteGeneralKrausInstrumentEventProbability_eq_zero_iff_forall_eq_zero
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) = 0 ↔
    ∀ k ∈ s, finiteGeneralKrausInstrumentOutcomeProbability M k ρ = 0 := by
  classical
  have hnonneg : ∀ k ∈ s,
      0 ≤ finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
    intro k hk
    exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ
  constructor
  · intro h k hk
    have hzero :
        ∀ k ∈ s, finiteGeneralKrausInstrumentOutcomeProbability M k ρ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
    exact hzero k hk
  · intro h
    apply Finset.sum_eq_zero
    intro k hk
    exact h k hk


/-- A finite event has strictly positive probability exactly when
at least one outcome in the event has strictly positive probability.
Together with the zero-probability characterization, this identifies
the support of every coarse-grained event directly from its branches.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. The proof uses nonnegativity of every outcome
probability; it assumes neither a nonempty event nor strict positivity
of all branches. -/
theorem finiteGeneralKrausInstrumentEventProbability_pos_iff_exists_positive
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (s : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    0 < (∑ k ∈ s,
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ) ↔
    ∃ k ∈ s, 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
  classical
  have hnonneg :
      0 ≤ (∑ k ∈ s,
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ) := by
    apply Finset.sum_nonneg
    intro k hk
    exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ
  constructor
  · intro hpos
    by_contra hex
    have hall :
        ∀ k ∈ s,
          finiteGeneralKrausInstrumentOutcomeProbability M k ρ = 0 := by
      intro k hk
      have hnot : ¬ 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
        intro hp
        exact hex ⟨k, hk, hp⟩
      exact le_antisymm
        (le_of_not_gt hnot)
        (finiteGeneralKrausInstrumentOutcomeProbability_nonneg M k ρ)
    have hzero :=
      (finiteGeneralKrausInstrumentEventProbability_eq_zero_iff_forall_eq_zero
        M s ρ).2 hall
    linarith
  · rintro ⟨k, hk, hp⟩
    have hrest :
        0 ≤
          (∑ j ∈ s.erase k,
            finiteGeneralKrausInstrumentOutcomeProbability M j ρ) := by
      apply Finset.sum_nonneg
      intro j hj
      exact finiteGeneralKrausInstrumentOutcomeProbability_nonneg M j ρ
    have hsum :
        (∑ j ∈ s,
          finiteGeneralKrausInstrumentOutcomeProbability M j ρ) =
        finiteGeneralKrausInstrumentOutcomeProbability M k ρ +
          (∑ j ∈ s.erase k,
            finiteGeneralKrausInstrumentOutcomeProbability M j ρ) := by
      rw [← Finset.add_sum_erase s
        (fun j => finiteGeneralKrausInstrumentOutcomeProbability M j ρ) hk]
    rw [hsum]
    linarith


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
    push_cast
    field_simp [ne_of_gt hp]


/-! ## Complete positivity and selective trace bounds -/

/-- The effect associated with one outcome is positive semidefinite. -/
theorem finiteGeneralKrausInstrumentEffect_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) :
    Matrix.PosSemidef (finiteGeneralKrausInstrumentEffect M k) := by
  unfold finiteGeneralKrausInstrumentEffect
  have hsum : ∀ s : Finset α,
      Matrix.PosSemidef
        (∑ a in s, (M.operators k a)ᴴ * M.operators k a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (Matrix.posSemidef_conjTranspose_mul_self
          (M.operators k a)).add ih
  exact hsum Finset.univ

/-- The complement of one outcome effect is positive: it is the
sum of the effects of all other outcomes. -/
theorem finiteGeneralKrausInstrumentEffect_complement_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) :
    Matrix.PosSemidef (1 - finiteGeneralKrausInstrumentEffect M k) := by
  have hsumPos : ∀ s : Finset κ,
      Matrix.PosSemidef
        (∑ j in s, finiteGeneralKrausInstrumentEffect M j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact (finiteGeneralKrausInstrumentEffect_posSemidef M j).add ih
  have hsum :
      (∑ j in (Finset.univ.erase k),
        finiteGeneralKrausInstrumentEffect M j) +
        finiteGeneralKrausInstrumentEffect M k = 1 := by
    calc
      (∑ j in (Finset.univ.erase k),
          finiteGeneralKrausInstrumentEffect M j) +
          finiteGeneralKrausInstrumentEffect M k =
        ∑ j in (Finset.univ : Finset κ),
          finiteGeneralKrausInstrumentEffect M j :=
            Finset.sum_erase_add _ _ (Finset.mem_univ k)
      _ = 1 := finiteGeneralKrausInstrumentEffect_sum M
  have hEq :
      (∑ j in (Finset.univ.erase k),
        finiteGeneralKrausInstrumentEffect M j) =
        1 - finiteGeneralKrausInstrumentEffect M k :=
    (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hsum)
  rw [← hEq]
  exact hsumPos (Finset.univ.erase k)

/-- The selective operation tensored with an identity channel on an
arbitrary finite ancilla, written in its amplified Kraus form. -/
def finiteGeneralKrausInstrumentAmplification
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (ι × β) (ι × β) ℂ) :
    Matrix (ι × β) (ι × β) ℂ :=
  ∑ a,
    ((M.operators k a) ⊗ₖ (1 : Matrix β β ℂ)) * X *
      ((M.operators k a) ⊗ₖ (1 : Matrix β β ℂ))ᴴ

/-- Complete positivity of each finite Kraus outcome: its
amplification by the identity on every finite-dimensional ancilla
preserves positive semidefiniteness. -/
theorem finiteGeneralKrausInstrumentAmplification_posSemidef
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (ι × β) (ι × β) ℂ)
    (hX : Matrix.PosSemidef X) :
    Matrix.PosSemidef
      (finiteGeneralKrausInstrumentAmplification M k X) := by
  unfold finiteGeneralKrausInstrumentAmplification
  have hsum : ∀ s : Finset α,
      Matrix.PosSemidef
        (∑ a in s,
          ((M.operators k a) ⊗ₖ (1 : Matrix β β ℂ)) * X *
            ((M.operators k a) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hX.mul_mul_conjTranspose_same
          (M.operators k a ⊗ₖ (1 : Matrix β β ℂ))).add ih
  exact hsum Finset.univ

/-- A selective finite Kraus operation is trace-nonincreasing on
every positive-semidefinite input matrix, without requiring unit trace. -/
theorem finiteGeneralKrausInstrumentSelectiveTrace_le
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (X : Matrix ι ι ℂ) (hX : Matrix.PosSemidef X) :
    (Matrix.trace
      (∑ a, M.operators k a * X * (M.operators k a)ᴴ)).re ≤
        (Matrix.trace X).re := by
  let E := finiteGeneralKrausInstrumentEffect M k
  let hE := finiteGeneralKrausInstrumentEffect_complement_posSemidef M k
  let S := hE.sqrt
  have hSXS : Matrix.PosSemidef (S * X * S) := by
    have h := hX.mul_mul_conjTranspose_same S
    have hS : Sᴴ = S := hE.posSemidef_sqrt.isHermitian
    simpa [S, hS] using h
  have htrace :
      Matrix.trace (X * (1 - E)) = Matrix.trace (S * X * S) := by
    calc
      Matrix.trace (X * (1 - E)) =
          Matrix.trace (X * (S * S)) := by
            simp [E, S, hE.sqrt_mul_self]
      _ = Matrix.trace ((X * S) * S) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (S * (X * S)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * X * S) := by
            simp [Matrix.mul_assoc]
  have hnonneg : 0 ≤ (Matrix.trace (X * (1 - E))).re := by
    rw [htrace]
    exact finiteGeneralTrace_re_nonneg _ hSXS
  have hselective :
      Matrix.trace
        (∑ a, M.operators k a * X * (M.operators k a)ᴴ) =
        Matrix.trace (X * E) := by
    dsimp [E, finiteGeneralKrausInstrumentEffect]
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro a ha
    calc
      Matrix.trace (M.operators k a * X * (M.operators k a)ᴴ) =
          Matrix.trace ((M.operators k a)ᴴ *
            (M.operators k a * X)) := by
              rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (((M.operators k a)ᴴ *
            M.operators k a) * X) := by
              rw [← Matrix.mul_assoc]
      _ = Matrix.trace (X * ((M.operators k a)ᴴ *
            M.operators k a)) :=
              Matrix.trace_mul_comm _ _
  have hdiff :
      (Matrix.trace (X * (1 - E))).re =
        (Matrix.trace X).re -
          (Matrix.trace
            (∑ a, M.operators k a * X * (M.operators k a)ᴴ)).re := by
    rw [hselective, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re]
  rw [hdiff] at hnonneg
  linarith

/-- The trace of a selective outcome is no greater than the input
trace. This is the trace-nonincreasing part of Proposition 8.20. -/
theorem finiteGeneralKrausInstrumentOutcomeProbability_le_one
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralKrausInstrumentOutcomeProbability M k ρ ≤ 1 := by
  let E := finiteGeneralKrausInstrumentEffect M k
  let hE := finiteGeneralKrausInstrumentEffect_complement_posSemidef M k
  let S := hE.sqrt
  have hSρS : Matrix.PosSemidef (S * ρ.matrix * S) := by
    have h := ρ.positive.mul_mul_conjTranspose_same S
    have hS : Sᴴ = S := hE.posSemidef_sqrt.isHermitian
    simpa [S, hS] using h
  have htrace :
      Matrix.trace (ρ.matrix * (1 - E)) =
        Matrix.trace (S * ρ.matrix * S) := by
    calc
      Matrix.trace (ρ.matrix * (1 - E)) =
          Matrix.trace (ρ.matrix * (S * S)) := by
            simp [E, S, hE.sqrt_mul_self]
      _ = Matrix.trace ((ρ.matrix * S) * S) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (S * (ρ.matrix * S)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * ρ.matrix * S) := by
            simp [Matrix.mul_assoc]
  have hnonneg : 0 ≤ (Matrix.trace (ρ.matrix * (1 - E))).re := by
    rw [htrace]
    exact finiteGeneralTrace_re_nonneg _ hSρS
  have hdiff :
      (Matrix.trace (ρ.matrix * (1 - E))).re =
        1 - finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re, ρ.trace_one]
    simp [E, finiteGeneralKrausInstrumentOutcomeProbability,
      finiteGeneralKrausInstrumentSelectiveMatrix_trace]
  rw [hdiff] at hnonneg
  linarith


/-- Sequential composition of two finite Kraus instruments. The
instrument `M` is applied first and `N` second. The composite outcome
and Kraus labels are paired, and each composite Kraus operator is
`Nⱼᵦ * Mₖₐ`. Its completeness proof uses the completeness identities
of both component instruments. -/
def finiteGeneralKrausInstrumentCompose
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ)) :
    FiniteGeneralKrausInstrument
      (ι := ι) (κ := κ × β) (α := α × γ) where
  operators := fun q r => N.operators q.2 r.2 * M.operators q.1 r.1
  completeness := by
    classical
    simp only [Fintype.sum_prod_type]
    calc
      (∑ k, ∑ j, ∑ a, ∑ b,
          (N.operators j b * M.operators k a)ᴴ *
            (N.operators j b * M.operators k a)) =
        ∑ k, ∑ j, ∑ a, ∑ b,
          (M.operators k a)ᴴ *
            ((N.operators j b)ᴴ * N.operators j b) *
            M.operators k a := by
              apply Finset.sum_congr rfl; intro k _
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
      _ =
        ∑ k, ∑ a,
          (M.operators k a)ᴴ *
            (∑ j, ∑ b,
              (N.operators j b)ᴴ * N.operators j b) *
            M.operators k a := by
              simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = ∑ k, ∑ a,
          (M.operators k a)ᴴ * (1 : Matrix ι ι ℂ) *
            M.operators k a := by rw [N.completeness]
      _ = ∑ k, ∑ a,
          (M.operators k a)ᴴ * M.operators k a := by
            simp
      _ = 1 := M.completeness


/-- The nonselective map of a sequentially composed finite Kraus
instrument is exactly the composition of the two nonselective maps.
The first instrument M acts before N. This holds for every complex
input matrix, without positivity, Hermiticity, or normalization
assumptions on the input. -/
theorem finiteGeneralKrausInstrumentApply_compose
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (X : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentApply
        (finiteGeneralKrausInstrumentCompose M N) X =
      finiteGeneralKrausInstrumentApply N
        (finiteGeneralKrausInstrumentApply M X) := by
  classical
  unfold finiteGeneralKrausInstrumentApply
    finiteGeneralKrausInstrumentCompose
  simp only [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_congr rfl
    (g := fun j => ∑ b, ∑ k, ∑ a,
      N.operators j b * (M.operators k a * X *
        (M.operators k a)ᴴ) * (N.operators j b)ᴴ)
    (fun j _ => by
      apply Finset.sum_congr rfl; intro b _
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Matrix.mul_sum, Matrix.sum_mul])]
  calc
    (∑ j, ∑ b, ∑ k, ∑ a,
        N.operators j b * (M.operators k a * X *
          (M.operators k a)ᴴ) * (N.operators j b)ᴴ) =
      ∑ j, ∑ k, ∑ a, ∑ b,
        N.operators j b * (M.operators k a * X *
          (M.operators k a)ᴴ) * (N.operators j b)ᴴ := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ a, ∑ b,
        N.operators j b * (M.operators k a * X *
          (M.operators k a)ᴴ) * (N.operators j b)ᴴ := by
            rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ a, ∑ b,
        N.operators j b * M.operators k a * X *
          (N.operators j b * M.operators k a)ᴴ := by
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]


/-- The outcome-selective Kraus map on an arbitrary complex matrix.
Unlike the density-state wrapper above, this linear map accepts
unnormalized and non-Hermitian inputs. -/
def finiteGeneralKrausInstrumentSelectiveApply
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a, M.operators k a * X * (M.operators k a)ᴴ

/-- Outcome-resolved sequential composition: selecting outcome k
of M and then outcome j of N is represented by the paired outcome
(k,j) of the composite instrument. The identity holds for arbitrary
complex input matrices, with no positivity or normalization premise. -/
theorem finiteGeneralKrausInstrumentSelectiveApply_compose
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) (j : β) (X : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j) X =
      finiteGeneralKrausInstrumentSelectiveApply N j
        (finiteGeneralKrausInstrumentSelectiveApply M k X) := by
  classical
  unfold finiteGeneralKrausInstrumentSelectiveApply
    finiteGeneralKrausInstrumentCompose
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ a,
        (N.operators j b * M.operators k a) * X *
          (N.operators j b * M.operators k a)ᴴ) =
      ∑ b, N.operators j b *
        (∑ a, M.operators k a * X *
          (M.operators k a)ᴴ) * (N.operators j b)ᴴ := by
            apply Finset.sum_congr rfl
            intro b _
            calc
              (∑ a,
                  (N.operators j b * M.operators k a) * X *
                    (N.operators j b * M.operators k a)ᴴ) =
                ∑ a, N.operators j b *
                  (M.operators k a * X *
                    (M.operators k a)ᴴ) * (N.operators j b)ᴴ := by
                      apply Finset.sum_congr rfl
                      intro a _
                      rw [Matrix.conjTranspose_mul]
                      simp only [Matrix.mul_assoc]
              _ = N.operators j b *
                  (∑ a, M.operators k a * X *
                    (M.operators k a)ᴴ) * (N.operators j b)ᴴ := by
                      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = finiteGeneralKrausInstrumentSelectiveApply N j
        (∑ a, M.operators k a * X *
          (M.operators k a)ᴴ) := rfl




/-- The sequential Born probability obeys the conditional chain rule:
the probability of the pair of outcomes is the first-stage probability
times the second-stage probability evaluated on the normalized
first-stage conditional state.

**Assumptions:** finite Kraus instruments M and N satisfying their
existing completeness identities, a finite density input, and
strict positivity of the selected first-stage outcome probability.
The positivity premise is exactly what permits normalization of the
first-stage branch; no assumption is made on the second-stage outcome.

**Scope:** two finite-dimensional discrete instrument steps. The
identity does not define conditional probabilities on zero-probability
branches and makes no continuous-outcome or infinite-dimensional claim.
-/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) (j : β) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) := by
  classical
  let p := finiteGeneralKrausInstrumentOutcomeProbability M k ρ
  let X := finiteGeneralKrausInstrumentSelectiveApply M k ρ.matrix
  let Y := finiteGeneralKrausInstrumentSelectiveApply N j X
  have hbranch :
      finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ =
        (Matrix.trace Y).re := by
    show (Matrix.trace
      (finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ.matrix)).re = _
    rw [finiteGeneralKrausInstrumentSelectiveApply_compose]
  have hconditional :
      finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) =
        ((1 / p : ℝ) * (Matrix.trace Y).re) := by
    show (Matrix.trace
      (finiteGeneralKrausInstrumentSelectiveApply N j
        ((1 / p : ℝ) • X))).re = _
    simp only [finiteGeneralKrausInstrumentSelectiveApply,
      Matrix.mul_smul, Matrix.smul_mul, Finset.sum_smul,
      Matrix.trace_smul, Complex.mul_re]
    simp [Y, finiteGeneralKrausInstrumentSelectiveApply,
      Finset.mul_sum, Matrix.trace_sum]
  rw [hbranch, hconditional]
  dsimp [p]
  field_simp [ne_of_gt hp]


/-- Marginal consistency for a sequential finite Kraus instrument:
summing the probabilities of all second-stage outcomes recovers the
probability of the selected first-stage outcome. The first-stage
branch is not normalized, so this identity also covers zero-probability
branches without introducing a conditional state.

**Assumptions:** both instruments satisfy their existing finite Kraus
completeness identities and have finite outcome/Kraus index types.
The input is an arbitrary finite density state. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_marginal
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ j : β,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
  classical
  let X := finiteGeneralKrausInstrumentSelectiveApply M k ρ.matrix
  have hsum :
      (∑ j : β,
        Matrix.trace (finiteGeneralKrausInstrumentSelectiveApply N j X)) =
        Matrix.trace X := by
    calc
      (∑ j : β,
        Matrix.trace (finiteGeneralKrausInstrumentSelectiveApply N j X)) =
          Matrix.trace (finiteGeneralKrausInstrumentApply N X) := by
            simp [finiteGeneralKrausInstrumentApply,
              finiteGeneralKrausInstrumentSelectiveApply,
              Matrix.trace_sum]
      _ = Matrix.trace X :=
        finiteGeneralKrausInstrumentApply_trace N X
  have hbranch (j : β) :
      finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ =
        (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j X)).re := by
    show (Matrix.trace
      (finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j)
        ρ.matrix)).re = _
    rw [finiteGeneralKrausInstrumentSelectiveApply_compose]

  calc
    (∑ j : β,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      ∑ j : β,
        (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j X)).re := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hbranch j
    _ = (∑ j : β,
        Matrix.trace (finiteGeneralKrausInstrumentSelectiveApply N j X)).re := by
          rw [Complex.re_sum]
    _ = (Matrix.trace X).re := by rw [hsum]
    _ = finiteGeneralKrausInstrumentOutcomeProbability M k ρ := by
          rfl


/-- First-stage marginal consistency for a sequential finite Kraus
instrument: summing the joint probabilities over every first-stage
outcome gives the probability of the selected second-stage outcome
when the first instrument is applied nonselectively.

**Assumptions:** both instruments satisfy their existing finite Kraus
completeness identities; outcome and Kraus-index types are finite
with decidable equality; and the input is a finite density state.
No invertibility or nonzero-branch assumption is imposed. -/
theorem finiteGeneralKrausInstrumentSequentialFirstOutcomeProbability_marginal
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (j : β) (ρ : FiniteGeneralDensityState ι) :
    (∑ k : κ,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      (Matrix.trace
        (finiteGeneralKrausInstrumentSelectiveApply N j
          (finiteGeneralKrausInstrumentApply M ρ.matrix))).re := by
  classical
  let X := ρ.matrix
  have hsum :
      (∑ k : κ,
        Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))) =
        Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentApply M X)) := by
    have hlin : ∀ Y : Matrix ι ι ℂ,
        finiteGeneralKrausInstrumentSelectiveApply N j
            (∑ k, finiteGeneralKrausInstrumentSelectiveApply M k Y) =
          ∑ k, finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k Y) := by
      intro Y
      unfold finiteGeneralKrausInstrumentSelectiveApply
      rw [Finset.sum_congr rfl
        (g := fun b => ∑ k, N.operators j b *
          (finiteGeneralKrausInstrumentSelectiveApply M k Y) *
          (N.operators j b)ᴴ)
        (fun b _ => by
          unfold finiteGeneralKrausInstrumentSelectiveApply
          rw [Matrix.mul_sum, Matrix.sum_mul])]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro b _
      simp only [finiteGeneralKrausInstrumentSelectiveApply,
        Matrix.mul_assoc]
    have happ :
        finiteGeneralKrausInstrumentApply M X =
          ∑ k, finiteGeneralKrausInstrumentSelectiveApply M k X := rfl
    rw [happ, hlin, Matrix.trace_sum]
  have hbranch (k : κ) :
      finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ =
        (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))).re := by
    show (Matrix.trace
      (finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j)
        ρ.matrix)).re = _
    rw [finiteGeneralKrausInstrumentSelectiveApply_compose]
  calc
    (∑ k : κ,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      ∑ k : κ,
        (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))).re := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hbranch k
    _ = (∑ k : κ,
        Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))).re := by
          rw [Complex.re_sum]
    _ = (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentApply M X))).re := by
          rw [hsum]
    _ = (Matrix.trace
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentApply M ρ.matrix))).re := rfl

/-- The Heisenberg-picture map for one fixed outcome of a finite
Kraus instrument. It is the adjoint of that outcome's selective
Schrödinger map and does not sum over the outcome index. -/
def finiteGeneralKrausInstrumentSelectiveHeisenbergApply
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a, (M.operators k a)ᴴ * Y * M.operators k a

/-- Outcome-by-outcome Schrödinger-Heisenberg trace-pairing duality.
For a fixed outcome k, the selective Schrödinger map and its
selective Heisenberg adjoint give the same trace pairing for arbitrary
complex input and observable matrices. No positivity, Hermiticity,
trace normalization, or nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentSelectiveApply_trace_pairing
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k : κ) (X Y : Matrix ι ι ℂ) :
    Matrix.trace
        (Y * finiteGeneralKrausInstrumentSelectiveApply M k X) =
      Matrix.trace
        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k Y * X) := by
  unfold finiteGeneralKrausInstrumentSelectiveApply
    finiteGeneralKrausInstrumentSelectiveHeisenbergApply
  calc
    Matrix.trace (Y * (∑ a,
        M.operators k a * X * (M.operators k a)ᴴ)) =
      ∑ a, Matrix.trace
        (Y * (M.operators k a * X * (M.operators k a)ᴴ)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ a, Matrix.trace
        ((M.operators k a)ᴴ * Y * M.operators k a * X) := by
          apply Finset.sum_congr rfl
          intro a ha
          calc
            Matrix.trace
                (Y * (M.operators k a * X * (M.operators k a)ᴴ)) =
              Matrix.trace
                ((Y * M.operators k a * X) *
                  (M.operators k a)ᴴ) := by
                    simp only [Matrix.mul_assoc]
            _ = Matrix.trace
                ((M.operators k a)ᴴ *
                  (Y * M.operators k a * X)) := by
                    rw [Matrix.trace_mul_comm]
            _ = Matrix.trace
                ((M.operators k a)ᴴ * Y * M.operators k a * X) := by
                    simp only [Matrix.mul_assoc]
    _ = Matrix.trace
        ((∑ a, (M.operators k a)ᴴ * Y * M.operators k a) * X) := by
          rw [Matrix.sum_mul, Matrix.trace_sum]

/-- Sequential composition reverses order in the Heisenberg picture:
the adjoint map of the composite instrument is the Heisenberg map of
the first instrument applied to the Heisenberg image under the second.
The identity holds for arbitrary complex observables, without
positivity, Hermiticity, or normalization assumptions on the observable.

**Assumptions:** two finite Kraus instruments with their existing
completeness identities and finite outcome/Kraus index types. The
composite applies M first and N second. This is a finite-dimensional
matrix identity only. -/
theorem finiteGeneralKrausInstrumentHeisenbergApply_compose
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (Y : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentHeisenbergApply
        (finiteGeneralKrausInstrumentCompose M N) Y =
      finiteGeneralKrausInstrumentHeisenbergApply M
        (finiteGeneralKrausInstrumentHeisenbergApply N Y) := by
  classical
  unfold finiteGeneralKrausInstrumentHeisenbergApply
    finiteGeneralKrausInstrumentCompose
  simp only [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_congr rfl
    (g := fun k => ∑ a, ∑ j, ∑ b,
      (M.operators k a)ᴴ * ((N.operators j b)ᴴ * Y *
        N.operators j b) * M.operators k a)
    (fun k _ => by
      apply Finset.sum_congr rfl; intro a _
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_sum, Matrix.sum_mul])]
  calc
    (∑ k, ∑ a, ∑ j, ∑ b,
        (M.operators k a)ᴴ * ((N.operators j b)ᴴ * Y *
          N.operators j b) * M.operators k a) =
      ∑ k, ∑ j, ∑ a, ∑ b,
        (M.operators k a)ᴴ * ((N.operators j b)ᴴ * Y *
          N.operators j b) * M.operators k a := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ a, ∑ b,
        (N.operators j b * M.operators k a)ᴴ * Y *
          (N.operators j b * M.operators k a) := by
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Outcome-resolved sequential composition reverses order in the
Heisenberg picture. For the composite outcome (k,j), the selective
Heisenberg map is the first instrument's selective Heisenberg map
at k applied to the second instrument's selective Heisenberg image
at j. The identity holds for arbitrary complex observables.

**Assumptions:** finite outcome and Kraus-index types for both
instruments, as required by the instrument structure and composition.
No positivity, Hermiticity, or normalization assumption on the
observable is imposed. The algebraic identity does not use the
Kraus-completeness equations. -/
theorem finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) (j : β) (Y : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentSelectiveHeisenbergApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j) Y =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N j Y) := by
  classical
  unfold finiteGeneralKrausInstrumentSelectiveHeisenbergApply
    finiteGeneralKrausInstrumentCompose
  simp only [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b,
        (N.operators j b * M.operators k a)ᴴ * Y *
          (N.operators j b * M.operators k a)) =
      ∑ a, ∑ b,
        (M.operators k a)ᴴ *
          ((N.operators j b)ᴴ * Y * N.operators j b) *
          M.operators k a := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
    _ = ∑ a,
        (M.operators k a)ᴴ *
          (∑ b, (N.operators j b)ᴴ * Y * N.operators j b) *
          M.operators k a := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
        (∑ b, (N.operators j b)ᴴ * Y * N.operators j b) := rfl


/-- The effect of a paired outcome in a sequential finite Kraus
instrument is the first instrument's selective Heisenberg image of
the second instrument's effect. Thus the effective POVM of the
two-step procedure is obtained by pulling the second-stage effect
back through the selected first-stage operation.

**Assumptions:** finite system, outcome, and Kraus-index types for
both instruments, with the completeness identities required by the
finite instrument structures. No state, positivity, or
normalization premise is involved in this operator identity. -/
theorem finiteGeneralKrausInstrumentCompose_effect
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) (j : β) :
    finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j) =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
        (finiteGeneralKrausInstrumentEffect N j) := by
  have hN :
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply N j
          (1 : Matrix ι ι ℂ) =
        finiteGeneralKrausInstrumentEffect N j := by
    simp [finiteGeneralKrausInstrumentSelectiveHeisenbergApply,
      finiteGeneralKrausInstrumentEffect, Matrix.mul_one]
  calc
    finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j) =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j)
          (1 : Matrix ι ι ℂ) := by
            simp [finiteGeneralKrausInstrumentEffect,
              finiteGeneralKrausInstrumentSelectiveHeisenbergApply,
              Matrix.mul_one]
    _ = finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N j
            (1 : Matrix ι ι ℂ)) :=
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose
        M N k j (1 : Matrix ι ι ℂ)
    _ = finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (finiteGeneralKrausInstrumentEffect N j) := by rw [hN]


/-- Marginalizing the second-stage outcome effects of a sequential
finite Kraus instrument recovers the first-stage selected effect.
This is the operator-level POVM marginal law corresponding to the
second-outcome probability marginal.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their instrument completeness
identities. No input state or positivity premise is needed. -/
theorem finiteGeneralKrausInstrumentCompose_effect_second_marginal
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (k : κ) :
    (∑ j : β,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      finiteGeneralKrausInstrumentEffect M k := by
  calc
    (∑ j : β,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      ∑ j : β,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (finiteGeneralKrausInstrumentEffect N j) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact finiteGeneralKrausInstrumentCompose_effect M N k j
    _ = finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (∑ j : β, finiteGeneralKrausInstrumentEffect N j) := by
            unfold finiteGeneralKrausInstrumentSelectiveHeisenbergApply
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (1 : Matrix ι ι ℂ) := by
            rw [finiteGeneralKrausInstrumentEffect_sum]
    _ = finiteGeneralKrausInstrumentEffect M k := by
          simp [finiteGeneralKrausInstrumentSelectiveHeisenbergApply,
            finiteGeneralKrausInstrumentEffect, Matrix.mul_one]

/-- Marginalizing the first-stage outcome effects of a sequential
finite Kraus instrument gives the nonselective Heisenberg pullback
of the second-stage effect. In other words, after forgetting the
first outcome, the effective POVM for the second outcome is obtained
by applying the adjoint of the entire first instrument.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their existing completeness
identities. No input state, positivity, or nonzero-probability
assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_effect_first_marginal
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (j : β) :
    (∑ k : κ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      finiteGeneralKrausInstrumentHeisenbergApply M
        (finiteGeneralKrausInstrumentEffect N j) := by
  calc
    (∑ k : κ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      ∑ k : κ,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (finiteGeneralKrausInstrumentEffect N j) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact finiteGeneralKrausInstrumentCompose_effect M N k j
    _ = finiteGeneralKrausInstrumentHeisenbergApply M
          (finiteGeneralKrausInstrumentEffect N j) := rfl

/-- Coarse-graining both outcomes of a sequential finite Kraus
instrument gives the sum of the first-stage selective Heisenberg
pullbacks of the second-stage event effect. This is the joint-event
POVM effect for arbitrary finite event sets in the two outcome
spaces, not just a marginal over all outcomes.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their existing completeness
identities; arbitrary finite subsets of the two outcome types.
No input state, positivity, or probability-nonzero assumption is
required. -/
theorem finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (s : Finset κ) (t : Finset β) :
    (∑ k ∈ s, ∑ j ∈ t,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      ∑ k ∈ s,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (∑ j ∈ t, finiteGeneralKrausInstrumentEffect N j) := by
  calc
    (∑ k ∈ s, ∑ j ∈ t,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
      ∑ k ∈ s, ∑ j ∈ t,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
          (finiteGeneralKrausInstrumentEffect N j) := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro j hj
            exact finiteGeneralKrausInstrumentCompose_effect M N k j
    _ = ∑ k ∈ s,
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
            (∑ j ∈ t, finiteGeneralKrausInstrumentEffect N j) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold finiteGeneralKrausInstrumentSelectiveHeisenbergApply
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]

/-- The probability of a joint event in a sequential finite Kraus
instrument is the Born trace pairing with its coarse-grained joint
effect. This converts the operator-level two-sided event
coarse-graining identity into the corresponding state-level event
probability law.

**Assumptions:** two finite Kraus instruments with their existing
completeness identities, a finite density state on the common
system, and arbitrary finite subsets of both outcome spaces. No
invertibility or nonzero-probability premise is required. -/
theorem finiteGeneralKrausInstrumentCompose_joint_event_probability_eq_effectTrace
    {β : Type*} [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (s : Finset κ) (t : Finset β) (ρ : FiniteGeneralDensityState ι) :
    (∑ k ∈ s, ∑ j ∈ t,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      (Matrix.trace (ρ.matrix *
        (∑ k ∈ s,
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
            (∑ j ∈ t, finiteGeneralKrausInstrumentEffect N j)))).re := by
  calc
    (∑ k ∈ s, ∑ j ∈ t,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ) =
      ∑ k ∈ s, ∑ j ∈ t,
        (Matrix.trace (ρ.matrix *
          finiteGeneralKrausInstrumentEffect
            (finiteGeneralKrausInstrumentCompose M N) (k, j))).re := by
          apply Finset.sum_congr rfl
          intro k hk
          apply Finset.sum_congr rfl
          intro j hj
          exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
            (finiteGeneralKrausInstrumentCompose M N) (k, j) ρ
    _ = (Matrix.trace (ρ.matrix *
          (∑ k ∈ s, ∑ j ∈ t,
            finiteGeneralKrausInstrumentEffect
              (finiteGeneralKrausInstrumentCompose M N) (k, j)))).re := by
          have h1 : ∀ k ∈ s,
              Matrix.trace (ρ.matrix *
                ∑ j ∈ t, finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose M N) (k, j)) =
              ∑ j ∈ t, Matrix.trace (ρ.matrix *
                finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose M N) (k, j)) := by
            intro k hk
            rw [Matrix.mul_sum, Matrix.trace_sum]
          conv_rhs => rw [Matrix.mul_sum, Matrix.trace_sum,
            Finset.sum_congr rfl h1]
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          apply Finset.sum_congr rfl
          intro k hk
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          exact Finset.sum_congr rfl (fun j _ => rfl)
    _ = (Matrix.trace (ρ.matrix *
          (∑ k ∈ s,
            finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
              (∑ j ∈ t, finiteGeneralKrausInstrumentEffect N j)))).re := by
          rw [finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining]



/-- The outcome effect of a three-stage finite Kraus instrument is
the reverse-order Heisenberg pullback of the final-stage effect
through the selected middle and first outcomes. This gives the
outcome-resolved POVM composition law for three successive
measurements, not merely the two-stage case.

**Assumptions:** finite outcome and Kraus-index types for all three
instruments, and the completeness identities packaged in their
instrument structures. The identity is algebraic and imposes no
additional assumptions on an input state or observable. -/
theorem finiteGeneralKrausInstrumentCompose_threeStage_effect
    {β γ δ ε : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (k : κ) (j : β) (l : δ) :
    finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P) ((k, j), l) =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N j
          (finiteGeneralKrausInstrumentEffect P l)) := by
  calc
    finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P) ((k, j), l) =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply
        (finiteGeneralKrausInstrumentCompose M N) (k, j)
        (finiteGeneralKrausInstrumentEffect P l) :=
      finiteGeneralKrausInstrumentCompose_effect
        (finiteGeneralKrausInstrumentCompose M N) P (k, j) l
    _ =
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply M k
        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N j
          (finiteGeneralKrausInstrumentEffect P l)) :=
      finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose
        M N k j (finiteGeneralKrausInstrumentEffect P l)


/-- Three-stage finite-instrument joint-event coarse-graining.
The first two instruments are combined into a finite instrument, then
the selected event in the third instrument is pulled back through
the second and first selected outcomes. This retains arbitrary event
subsets at all three stages, rather than marginalizing an entire stage.

**Assumptions:** three finite Kraus instruments on the same finite
system, with the completeness identities in their structures, and
arbitrary finite event subsets of their outcome types. No input state,
positivity premise beyond the instrument structures, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_threeStage_effect_joint_coarse_graining
    {β γ δ ε : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (s : Finset κ) (t : Finset β) (u : Finset δ) :
    (∑ q ∈ s ×ˢ t, ∑ l ∈ u,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P) (q, l)) =
      ∑ q ∈ s ×ˢ t,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.2
            (∑ l ∈ u, finiteGeneralKrausInstrumentEffect P l)) := by
  calc
    (∑ q ∈ s ×ˢ t, ∑ l ∈ u,
        finiteGeneralKrausInstrumentEffect
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) (q, l)) =
      ∑ q ∈ s ×ˢ t,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose M N) q
          (∑ l ∈ u, finiteGeneralKrausInstrumentEffect P l) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose M N) P (s ×ˢ t) u
    _ =
      ∑ q ∈ s ×ˢ t,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.2
            (∑ l ∈ u, finiteGeneralKrausInstrumentEffect P l)) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose
            M N q.1 q.2 (∑ l ∈ u, finiteGeneralKrausInstrumentEffect P l)


/-- Three-stage conditional chain rule for finite Kraus instruments.
The probability of the three selected outcomes factors into the
first-stage probability, the second-stage probability conditioned
on the normalized first-stage branch, and the third-stage
probability conditioned on the normalized second-stage branch.

**Assumptions:** three finite Kraus instruments on the same finite
system, their built-in Kraus completeness identities, and a finite
density input. The first selected outcome must have strictly
positive probability, and the second selected outcome must have
strictly positive probability on the first conditional state.
These are precisely the conditions needed to define both
conditional density states; no positivity condition is imposed
on the final outcome. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_threeStage_chain
    {β γ δ ε : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (k : κ) (j : β) (l : δ) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N P)) (k, (j, l)) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
        finiteGeneralKrausInstrumentOutcomeProbability P l
          (finiteGeneralKrausInstrumentConditionalDensity N j
            (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq)) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N P) k (j, l) ρ hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      N P j l
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N P)) (k, (j, l)) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N P) (j, l)
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
            (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq)) := by
          rw [hinner]


/-- Marginal consistency of a three-stage finite instrument after
forgetting the final outcome. Summing the three-stage joint effects
over every final-stage result recovers exactly the joint effect of
the first two stages. This identifies the operator-level marginal,
not merely its probability on a chosen input state.

**Assumptions:** three finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the completeness
identities built into their instrument structures. No input state,
positivity premise beyond those structures, or nonzero-probability
assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_threeStage_effect_third_marginal
    {β γ δ ε : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (k : κ) (j : β) :
    (∑ l : δ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P)
        ((k, j), l)) =
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose M N) (k, j) := by
  exact finiteGeneralKrausInstrumentCompose_effect_second_marginal
    (M := finiteGeneralKrausInstrumentCompose M N) (N := P)
    (k := (k, j))



/-- Three-stage outcome-selective Schrödinger operation for finite
Kraus instruments. Selecting k in M, then j in N, then l in P is
exactly the nested application of the three selective maps in
chronological order. This is the state-update counterpart of the
three-stage outcome-effect identity, and it holds for arbitrary
complex input matrices, including unnormalized and non-Hermitian ones.

**Assumptions:** three finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the completeness
identities packaged in their structures. No positivity, Hermiticity,
or trace-normalization assumption is imposed on the input matrix. -/
theorem finiteGeneralKrausInstrumentSelectiveApply_threeStage
    {β γ δ ε : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (k : κ) (j : β) (l : δ) (X : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P)
        ((k, j), l) X =
      finiteGeneralKrausInstrumentSelectiveApply P l
        (finiteGeneralKrausInstrumentSelectiveApply N j
          (finiteGeneralKrausInstrumentSelectiveApply M k X)) := by
  calc
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P)
        ((k, j), l) X =
      finiteGeneralKrausInstrumentSelectiveApply P l
        (finiteGeneralKrausInstrumentSelectiveApply
          (finiteGeneralKrausInstrumentCompose M N) (k, j) X) :=
      finiteGeneralKrausInstrumentSelectiveApply_compose
        (finiteGeneralKrausInstrumentCompose M N) P (k, j) l X
    _ = finiteGeneralKrausInstrumentSelectiveApply P l
        (finiteGeneralKrausInstrumentSelectiveApply N j
          (finiteGeneralKrausInstrumentSelectiveApply M k X)) := by
          rw [finiteGeneralKrausInstrumentSelectiveApply_compose]


/-- Four-stage outcome-selective Schrödinger operation for finite
Kraus instruments. The paired outcome of the left-associated
four-instrument composite acts as the chronological nesting of all
four selective maps. This extends the three-stage state-update law
while retaining the full output matrix, rather than only its trace
or outcome probability.

**Assumptions:** four finite Kraus instruments on the same finite
system, each with finite outcome and Kraus-index types and its
completeness identity. The input is an arbitrary complex matrix;
positivity, Hermiticity, and trace normalization are not required. -/
theorem finiteGeneralKrausInstrumentSelectiveApply_fourStage
    {β γ δ ε ζ η : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (k : κ) (j : β) (l : δ) (m : ζ) (X : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (((k, j), l), m) X =
      finiteGeneralKrausInstrumentSelectiveApply Q m
        (finiteGeneralKrausInstrumentSelectiveApply P l
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))) := by
  calc
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (((k, j), l), m) X =
      finiteGeneralKrausInstrumentSelectiveApply Q m
        (finiteGeneralKrausInstrumentSelectiveApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P)
          ((k, j), l) X) :=
      finiteGeneralKrausInstrumentSelectiveApply_compose
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P)
        Q ((k, j), l) m X
    _ = finiteGeneralKrausInstrumentSelectiveApply Q m
        (finiteGeneralKrausInstrumentSelectiveApply P l
          (finiteGeneralKrausInstrumentSelectiveApply N j
            (finiteGeneralKrausInstrumentSelectiveApply M k X))) := by
          rw [finiteGeneralKrausInstrumentSelectiveApply_threeStage]


/-- Four-stage joint-event coarse-graining for finite Kraus
instruments. For arbitrary selected outcome sets at all four stages,
the joint effect of the product-indexed composite is the sum of the
four successive selective Heisenberg pullbacks of the final
coarse-grained effect. Thus no stage is forced to be a singleton or
fully marginalized.

**Assumptions:** four finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the completeness
identities in their structures; arbitrary finite event subsets at
each of the four stages. No input state, invertibility, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_fourStage_effect_joint_coarse_graining
    {β γ δ ε ζ η : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ) :
    (∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (q, m)) =
      ∑ q ∈ (s ×ˢ t) ×ˢ u,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.2
              (∑ m ∈ v, finiteGeneralKrausInstrumentEffect Q m))) := by
  calc
    (∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (q, m)) =
      ∑ q ∈ (s ×ˢ t) ×ˢ u,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) q
          (∑ m ∈ v, finiteGeneralKrausInstrumentEffect Q m) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose M N) P)
        Q ((s ×ˢ t) ×ˢ u) v
    _ =
      ∑ q ∈ (s ×ˢ t) ×ˢ u,
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.2
              (∑ m ∈ v, finiteGeneralKrausInstrumentEffect Q m))) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
        rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]

/-- Four-stage marginal consistency for finite Kraus instruments.
After retaining arbitrary selected events in the first three stages
and summing over every outcome of the fourth stage, the four-stage
joint effect reduces exactly to the three-stage joint-event effect.
Thus the last-stage outcome can be forgotten at the operator level
without losing any of the earlier event restrictions.

**Assumptions:** four finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the completeness
identities packaged in their structures; arbitrary finite event
subsets at the first three stages. The fourth-stage outcome is summed
over its entire finite type. No input state, positivity assumption
beyond the instrument structures, or nonzero-probability condition
is required. -/
theorem finiteGeneralKrausInstrumentCompose_fourStage_effect_fourth_marginal
    {β γ δ ε ζ η : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (s : Finset κ) (t : Finset β) (u : Finset δ) :
    (∑ q ∈ s ×ˢ t, ∑ l ∈ u, ∑ m : ζ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        ((q, l), m)) =
      ∑ q ∈ s ×ˢ t, ∑ l ∈ u,
        finiteGeneralKrausInstrumentEffect
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) (q, l) := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro l hl
  exact finiteGeneralKrausInstrumentCompose_effect_second_marginal
    (M := finiteGeneralKrausInstrumentCompose
      (finiteGeneralKrausInstrumentCompose M N) P)
    (N := Q) (k := (q, l))

/-- Four-stage conditional chain rule for finite Kraus instruments.
The probability of four selected outcomes factors into the first
outcome probability and the three successive conditional outcome
probabilities, with each conditional state normalized after the
preceding selected outcome.

**Assumptions:** four finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities, together with a finite density input. The
first, second, and third selected outcomes must each have strictly
positive probability on the conditional state produced by the
preceding stage. These are exactly the nonzero conditions needed
to define the three conditional states; no further condition is
imposed on the fourth outcome. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_fourStage_chain
    {β γ δ ε ζ η : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (k : κ) (j : β) (l : δ) (m : ζ) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P Q)))
        (k, (j, (l, m))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P Q))
      k (j, (l, m)) ρ hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_threeStage_chain
      N P Q j l m
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq hr
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P Q)))
        (k, (j, (l, m))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P Q))
          (j, (l, m))
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr))) := by
          rw [hinner]



/-- Four-stage joint-event probability law for finite Kraus
instruments. For arbitrary finite event sets at all four stages,
the total probability of the selected four-outcome event is the
Born trace pairing with the chronological selective Heisenberg
pullbacks of the fourth-stage coarse-grained effect. This is the
state-level counterpart of the four-stage operator coarse-graining
identity.

**Assumptions:** four finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities; a finite density input; and arbitrary
finite event subsets at all four stages. No invertibility,
nonzero-probability, or extra normalization assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_fourStage_joint_event_probability_eq_effectTrace
    {β γ δ ε ζ η : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (q, m) ρ) =
      (Matrix.trace (ρ.matrix *
        (∑ q ∈ (s ×ˢ t) ×ˢ u,
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.2
                (∑ m ∈ v, finiteGeneralKrausInstrumentEffect Q m)))))).re := by
  calc
    (∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        (q, m) ρ) =
      ∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
        (Matrix.trace (ρ.matrix *
          finiteGeneralKrausInstrumentEffect
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q)
            (q, m))).re := by
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro m hm
          exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q)
            (q, m) ρ
    _ = (Matrix.trace (ρ.matrix *
          (∑ q ∈ (s ×ˢ t) ×ˢ u, ∑ m ∈ v,
            finiteGeneralKrausInstrumentEffect
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q)
              (q, m)))).re := by
          have hinner : ∀ q ∈ (s ×ˢ t) ×ˢ u,
              Matrix.trace (ρ.matrix *
                ∑ m ∈ v,
                  finiteGeneralKrausInstrumentEffect
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose M N) P) Q)
                    (q, m)) =
              ∑ m ∈ v, Matrix.trace (ρ.matrix *
                finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q)
                  (q, m)) := by
            intro q hq
            rw [Matrix.mul_sum, Matrix.trace_sum]
          conv_rhs => rw [Matrix.mul_sum, Matrix.trace_sum,
            Finset.sum_congr rfl hinner]
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          apply Finset.sum_congr rfl
          intro q hq
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          exact Finset.sum_congr rfl (fun m _ => rfl)
    _ = (Matrix.trace (ρ.matrix *
          (∑ q ∈ (s ×ˢ t) ×ˢ u,
            finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.2
                  (∑ m ∈ v, finiteGeneralKrausInstrumentEffect Q m)))))).re := by
          rw [finiteGeneralKrausInstrumentCompose_fourStage_effect_joint_coarse_graining]
 
/-- Five-stage outcome-selective Schrödinger operation for finite
Kraus instruments. The outcome of the left-associated composite of
five instruments acts as the five chronological selective updates.
The identity retains the full output matrix, not only its trace or
outcome probability.

**Assumptions:** five finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities. The input is an arbitrary complex matrix;
positivity, Hermiticity, and trace normalization are not required. -/
theorem finiteGeneralKrausInstrumentSelectiveApply_fiveStage
    {β γ δ ε ζ η μ ν : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ)
    (X : Matrix ι ι ℂ) :
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
        ((((k, j), l), m), n) X =
      finiteGeneralKrausInstrumentSelectiveApply R n
        (finiteGeneralKrausInstrumentSelectiveApply Q m
          (finiteGeneralKrausInstrumentSelectiveApply P l
            (finiteGeneralKrausInstrumentSelectiveApply N j
              (finiteGeneralKrausInstrumentSelectiveApply M k X)))) := by
  calc
    finiteGeneralKrausInstrumentSelectiveApply
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
        ((((k, j), l), m), n) X =
      finiteGeneralKrausInstrumentSelectiveApply R n
        (finiteGeneralKrausInstrumentSelectiveApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q)
          (((k, j), l), m) X) :=
      finiteGeneralKrausInstrumentSelectiveApply_compose
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        R (((k, j), l), m) n X
    _ = finiteGeneralKrausInstrumentSelectiveApply R n
        (finiteGeneralKrausInstrumentSelectiveApply Q m
          (finiteGeneralKrausInstrumentSelectiveApply P l
            (finiteGeneralKrausInstrumentSelectiveApply N j
              (finiteGeneralKrausInstrumentSelectiveApply M k X)))) := by
          rw [finiteGeneralKrausInstrumentSelectiveApply_fourStage]


/-- Five-stage conditional chain rule for finite Kraus instruments.
The probability of five sequential selected outcomes factors into
the five chronological conditional outcome probabilities. Each
conditional probability is evaluated on the normalized state
produced by all preceding selected outcomes.

**Assumptions:** five finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities, and a finite density input. The first four
selected outcomes must have strictly positive conditional
probability so that the four intermediate conditional states are
defined. No positivity assumption is imposed on the fifth outcome. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_fiveStage_chain
    {β γ δ ε ζ η μ ν : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq))
    (hs : 0 < finiteGeneralKrausInstrumentOutcomeProbability Q m
      (finiteGeneralKrausInstrumentConditionalDensity P l
        (finiteGeneralKrausInstrumentConditionalDensity N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q R))))
        (k, (j, (l, (m, n)))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) *
              finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs)))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P
          (finiteGeneralKrausInstrumentCompose Q R)))
      k (j, (l, (m, n))) ρ hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_fourStage_chain
      N P Q R j l m n
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq hr hs
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q R))))
        (k, (j, (l, (m, n)))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q R)))
          (j, (l, (m, n)))
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) *
              finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs)))) := by
          rw [hinner]


/-- Five-stage joint-event coarse-graining for finite Kraus
instruments. For arbitrary selected outcome sets at all five stages,
the joint effect of the product-indexed composite is the sum of the
five chronological selective Heisenberg pullbacks of the final
coarse-grained effect. No stage is required to be a singleton or
fully marginalized.

**Assumptions:** five finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the completeness
identities in their structures; arbitrary finite event subsets at
each of the five stages. No input state, invertibility, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_fiveStage_effect_joint_coarse_graining
    {β γ δ ε ζ η μ ν : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) :
    (∑ q ∈ (((s ×ˢ t) ×ˢ u) ×ˢ v), ∑ n ∈ w,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
        (q, n)) =
      ∑ q ∈ (((s ×ˢ t) ×ˢ u) ×ˢ v),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.2
                (∑ n ∈ w, finiteGeneralKrausInstrumentEffect R n)))) := by
  calc
    (∑ q ∈ (((s ×ˢ t) ×ˢ u) ×ˢ v), ∑ n ∈ w,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
        (q, n)) =
      ∑ q ∈ (((s ×ˢ t) ×ˢ u) ×ˢ v),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q)
          q (∑ n ∈ w, finiteGeneralKrausInstrumentEffect R n) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q)
        R (((s ×ˢ t) ×ˢ u) ×ˢ v) w
    _ =
      ∑ q ∈ (((s ×ˢ t) ×ˢ u) ×ˢ v),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.2
                (∑ n ∈ w, finiteGeneralKrausInstrumentEffect R n)))) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]


/-- Six-stage conditional chain rule for finite Kraus instruments.
The joint probability of six sequential selected outcomes factors
into the six chronological conditional outcome probabilities.

**Assumptions:** six finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and a finite density input. The first five
selected outcomes must have strictly positive conditional
probability so that the five intermediate conditional states are
defined. No positivity assumption is imposed on the sixth outcome. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_sixStage_chain
    {β γ δ ε ζ η μ ν ξ π : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ) (o : ξ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k ρ)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq))
    (hs : 0 < finiteGeneralKrausInstrumentOutcomeProbability Q m
      (finiteGeneralKrausInstrumentConditionalDensity P l
        (finiteGeneralKrausInstrumentConditionalDensity N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr))
    (ht : 0 < finiteGeneralKrausInstrumentOutcomeProbability R n
      (finiteGeneralKrausInstrumentConditionalDensity Q m
        (finiteGeneralKrausInstrumentConditionalDensity P l
          (finiteGeneralKrausInstrumentConditionalDensity N j
            (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R S)))))
        (k, (j, (l, (m, (n, o))))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs) *
                finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs) ht))))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P
          (finiteGeneralKrausInstrumentCompose Q
            (finiteGeneralKrausInstrumentCompose R S))))
      k (j, (l, (m, (n, o)))) ρ hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_fiveStage_chain
      N P Q R S j l m n o
      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp)
      hq hr hs ht
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R S)))))
        (k, (j, (l, (m, (n, o))))) ρ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R S))))
          (j, (l, (m, (n, o))))
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k ρ *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs) *
                finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k ρ hp) hq) hr) hs) ht))))) := by
          rw [hinner]


/-- Six-stage joint-event coarse-graining for finite Kraus
instruments. For arbitrary finite selected outcome sets at all six
stages, the joint effect of the left-associated composite is the
sum of the six chronological selective Heisenberg pullbacks of the
last-stage coarse-grained effect. Every stage remains outcome
restricted; no intermediate stage is marginalized.

**Assumptions:** six finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and arbitrary finite event subsets at all
six stages. No input state, invertibility, or nonzero-probability
assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_sixStage_effect_joint_coarse_graining
    {β γ δ ε ζ η μ ν ξ π : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η] [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
    [Fintype π] [DecidableEq π]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) (x : Finset ξ) :
    (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
        (q, o)) =
      ∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.2
                  (∑ o ∈ x, finiteGeneralKrausInstrumentEffect S o))))) := by
  calc
    (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
        (q, o)) =
      ∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
          q (∑ o ∈ x, finiteGeneralKrausInstrumentEffect S o) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R)
        S ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) x
    _ =
      ∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.2
                  (∑ o ∈ x, finiteGeneralKrausInstrumentEffect S o))))) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]

/-- Seven-stage joint-event coarse-graining for finite Kraus
instruments. For arbitrary finite selected outcome sets at all seven
stages, the joint effect of the left-associated composite is the sum
of the seven chronological selective Heisenberg pullbacks of the
seventh-stage coarse-grained effect. No intermediate stage is
marginalized.

**Assumptions:** seven finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in Kraus
completeness identities, and arbitrary finite event subsets at all
seven stages. No input state, invertibility, or nonzero-probability
assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_sevenStage_effect_joint_coarse_graining
    {β γ δ ε ζ η μ ν ξ π ρ σ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) (x : Finset ξ) (y : Finset ρ) :
    (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        (q, z)) =
      ∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S q.2
                    (∑ z ∈ y, finiteGeneralKrausInstrumentEffect T z)))))) := by
  calc
    (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        (q, z)) =
      ∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
          q (∑ z ∈ y, finiteGeneralKrausInstrumentEffect T z) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
        T (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) y
    _ =
      ∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S q.2
                    (∑ z ∈ y, finiteGeneralKrausInstrumentEffect T z)))))) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]

/-- Seven-stage final-outcome marginal consistency for finite Kraus
instruments. Summing the seventh-stage outcome over its entire finite
type, while retaining arbitrary selected event sets in the first six
stages, recovers exactly the six-stage joint-event effect.

**Assumptions:** seven finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities packaged in each instrument; and arbitrary finite event
subsets at the first six stages. The seventh-stage outcome is summed
over its full finite type. No input state, positivity, invertibility,
or nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_sevenStage_effect_seventh_marginal
    {β γ δ ε ζ η μ ν ξ π ρ σ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) (x : Finset ξ) :
    (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z : ρ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        (q, z)) =
      ∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
        finiteGeneralKrausInstrumentEffect
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
          q := by
  apply Finset.sum_congr rfl
  intro q hq
  exact finiteGeneralKrausInstrumentCompose_effect_second_marginal
    (finiteGeneralKrausInstrumentCompose
      (finiteGeneralKrausInstrumentCompose
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
    T q

/-- Eight-stage joint-event coarse-graining for finite Kraus
instruments. For arbitrary finite selected outcome sets at all eight
stages, the joint effect of the left-associated composite is the sum
of the eight chronological selective Heisenberg pullbacks of the
eighth-stage coarse-grained effect. Every stage remains
outcome-resolved; no intermediate outcome is marginalized.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities built into the instruments; and arbitrary finite event
subsets at all eight stages. No input state, invertibility, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_eightStage_effect_joint_coarse_graining
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) (z : Finset τ) :
    (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
        (q, r)) =
      ∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.2
                      (∑ r ∈ z, finiteGeneralKrausInstrumentEffect U r))))))) := by
  classical
  calc
    (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
        (q, r)) =
      ∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
          q (∑ r ∈ z, finiteGeneralKrausInstrumentEffect U r) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        U ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) z
    _ =
      ∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.2
                      (∑ r ∈ z, finiteGeneralKrausInstrumentEffect U r))))))) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]



/-- Eight-stage final-outcome marginal consistency for finite Kraus
instruments. Summing the eighth-stage outcome over its entire finite
type, while retaining arbitrary selected event sets in the first
seven stages, recovers exactly the seven-stage joint-event effect.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities packaged in each instrument; and arbitrary finite event
subsets at the first seven stages. The eighth-stage outcome is summed
over its full finite type. No input state, positivity, invertibility,
or nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_eightStage_effect_eighth_marginal
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) :
    (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r : τ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
        (q, r)) =
      ∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
        finiteGeneralKrausInstrumentEffect
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
          q := by
  classical
  apply Finset.sum_congr rfl
  intro q hq
  exact finiteGeneralKrausInstrumentCompose_effect_second_marginal
    (finiteGeneralKrausInstrumentCompose
      (finiteGeneralKrausInstrumentCompose
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U q


/-- Nine-stage final-outcome marginal consistency for finite Kraus
instruments. Summing the ninth-stage outcome over its entire finite
type, while retaining arbitrary selected event sets in the first
eight stages, recovers exactly the eight-stage joint-event effect.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities packaged in each instrument; arbitrary finite event
subsets for the first eight stages; and full summation over the ninth
outcome. No input state, positivity, invertibility, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_nineStage_effect_ninth_marginal
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω χ ψ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    [Fintype χ] [DecidableEq χ] [Fintype ψ] [DecidableEq ψ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (V : FiniteGeneralKrausInstrument (ι := ι) (κ := χ) (α := ψ))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) (z : Finset τ) :
    (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z), ∑ r : χ,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V)
        (q, r)) =
      ∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentEffect
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
          q := by
  classical
  apply Finset.sum_congr rfl
  intro q hq
  exact finiteGeneralKrausInstrumentCompose_effect_second_marginal
    (finiteGeneralKrausInstrumentCompose
      (finiteGeneralKrausInstrumentCompose
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V q


/-- Seven-stage conditional chain rule for finite Kraus instruments.
The joint probability of seven sequential selected outcomes factors
into the seven chronological conditional outcome probabilities.

**Assumptions:** seven finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and a finite density input. The first six
selected outcomes must have strictly positive conditional
probability so that the six intermediate conditional states are
defined. No positivity assumption is imposed on the seventh outcome. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_sevenStage_chain
    {β γ δ ε ζ η μ ν ξ π ρ σ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ) (o : ξ) (p : ρ)
    (state : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k state)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq))
    (hs : 0 < finiteGeneralKrausInstrumentOutcomeProbability Q m
      (finiteGeneralKrausInstrumentConditionalDensity P l
        (finiteGeneralKrausInstrumentConditionalDensity N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr))
    (ht : 0 < finiteGeneralKrausInstrumentOutcomeProbability R n
      (finiteGeneralKrausInstrumentConditionalDensity Q m
        (finiteGeneralKrausInstrumentConditionalDensity P l
          (finiteGeneralKrausInstrumentConditionalDensity N j
            (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs))
    (hu : 0 < finiteGeneralKrausInstrumentOutcomeProbability S o
      (finiteGeneralKrausInstrumentConditionalDensity R n
        (finiteGeneralKrausInstrumentConditionalDensity Q m
          (finiteGeneralKrausInstrumentConditionalDensity P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S T))))))
        (k, (j, (l, (m, (n, (o, p)))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu)))))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P
          (finiteGeneralKrausInstrumentCompose Q
            (finiteGeneralKrausInstrumentCompose R
              (finiteGeneralKrausInstrumentCompose S T)))))
      k (j, (l, (m, (n, (o, p))))) state hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_sixStage_chain
      N P Q R S T j l m n o p
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp)
      hq hr hs ht hu
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S T))))))
        (k, (j, (l, (m, (n, (o, p)))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S T)))))
          (j, (l, (m, (n, (o, p)))))
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu)))))) := by
          rw [hinner]


set_option synthInstance.maxSize 2048 in
/-- Eight-stage conditional outcome-probability chain rule for finite
Kraus instruments. The probability of eight selected sequential
outcomes factors into the eight chronological conditional
probabilities, each evaluated on the normalized state produced by
all preceding selected outcomes.

**Assumptions:** eight finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and a finite density input. The first seven
selected outcomes must have strictly positive conditional
probabilities to define the seven intermediate conditional states;
the eighth outcome need not have positive probability. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_eightStage_chain
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ) (o : ξ) (p : ρ) (q : τ)
    (state : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k state)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq))
    (hs : 0 < finiteGeneralKrausInstrumentOutcomeProbability Q m
      (finiteGeneralKrausInstrumentConditionalDensity P l
        (finiteGeneralKrausInstrumentConditionalDensity N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr))
    (ht : 0 < finiteGeneralKrausInstrumentOutcomeProbability R n
      (finiteGeneralKrausInstrumentConditionalDensity Q m
        (finiteGeneralKrausInstrumentConditionalDensity P l
          (finiteGeneralKrausInstrumentConditionalDensity N j
            (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs))
    (hu : 0 < finiteGeneralKrausInstrumentOutcomeProbability S o
      (finiteGeneralKrausInstrumentConditionalDensity R n
        (finiteGeneralKrausInstrumentConditionalDensity Q m
          (finiteGeneralKrausInstrumentConditionalDensity P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht))
    (hv : 0 < finiteGeneralKrausInstrumentOutcomeProbability T p
      (finiteGeneralKrausInstrumentConditionalDensity S o
        (finiteGeneralKrausInstrumentConditionalDensity R n
          (finiteGeneralKrausInstrumentConditionalDensity Q m
            (finiteGeneralKrausInstrumentConditionalDensity P l
              (finiteGeneralKrausInstrumentConditionalDensity N j
                (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T U)))))))
        (k, (j, (l, (m, (n, (o, (p, q))))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) *
                  finiteGeneralKrausInstrumentOutcomeProbability U q
                    (finiteGeneralKrausInstrumentConditionalDensity T p
                      (finiteGeneralKrausInstrumentConditionalDensity S o
                        (finiteGeneralKrausInstrumentConditionalDensity R n
                          (finiteGeneralKrausInstrumentConditionalDensity Q m
                            (finiteGeneralKrausInstrumentConditionalDensity P l
                              (finiteGeneralKrausInstrumentConditionalDensity N j
                                (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv)))))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P
          (finiteGeneralKrausInstrumentCompose Q
            (finiteGeneralKrausInstrumentCompose R
              (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T U))))))
      k (j, (l, (m, (n, (o, (p, q)))))) state hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_sevenStage_chain
      N P Q R S T U j l m n o p q
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp)
      hq hr hs ht hu hv
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T U)))))))
        (k, (j, (l, (m, (n, (o, (p, q))))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T U))))))
          (j, (l, (m, (n, (o, (p, q))))))
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) *
                  finiteGeneralKrausInstrumentOutcomeProbability U q
                    (finiteGeneralKrausInstrumentConditionalDensity T p
                      (finiteGeneralKrausInstrumentConditionalDensity S o
                        (finiteGeneralKrausInstrumentConditionalDensity R n
                          (finiteGeneralKrausInstrumentConditionalDensity Q m
                            (finiteGeneralKrausInstrumentConditionalDensity P l
                              (finiteGeneralKrausInstrumentConditionalDensity N j
                                (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv)))))) := by
          rw [hinner]
          ring



/-- Six-stage joint-event probability law for finite Kraus
instruments. For arbitrary finite event sets at all six stages, the
total probability of the selected six-outcome event is the Born trace
pairing with the chronological selective Heisenberg pullbacks of the
sixth-stage coarse-grained effect. This is the state-level
probability counterpart of the six-stage operator coarse-graining
identity.

**Assumptions:** six finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities; a finite density input; and arbitrary
finite event subsets at all six stages. No invertibility,
nonzero-probability, or extra normalization assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_sixStage_joint_event_probability_eq_effectTrace
    {β γ δ ε ζ η μ ν ξ π : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) (x : Finset ξ)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
        (q, o) ρ) =
      (Matrix.trace (ρ.matrix *
        (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.2
                    (∑ o ∈ x, finiteGeneralKrausInstrumentEffect S o)))))))).re := by
  calc
    (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
        (q, o) ρ) =
      ∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
        (Matrix.trace (ρ.matrix *
          finiteGeneralKrausInstrumentEffect
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
            (q, o))).re := by
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro o ho
          exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
            (q, o) ρ
    _ = (Matrix.trace (ρ.matrix *
          (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w), ∑ o ∈ x,
            finiteGeneralKrausInstrumentEffect
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
              (q, o)))).re := by
          have hinner : ∀ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
              Matrix.trace (ρ.matrix *
                ∑ o ∈ x,
                  finiteGeneralKrausInstrumentEffect
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose
                            (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
                    (q, o)) =
              ∑ o ∈ x, Matrix.trace (ρ.matrix *
                finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S)
                  (q, o)) := by
            intro q hq
            rw [Matrix.mul_sum, Matrix.trace_sum]
          conv_rhs => rw [Matrix.mul_sum, Matrix.trace_sum,
            Finset.sum_congr rfl hinner]
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          apply Finset.sum_congr rfl
          intro q hq
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          exact Finset.sum_congr rfl (fun o _ => rfl)
    _ = (Matrix.trace (ρ.matrix *
          (∑ q ∈ ((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w),
            finiteGeneralKrausInstrumentSelectiveHeisenbergApply M q.1.1.1.1
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N q.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P q.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q q.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R q.2
                      (∑ o ∈ x, finiteGeneralKrausInstrumentEffect S o)))))))).re := by
          rw [finiteGeneralKrausInstrumentCompose_sixStage_effect_joint_coarse_graining]


/-- Seven-stage joint-event probability law for finite Kraus
instruments. For arbitrary finite event sets at all seven stages, the
total probability of the selected seven-outcome event equals the Born
trace pairing with the seven chronological selective Heisenberg
pullbacks of the seventh-stage coarse-grained effect.

**Assumptions:** seven finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, a finite density input, and arbitrary finite
event subsets at all seven stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required. -/
theorem finiteGeneralKrausInstrumentCompose_sevenStage_joint_event_probability_eq_effectTrace
    {β γ δ ε ζ η μ ν ξ π ρ σ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (s : Finset κ) (t : Finset β) (u : Finset δ)
    (v : Finset ζ) (w : Finset μ) (x : Finset ξ) (y : Finset ρ)
    (state : FiniteGeneralDensityState ι) :
    (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        (q, z) state) =
      (Matrix.trace (state.matrix *
        (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
            q.1.1.1.1.1
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
              q.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
                q.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                  q.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                    q.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                      q.2 (∑ z ∈ y, finiteGeneralKrausInstrumentEffect T z))))))))).re := by
  classical
  calc
    (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
        (q, z) state) =
      ∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
        (Matrix.trace (state.matrix *
          finiteGeneralKrausInstrumentEffect
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
            (q, z))).re := by
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro z hz
          exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
            (q, z) state
    _ = (Matrix.trace (state.matrix *
          (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x), ∑ z ∈ y,
            finiteGeneralKrausInstrumentEffect
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
              (q, z)))).re := by
          have hinner : ∀ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
              Matrix.trace (state.matrix *
                ∑ z ∈ y,
                  finiteGeneralKrausInstrumentEffect
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose
                            (finiteGeneralKrausInstrumentCompose
                              (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
                    (q, z)) =
              ∑ z ∈ y, Matrix.trace (state.matrix *
                finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose
                            (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T)
                  (q, z)) := by
            intro q hq
            rw [Matrix.mul_sum, Matrix.trace_sum]
          conv_rhs => rw [Matrix.mul_sum, Matrix.trace_sum,
            Finset.sum_congr rfl hinner]
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          apply Finset.sum_congr rfl
          intro q hq
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          exact Finset.sum_congr rfl (fun z _ => rfl)
    _ = (Matrix.trace (state.matrix *
          (∑ q ∈ (((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x),
            finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
              q.1.1.1.1.1
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                        q.2 (∑ z ∈ y, finiteGeneralKrausInstrumentEffect T z))))))))).re := by
          rw [finiteGeneralKrausInstrumentCompose_sevenStage_effect_joint_coarse_graining]


/-- Eight-stage joint-event probability law for finite Kraus
instruments. For arbitrary finite event sets at all eight stages, the
probability of the selected event is the Born trace pairing of the
input density state with the eight chronological selective
Heisenberg pullbacks of the final-stage coarse-grained effect.

**Assumptions:** eight finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, a finite density input, and arbitrary finite
event subsets at all eight stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required. -/
theorem finiteGeneralKrausInstrumentCompose_eightStage_joint_event_probability_eq_effectTrace
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) (z : Finset τ)
    (state : FiniteGeneralDensityState ι) :
    (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
        (q, r) state) =
      (Matrix.trace (state.matrix *
        (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
          finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
            q.1.1.1.1.1.1
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
              q.1.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                        q.2 (∑ r ∈ z, finiteGeneralKrausInstrumentEffect U r)))))))))).re := by
  classical
  calc
    (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
      finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
        (q, r) state) =
      ∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
        (Matrix.trace (state.matrix *
          finiteGeneralKrausInstrumentEffect
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
            (q, r))).re := by
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro r hr
          exact finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
            (q, r) state
    _ = (Matrix.trace (state.matrix *
          (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y), ∑ r ∈ z,
            finiteGeneralKrausInstrumentEffect
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
              (q, r)))).re := by
          have hinner : ∀ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
              Matrix.trace (state.matrix *
                ∑ r ∈ z,
                  finiteGeneralKrausInstrumentEffect
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose
                            (finiteGeneralKrausInstrumentCompose
                              (finiteGeneralKrausInstrumentCompose
                                (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
                    (q, r)) =
              ∑ r ∈ z, Matrix.trace (state.matrix *
                finiteGeneralKrausInstrumentEffect
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose
                          (finiteGeneralKrausInstrumentCompose
                            (finiteGeneralKrausInstrumentCompose
                              (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U)
                  (q, r)) := by
            intro q hq
            rw [Matrix.mul_sum, Matrix.trace_sum]
          conv_rhs => rw [Matrix.mul_sum, Matrix.trace_sum,
            Finset.sum_congr rfl hinner]
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          apply Finset.sum_congr rfl
          intro q hq
          change _ = Complex.reAddGroupHom _
          rw [map_sum Complex.reAddGroupHom]
          exact Finset.sum_congr rfl (fun r _ => rfl)
    _ = (Matrix.trace (state.matrix *
          (∑ q ∈ ((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y),
            finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
              q.1.1.1.1.1.1
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
                q.1.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
                  q.1.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                    q.1.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                      q.1.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                        q.1.2
                        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                          q.2 (∑ r ∈ z, finiteGeneralKrausInstrumentEffect U r)))))))))).re := by
          rw [finiteGeneralKrausInstrumentCompose_eightStage_effect_joint_coarse_graining]


/-- Nine-stage joint-event effect coarse-graining for finite Kraus
instruments. For arbitrary finite event subsets at all nine stages,
the joint effect of the left-associated composite is the sum of the
nine chronological selective Heisenberg pullbacks of the ninth-stage
coarse-grained effect. Every stage remains outcome-resolved; no
intermediate outcome is marginalized.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities built into the instruments; and arbitrary finite event
subsets at all nine stages. No input state, invertibility, or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_nineStage_effect_joint_coarse_graining
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω χ ψ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    [Fintype χ] [DecidableEq χ] [Fintype ψ] [DecidableEq ψ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (V : FiniteGeneralKrausInstrument (ι := ι) (κ := χ) (α := ψ))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) (z : Finset τ)
    (r : Finset χ) :
    (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z), ∑ a ∈ r,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V)
        (q, a)) =
      ∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                        q.2 (∑ a ∈ r, finiteGeneralKrausInstrumentEffect V a)))))))) := by
  classical
  calc
    (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z), ∑ a ∈ r,
      finiteGeneralKrausInstrumentEffect
        (finiteGeneralKrausInstrumentCompose (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V)
        (q, a)) =
      ∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) q (∑ a ∈ r, finiteGeneralKrausInstrumentEffect V a) :=
      finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining
        (finiteGeneralKrausInstrumentCompose
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z) r
    _ =
      ∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                        q.2 (∑ a ∈ r, finiteGeneralKrausInstrumentEffect V a)))))))) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]
          rw [finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose]



set_option maxHeartbeats 800000 in
/-- Nine-stage joint-event probability law for finite Kraus
instruments. For arbitrary finite event sets at all nine stages, the
joint probability is the Born trace pairing of the input density
state with the nine chronological selective Heisenberg pullbacks of
the final-stage coarse-grained effect.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; their built-in Kraus
completeness identities; a finite density input; and arbitrary finite
event subsets at all nine stages. No invertibility or
nonzero-probability assumption is required. -/
theorem finiteGeneralKrausInstrumentCompose_nineStage_joint_event_probability_eq_effectTrace
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω χ ψ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    [Fintype χ] [DecidableEq χ] [Fintype ψ] [DecidableEq ψ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (V : FiniteGeneralKrausInstrument (ι := ι) (κ := χ) (α := ψ))
    (s : Finset κ) (t : Finset β) (u : Finset δ) (v : Finset ζ)
    (w : Finset μ) (x : Finset ξ) (y : Finset ρ) (z : Finset τ)
    (r : Finset χ) (state : FiniteGeneralDensityState ι) :
    (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
      ∑ a ∈ r,
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose
            (finiteGeneralKrausInstrumentCompose
              (finiteGeneralKrausInstrumentCompose
                (finiteGeneralKrausInstrumentCompose
                  (finiteGeneralKrausInstrumentCompose
                    (finiteGeneralKrausInstrumentCompose
                      (finiteGeneralKrausInstrumentCompose
                        (finiteGeneralKrausInstrumentCompose M N) P) Q) R) S) T) U) V)
          (q, a) state) =
    (Matrix.trace (state.matrix *
      (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                        q.2 (∑ a ∈ r, finiteGeneralKrausInstrumentEffect V a))))))))))).re := by
  classical
  have h :=
    finiteGeneralKrausInstrumentCompose_eightStage_joint_event_probability_eq_effectTrace
      (finiteGeneralKrausInstrumentCompose M N) P Q R S T U V
      (s ×ˢ t) u v w x y z r state
  have hsum :
      (∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply M
          q.1.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply N
            q.1.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
              q.1.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
                q.1.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                  q.1.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                    q.1.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                      q.1.2
                      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                        q.2 (∑ a ∈ r,
                          finiteGeneralKrausInstrumentEffect V a))))))))) =
      ∑ q ∈ (((((((s ×ˢ t) ×ˢ u) ×ˢ v) ×ˢ w) ×ˢ x) ×ˢ y) ×ˢ z),
        finiteGeneralKrausInstrumentSelectiveHeisenbergApply
          (finiteGeneralKrausInstrumentCompose M N)
          q.1.1.1.1.1.1
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
            q.1.1.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
              q.1.1.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
                q.1.1.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
                  q.1.1.2
                  (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                    q.1.2
                    (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                      q.2 (∑ a ∈ r,
                        finiteGeneralKrausInstrumentEffect V a))))))) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hcomp := finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose
      M N q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2
      (finiteGeneralKrausInstrumentSelectiveHeisenbergApply P
        q.1.1.1.1.1.2
        (finiteGeneralKrausInstrumentSelectiveHeisenbergApply Q
          q.1.1.1.1.2
          (finiteGeneralKrausInstrumentSelectiveHeisenbergApply R
            q.1.1.1.2
            (finiteGeneralKrausInstrumentSelectiveHeisenbergApply S
              q.1.1.2
              (finiteGeneralKrausInstrumentSelectiveHeisenbergApply T
                q.1.2
                (finiteGeneralKrausInstrumentSelectiveHeisenbergApply U
                  q.2 (∑ a ∈ r,
                    finiteGeneralKrausInstrumentEffect V a)))))))
    simpa using hcomp.symm
  rw [hsum]
  exact h


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
/-- Nine-stage conditional outcome-probability chain rule for finite
Kraus instruments. The probability of nine selected sequential
outcomes factors into the nine chronological conditional
probabilities, each evaluated on the normalized state produced by
all preceding selected outcomes.

**Assumptions:** nine finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and a finite density input. The first eight
selected outcomes must have strictly positive conditional
probabilities to define the eight intermediate conditional states;
the ninth outcome need not have positive probability. -/
theorem finiteGeneralKrausInstrumentSequentialOutcomeProbability_nineStage_chain
    {β γ δ ε ζ η μ ν ξ π ρ σ τ ω χ ψ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    [Fintype ζ] [DecidableEq ζ] [Fintype η] [DecidableEq η]
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    [Fintype ξ] [DecidableEq ξ] [Fintype π] [DecidableEq π]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]
    [Fintype χ] [DecidableEq χ] [Fintype ψ] [DecidableEq ψ]
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (N : FiniteGeneralKrausInstrument (ι := ι) (κ := β) (α := γ))
    (P : FiniteGeneralKrausInstrument (ι := ι) (κ := δ) (α := ε))
    (Q : FiniteGeneralKrausInstrument (ι := ι) (κ := ζ) (α := η))
    (R : FiniteGeneralKrausInstrument (ι := ι) (κ := μ) (α := ν))
    (S : FiniteGeneralKrausInstrument (ι := ι) (κ := ξ) (α := π))
    (T : FiniteGeneralKrausInstrument (ι := ι) (κ := ρ) (α := σ))
    (U : FiniteGeneralKrausInstrument (ι := ι) (κ := τ) (α := ω))
    (V : FiniteGeneralKrausInstrument (ι := ι) (κ := χ) (α := ψ))
    (k : κ) (j : β) (l : δ) (m : ζ) (n : μ) (o : ξ) (p : ρ) (q : τ) (r : χ)
    (state : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralKrausInstrumentOutcomeProbability M k state)
    (hq : 0 < finiteGeneralKrausInstrumentOutcomeProbability N j
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp))
    (hr : 0 < finiteGeneralKrausInstrumentOutcomeProbability P l
      (finiteGeneralKrausInstrumentConditionalDensity N j
        (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq))
    (hs : 0 < finiteGeneralKrausInstrumentOutcomeProbability Q m
      (finiteGeneralKrausInstrumentConditionalDensity P l
        (finiteGeneralKrausInstrumentConditionalDensity N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr))
    (ht : 0 < finiteGeneralKrausInstrumentOutcomeProbability R n
      (finiteGeneralKrausInstrumentConditionalDensity Q m
        (finiteGeneralKrausInstrumentConditionalDensity P l
          (finiteGeneralKrausInstrumentConditionalDensity N j
            (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs))
    (hu : 0 < finiteGeneralKrausInstrumentOutcomeProbability S o
      (finiteGeneralKrausInstrumentConditionalDensity R n
        (finiteGeneralKrausInstrumentConditionalDensity Q m
          (finiteGeneralKrausInstrumentConditionalDensity P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht))
    (hv : 0 < finiteGeneralKrausInstrumentOutcomeProbability T p
      (finiteGeneralKrausInstrumentConditionalDensity S o
        (finiteGeneralKrausInstrumentConditionalDensity R n
          (finiteGeneralKrausInstrumentConditionalDensity Q m
            (finiteGeneralKrausInstrumentConditionalDensity P l
              (finiteGeneralKrausInstrumentConditionalDensity N j
                (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu))
    (hw : 0 < finiteGeneralKrausInstrumentOutcomeProbability U q
      (finiteGeneralKrausInstrumentConditionalDensity T p
        (finiteGeneralKrausInstrumentConditionalDensity S o
          (finiteGeneralKrausInstrumentConditionalDensity R n
            (finiteGeneralKrausInstrumentConditionalDensity Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv)) :
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T
                      (finiteGeneralKrausInstrumentCompose U V))))))))
        (k, (j, (l, (m, (n, (o, (p, (q, r)))))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  (finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) *
                    (finiteGeneralKrausInstrumentOutcomeProbability U q
                      (finiteGeneralKrausInstrumentConditionalDensity T p
                        (finiteGeneralKrausInstrumentConditionalDensity S o
                          (finiteGeneralKrausInstrumentConditionalDensity R n
                            (finiteGeneralKrausInstrumentConditionalDensity Q m
                              (finiteGeneralKrausInstrumentConditionalDensity P l
                                (finiteGeneralKrausInstrumentConditionalDensity N j
                                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv) *
                      finiteGeneralKrausInstrumentOutcomeProbability V r
                        (finiteGeneralKrausInstrumentConditionalDensity U q
                          (finiteGeneralKrausInstrumentConditionalDensity T p
                            (finiteGeneralKrausInstrumentConditionalDensity S o
                              (finiteGeneralKrausInstrumentConditionalDensity R n
                                (finiteGeneralKrausInstrumentConditionalDensity Q m
                                  (finiteGeneralKrausInstrumentConditionalDensity P l
                                    (finiteGeneralKrausInstrumentConditionalDensity N j
                                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv) hw)))))))) := by
  have houter :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain
      M (finiteGeneralKrausInstrumentCompose N
        (finiteGeneralKrausInstrumentCompose P
          (finiteGeneralKrausInstrumentCompose Q
            (finiteGeneralKrausInstrumentCompose R
              (finiteGeneralKrausInstrumentCompose S
                (finiteGeneralKrausInstrumentCompose T
                  (finiteGeneralKrausInstrumentCompose U V)))))))
      k (j, (l, (m, (n, (o, (p, (q, r))))))) state hp
  have hinner :=
    finiteGeneralKrausInstrumentSequentialOutcomeProbability_eightStage_chain
      N P Q R S T U V j l m n o p q r
      (finiteGeneralKrausInstrumentConditionalDensity M k state hp)
      hq hr hs ht hu hv hw
  calc
    finiteGeneralKrausInstrumentOutcomeProbability
        (finiteGeneralKrausInstrumentCompose M
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T
                      (finiteGeneralKrausInstrumentCompose U V))))))))
        (k, (j, (l, (m, (n, (o, (p, (q, r)))))))) state =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        finiteGeneralKrausInstrumentOutcomeProbability
          (finiteGeneralKrausInstrumentCompose N
            (finiteGeneralKrausInstrumentCompose P
              (finiteGeneralKrausInstrumentCompose Q
                (finiteGeneralKrausInstrumentCompose R
                  (finiteGeneralKrausInstrumentCompose S
                    (finiteGeneralKrausInstrumentCompose T
                      (finiteGeneralKrausInstrumentCompose U V)))))))
          (j, (l, (m, (n, (o, (p, (q, r)))))))
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) :=
      houter
    _ =
      finiteGeneralKrausInstrumentOutcomeProbability M k state *
        (finiteGeneralKrausInstrumentOutcomeProbability N j
          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) *
          (finiteGeneralKrausInstrumentOutcomeProbability P l
            (finiteGeneralKrausInstrumentConditionalDensity N j
              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) *
            (finiteGeneralKrausInstrumentOutcomeProbability Q m
              (finiteGeneralKrausInstrumentConditionalDensity P l
                (finiteGeneralKrausInstrumentConditionalDensity N j
                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) *
              (finiteGeneralKrausInstrumentOutcomeProbability R n
                (finiteGeneralKrausInstrumentConditionalDensity Q m
                  (finiteGeneralKrausInstrumentConditionalDensity P l
                    (finiteGeneralKrausInstrumentConditionalDensity N j
                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) *
                (finiteGeneralKrausInstrumentOutcomeProbability S o
                  (finiteGeneralKrausInstrumentConditionalDensity R n
                    (finiteGeneralKrausInstrumentConditionalDensity Q m
                      (finiteGeneralKrausInstrumentConditionalDensity P l
                        (finiteGeneralKrausInstrumentConditionalDensity N j
                          (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) *
                  (finiteGeneralKrausInstrumentOutcomeProbability T p
                    (finiteGeneralKrausInstrumentConditionalDensity S o
                      (finiteGeneralKrausInstrumentConditionalDensity R n
                        (finiteGeneralKrausInstrumentConditionalDensity Q m
                          (finiteGeneralKrausInstrumentConditionalDensity P l
                            (finiteGeneralKrausInstrumentConditionalDensity N j
                              (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) *
                    (finiteGeneralKrausInstrumentOutcomeProbability U q
                      (finiteGeneralKrausInstrumentConditionalDensity T p
                        (finiteGeneralKrausInstrumentConditionalDensity S o
                          (finiteGeneralKrausInstrumentConditionalDensity R n
                            (finiteGeneralKrausInstrumentConditionalDensity Q m
                              (finiteGeneralKrausInstrumentConditionalDensity P l
                                (finiteGeneralKrausInstrumentConditionalDensity N j
                                  (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv) *
                      finiteGeneralKrausInstrumentOutcomeProbability V r
                        (finiteGeneralKrausInstrumentConditionalDensity U q
                          (finiteGeneralKrausInstrumentConditionalDensity T p
                            (finiteGeneralKrausInstrumentConditionalDensity S o
                              (finiteGeneralKrausInstrumentConditionalDensity R n
                                (finiteGeneralKrausInstrumentConditionalDensity Q m
                                  (finiteGeneralKrausInstrumentConditionalDensity P l
                                    (finiteGeneralKrausInstrumentConditionalDensity N j
                                      (finiteGeneralKrausInstrumentConditionalDensity M k state hp) hq) hr) hs) ht) hu) hv) hw)))))))) := by
          rw [hinner]
          ring

