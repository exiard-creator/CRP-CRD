import Mathlib
import CRPCRD.FiniteDensityCommonShift

/-!
# Order-independent shift witnesses

This module removes the ordering condition from shift-witness
independence by splitting on the total order of the two shifts.
It also packages the common-shift density states as witnesses for
the original trace-one Hermitian matrices.

No existing definitions or claims are modified. The user-managed
error/ directory is not part of this change.
-/ 

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Corrected readout values from any two admissible shift witnesses
for the same operator agree, without an ordering assumption on their
shifts. The proof reduces to the existing ordered result using
`le_total`. -/
theorem finiteDensityAffineShiftWitnessValue_independent_any_order
    (R : FiniteDensityDomainAffineReadout ι)
    {A : Matrix ι ι ℂ}
    (τ : FiniteGeneralDensityState ι) (n : ℝ) (hn : 0 < n)
    (Ws Wt : FiniteDensityAffineShiftWitness A τ n) :
    finiteDensityAffineShiftWitnessValue R τ n Ws =
      finiteDensityAffineShiftWitnessValue R τ n Wt := by
  rcases le_total Ws.shift Wt.shift with hst | hts
  · exact
      (finiteDensityAffineShiftWitnessValue_independent
        R τ n hn Wt Ws hst).symm
  · exact
      finiteDensityAffineShiftWitnessValue_independent
        R τ n hn Ws Wt hts

/-- The three density states supplied by the common-shift theorem
determine shift witnesses, all at the same shift, for A, B, and
r A + (1-r) B. Their density-state matrices retain the same affine
relation. -/
theorem finiteDensityCommonShift_witnesses
    (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htraceA : Matrix.trace A = 1)
    (htraceB : Matrix.trace B = 1)
    (r : ℝ)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    ∃ s : ℝ, 0 ≤ s ∧
      ∃ (WA : FiniteDensityAffineShiftWitness A
          (finiteDensityMaximallyMixedState hn) (Fintype.card ι : ℝ))
        (WB : FiniteDensityAffineShiftWitness B
          (finiteDensityMaximallyMixedState hn) (Fintype.card ι : ℝ))
        (WC : FiniteDensityAffineShiftWitness
          ((r : ℂ) • A + ((1 - r : ℝ) : ℂ) • B)
          (finiteDensityMaximallyMixedState hn) (Fintype.card ι : ℝ)),
        WA.shift = s ∧ WB.shift = s ∧ WC.shift = s ∧
          WC.state.matrix =
            (r : ℂ) • WA.state.matrix +
              ((1 - r : ℝ) : ℂ) • WB.state.matrix := by
  let τ := finiteDensityMaximallyMixedState hn
  let n : ℝ := Fintype.card ι
  have hcommon :=
    finiteDensityCommonShift_affine A B hA hB htraceA htraceB r hn
  rcases hcommon with
    ⟨s, hs, ρA, ρB, ρC, hAeq, hBeq, hCeq, hρrel⟩
  let WA : FiniteDensityAffineShiftWitness A τ n :=
    { shift := s
      state := ρA
      shift_nonneg := hs
      denominator_pos := by positivity
      shift_equation := by simpa [τ, n] using hAeq }
  let WB : FiniteDensityAffineShiftWitness B τ n :=
    { shift := s
      state := ρB
      shift_nonneg := hs
      denominator_pos := by positivity
      shift_equation := by simpa [τ, n] using hBeq }
  have hrealComplex (x : ℝ) (M : Matrix ι ι ℂ) :
      x • M = (x : ℂ) • M := by
    ext i j
    simp [Matrix.smul_apply, Algebra.smul_def]
  have hCeqComplex :
      ((r : ℂ) • A + ((1 - r : ℝ) : ℂ) • B) =
        ((1 + (Fintype.card ι : ℝ) * s : ℝ) : ℂ) • ρC.matrix -
          (((Fintype.card ι : ℝ) * s : ℝ) : ℂ) • τ.matrix := by
    rw [← hrealComplex r A, ← hrealComplex (1 - r) B] at hCeq
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hCeq
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Algebra.smul_def, smul_eq_mul] at hij ⊢
    push_cast at hij ⊢
    exact hij
  let WC : FiniteDensityAffineShiftWitness
      ((r : ℂ) • A + ((1 - r : ℝ) : ℂ) • B) τ n :=
    { shift := s
      state := ρC
      shift_nonneg := hs
      denominator_pos := by positivity
      shift_equation := by simpa [τ, n] using hCeqComplex }
  refine ⟨s, hs, WA, WB, WC, rfl, rfl, rfl, ?_⟩
  simpa [WA, WB, WC] using hρrel

end

end CRPCRD
