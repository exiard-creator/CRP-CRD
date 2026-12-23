import Mathlib
import CRPCRD.FiniteDensityShiftWitnessIndependence

/-!
# Arbitrary-real affine preservation of the trace-one readout

The three coefficient ranges are reduced to the binary convex-affine
law on density states. The common-shift witnesses and order-independent
witness-value theorem then transfer the result to the trace-one extension.

This module adds declarations only. It does not modify existing
definitions or claims, and does not touch the user-managed error/ tree.
The code remains unverified until a local Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density-domain affine readout preserves every real affine
combination whenever the resulting matrix is also a density state.
The proof uses a convex decomposition in each of the three ranges
of the real coefficient. -/
theorem finiteDensityDomainAffineReadout_affine_real
    (R : FiniteDensityDomainAffineReadout ι)
    (ρA ρB ρC : FiniteGeneralDensityState ι) (r : ℝ)
    (hrel : ρC.matrix =
      (r : ℂ) • ρA.matrix + ((1 - r : ℝ) : ℂ) • ρB.matrix) :
    R.value ρC = r * R.value ρA + (1 - r) * R.value ρB := by
  by_cases hr0 : 0 ≤ r
  · by_cases hr1 : r ≤ 1
    · have hstate :
        ρC = finiteDensityConvexMix ρA ρB r hr0 hr1 := by
        apply FiniteGeneralDensityState.ext
        exact hrel
      rw [hstate]
      exact R.binary_affine ρA ρB r hr0 hr1
    · have hr : 1 < r := lt_of_not_ge hr1
      have ht0 : 0 ≤ 1 / r := by positivity
      have ht1 : 1 / r ≤ 1 := by
        apply (div_le_one (by linarith : 0 < r)).2
        linarith
      have hstate :
          ρA = finiteDensityConvexMix ρC ρB (1 / r) ht0 ht1 := by
        apply FiniteGeneralDensityState.ext
        ext i j
        have hrelij := congrArg (fun M : Matrix ι ι ℂ => M i j) hrel
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrelij
        simp only [finiteDensityConvexMix, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        push_cast at hrelij ⊢
        have hrne : r ≠ 0 := ne_of_gt (by linarith)
        have hrneC : (r : ℂ) ≠ 0 := by exact_mod_cast hrne
        field_simp [hrneC] at hrelij ⊢
        linear_combination (-2 : ℂ) * hrelij
      have hp := R.binary_affine ρC ρB (1 / r) ht0 ht1
      rw [← hstate] at hp
      have hrne : r ≠ 0 := ne_of_gt (lt_trans (by norm_num) hr)
      field_simp at hp
      nlinarith
  · have hr : r < 0 := lt_of_not_ge hr0
    have hden : 0 < 1 - r := by linarith
    have ht0 : 0 ≤ 1 / (1 - r) := by positivity
    have ht1 : 1 / (1 - r) ≤ 1 := by
      apply (div_le_one hden).2
      linarith
    have hstate :
        ρB = finiteDensityConvexMix ρC ρA (1 / (1 - r)) ht0 ht1 := by
      apply FiniteGeneralDensityState.ext
      ext i j
      have hrelij := congrArg (fun M : Matrix ι ι ℂ => M i j) hrel
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrelij
      simp only [finiteDensityConvexMix, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      push_cast at hrelij ⊢
      have hdenC : (1 - (r : ℂ)) ≠ 0 := by
        exact_mod_cast (ne_of_gt hden)
      field_simp [hdenC] at hrelij ⊢
      linear_combination (-2 : ℂ) * hrelij
    have hp := R.binary_affine ρC ρA (1 / (1 - r)) ht0 ht1
    rw [← hstate] at hp
    field_simp at hp
    nlinarith

/-- The unconditional trace-one affine extension preserves arbitrary
real two-point affine combinations. -/
theorem finiteDensityAffineExtendedReadout_affine_real
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (A B : FiniteTraceOneHermitianMatrix ι) (r : ℝ) :
    finiteDensityAffineExtendedReadout R hn
        ⟨(r : ℂ) • A.1 + ((1 - r : ℝ) : ℂ) • B.1,
          (by
            apply Matrix.IsHermitian.ext
            intro i j
            simp [Matrix.add_apply, Matrix.smul_apply,
              A.2.1.apply, B.2.1.apply, Complex.conj_ofReal]),
          (by
            simp [Matrix.trace_add, Matrix.trace_smul,
              A.2.2, B.2.2, Complex.ofReal_mul])⟩ =
      r * finiteDensityAffineExtendedReadout R hn A +
        (1 - r) * finiteDensityAffineExtendedReadout R hn B := by
  let C : Matrix ι ι ℂ :=
    (r : ℂ) • A.1 + ((1 - r : ℝ) : ℂ) • B.1
  have hC : C.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [C, Matrix.add_apply, Matrix.smul_apply,
      A.2.1.apply, B.2.1.apply, Complex.conj_ofReal]
  have htraceC : Matrix.trace C = 1 := by
    simp [C, Matrix.trace_add, Matrix.trace_smul,
      A.2.2, B.2.2, Complex.ofReal_mul]
  have hcommon := finiteDensityCommonShift_witnesses
    A.1 B.1 A.2.1 B.2.1 A.2.2 B.2.2 r hn
  rcases hcommon with
    ⟨s, hs, WA, WB, WC, hWAs, hWBs, hWCs, hρrel⟩
  let τ := finiteDensityMaximallyMixedState hn
  let n : ℝ := Fintype.card ι
  let X : FiniteTraceOneHermitianMatrix ι := ⟨C, hC, htraceC⟩
  let W0A := finiteDensityAffineShiftWitness_exists
    A.1 A.2.1 A.2.2 hn
  let W0B := finiteDensityAffineShiftWitness_exists
    B.1 B.2.1 B.2.2 hn
  let W0C := finiteDensityAffineShiftWitness_exists
    C hC htraceC hn
  have hvalueA :
      finiteDensityAffineExtendedReadout R hn A =
        finiteDensityAffineShiftWitnessValue R τ n WA := by
    unfold finiteDensityAffineExtendedReadout
    exact finiteDensityAffineShiftWitnessValue_independent_any_order
      R τ n hn W0A WA
  have hvalueB :
      finiteDensityAffineExtendedReadout R hn B =
        finiteDensityAffineShiftWitnessValue R τ n WB := by
    unfold finiteDensityAffineExtendedReadout
    exact finiteDensityAffineShiftWitnessValue_independent_any_order
      R τ n hn W0B WB
  have hvalueC :
      finiteDensityAffineExtendedReadout R hn X =
        finiteDensityAffineShiftWitnessValue R τ n WC := by
    unfold finiteDensityAffineExtendedReadout
    exact finiteDensityAffineShiftWitnessValue_independent_any_order
      R τ n hn W0C WC
  have hread := finiteDensityDomainAffineReadout_affine_real
    R WA.state WB.state WC.state r hρrel
  rw [hvalueA, hvalueB, hvalueC]
  change
    finiteDensityAffineShiftWitnessValue R τ n WC =
      r * finiteDensityAffineShiftWitnessValue R τ n WA +
        (1 - r) * finiteDensityAffineShiftWitnessValue R τ n WB
  simp only [finiteDensityAffineShiftWitnessValue]
  rw [hWAs, hWBs, hWCs]
  rw [hread]
  nlinarith

end

end CRPCRD
