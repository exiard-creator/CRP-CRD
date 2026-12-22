import Mathlib
import CRPCRD.FiniteDensityQuadraticFormBounds

/-!
# Existence of affine-shift witnesses and the trace-one extension

The entrywise quadratic-form estimate gives a nonnegative scalar shift
for every finite-dimensional Hermitian matrix. After normalization,
this constructs a density state and a witness for the existing affine
shift equation. The resulting corrected readout is defined on the
trace-one Hermitian hyperplane and agrees with the original density
readout on density matrices.

All constructions are finite-dimensional. Existing theorem and
definition types are retained. The data-valued witness declaration is
a noncomputable def rather than a theorem, because its result is a
structure in Type rather than a proposition; its result type is
unchanged. Only error/error.md is updated as the diagnostic checklist;
all other files under error/ are untouched. A local Lean 4.19.0 /
Mathlib 4.19.0 build is still required.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar shift given by the entrywise absolute sum makes a
Hermitian matrix positive semidefinite. -/
theorem finiteDensityShiftedMatrix_posSemidef
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    let s : ℝ := ∑ i, ∑ j, ‖A i j‖
    Matrix.PosSemidef (A + (s : ℂ) • (1 : Matrix ι ι ℂ)) := by
  dsimp
  let s : ℝ := ∑ i, ∑ j, ‖A i j‖
  have hs : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg fun i hi =>
      Finset.sum_nonneg fun j hj => norm_nonneg _
  have hshiftHerm :
      ((s : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, Matrix.one_apply, Complex.conj_ofReal]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Matrix.smul_apply, Matrix.one_apply, hij, hji,
        Complex.conj_ofReal]
  have hBherm :
      (A + (s : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    hA.add hshiftHerm
  refine ⟨hBherm, ?_⟩
  intro x
  let S : ℝ := ∑ k, ‖x k‖ ^ 2
  let q : ℂ := dotProduct (star x) (A *ᵥ x)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun k hk => sq_nonneg (‖x k‖)
  have hnormSum : dotProduct (star x) x = (S : ℂ) := by
    simp [dotProduct, S, Complex.conj_mul']
  have hbound : ‖q‖ ≤ s * S := by
    dsimp [q, s, S]
    rw [finiteDensityQuadraticForm_component_sum]
    exact finiteDensityQuadraticForm_abs_le_entrySum_times_normSq A x
  have hrealLower : -(s * S) ≤ q.re := by
    have habs : |q.re| ≤ s * S :=
      le_trans (Complex.abs_re_le_norm q) hbound
    exact (abs_le.mp habs).1
  have hAij (i j : ι) : (starRingEnd ℂ) (A j i) = A i j := by
    simpa using hA.apply i j
  have hqstar : star q = q := by
    dsimp [q]
    rw [finiteDensityQuadraticForm_component_sum]
    simp only [map_sum, map_mul, star_mul, star_star,
      starRingEnd_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hAij i j]
    ring
  have hqim : q.im = 0 := by
    have h := congrArg Complex.im hqstar
    have hneg : -q.im = q.im := by simpa using h
    linarith
  have hqplus : 0 ≤ q + (s * S : ℂ) := by
    rw [Complex.nonneg_iff]
    constructor
    · have hr : 0 ≤ q.re + s * S := by
        linarith
      simpa using hr
    · simp [hqim]
  have hmul :
      ((s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x = (s : ℂ) • x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.one_apply, Finset.sum_ite_eq']
  have hshiftQuadratic :
      dotProduct (star x)
        (((s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) =
        (s * S : ℂ) := by
    calc
      dotProduct (star x)
          (((s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) =
          dotProduct (star x) ((s : ℂ) • x) := by rw [hmul]
      _ = (s : ℂ) * dotProduct (star x) x := by
        rw [dotProduct_smul]
        simp [smul_eq_mul]
      _ = (s * S : ℂ) := by rw [hnormSum]; simp
  have hquadratic :
      dotProduct (star x)
        ((A + (s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) =
        q + (s * S : ℂ) := by
    calc
      dotProduct (star x)
          ((A + (s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) =
          dotProduct (star x)
            (A *ᵥ x + ((s : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) := by
              rw [Matrix.add_mulVec]
      _ = q + (s * S : ℂ) := by
            rw [dotProduct_add, hshiftQuadratic]
            rfl
  change 0 ≤ dotProduct (star x) ((A + (s : ℂ) •
    (1 : Matrix ι ι ℂ)) *ᵥ x)
  rw [hquadratic]
  exact hqplus

/-- The maximally mixed density state I/n, where n is the finite
matrix dimension. -/
def finiteDensityMaximallyMixedState
    (hn : 0 < (Fintype.card ι : ℝ)) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) •
      (1 : Matrix ι ι ℂ)
  positive :=
    finiteDensityAffine_posSemidef_real_smul
      (1 : Matrix ι ι ℂ) Matrix.PosSemidef.one
      (1 / (Fintype.card ι : ℝ)) (by positivity)
  trace_one := by
    simp [Matrix.trace_smul, Matrix.trace, Matrix.one_apply]
    push_cast
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hn)
    rw [div_self hcard]

/-- Every trace-one Hermitian matrix has a witness for the existing
affine-shift equation. The shift is the entrywise absolute sum and
the reference state is maximally mixed. -/
noncomputable def finiteDensityAffineShiftWitness_exists
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (htrace : Matrix.trace A = 1)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    FiniteDensityAffineShiftWitness A
      (finiteDensityMaximallyMixedState hn)
      (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  let s : ℝ := ∑ i, ∑ j, ‖A i j‖
  let B : Matrix ι ι ℂ := A + (s : ℂ) • (1 : Matrix ι ι ℂ)
  let d : ℝ := 1 + n * s
  have hs : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg fun i hi =>
      Finset.sum_nonneg fun j hj => norm_nonneg _
  have hd : 0 < d := by
    dsimp [d, n]
    positivity
  have hB : Matrix.PosSemidef B := by
    simpa [B, s] using finiteDensityShiftedMatrix_posSemidef A hA
  have hBtrace : Matrix.trace B = (d : ℂ) := by
    calc
      Matrix.trace B =
          Matrix.trace A +
            (s : ℂ) * (Fintype.card ι : ℂ) := by
              simp [B, Matrix.trace, Matrix.add_apply, Matrix.smul_apply,
                Matrix.one_apply, Finset.sum_add_distrib, nsmul_eq_mul]
      _ = (d : ℂ) := by
            rw [htrace]
            simp [d, n]
            push_cast
            exact mul_comm _ _
  let ρ : FiniteGeneralDensityState ι :=
    { matrix := ((1 / d : ℝ) : ℂ) • B
      positive :=
        finiteDensityAffine_posSemidef_real_smul B hB
          (1 / d) (by positivity)
      trace_one := by
        rw [Matrix.trace_smul, hBtrace]
        push_cast
        field_simp [ne_of_gt hd] <;> ring }
  have hscale : ((d : ℝ) : ℂ) • ρ.matrix = B := by
    simp [ρ, smul_smul] <;>
      field_simp [ne_of_gt hd] <;> ring
  have hτscale :
      ((n * s : ℝ) : ℂ) •
          (finiteDensityMaximallyMixedState
            (ι := ι) (by simpa [n] using hn)).matrix =
        ((s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [finiteDensityMaximallyMixedState, n, Matrix.smul_apply,
        Matrix.one_apply]
      push_cast
      have hnC : (Fintype.card ι : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hn)
      field_simp [hnC]
      ring
    · simp [finiteDensityMaximallyMixedState, n, Matrix.smul_apply,
        Matrix.one_apply, hij]
  refine ⟨s, ρ, hs, hd, ?_⟩
  calc
    A = B - ((s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      dsimp [B]
      simp [add_sub_cancel_right]
    _ = ((d : ℝ) : ℂ) • ρ.matrix -
          ((n * s : ℝ) : ℂ) •
            (finiteDensityMaximallyMixedState
              (ι := ι) (by simpa [n] using hn)).matrix := by
      rw [hscale, hτscale]

/-- The trace-one Hermitian hyperplane, as a subtype of all matrices. -/
def FiniteTraceOneHermitianMatrix (ι : Type*)
    [Fintype ι] [DecidableEq ι] :=
  {A : Matrix ι ι ℂ // A.IsHermitian ∧ Matrix.trace A = 1}

/-- The unconditional affine extension of a density-domain affine
readout to the entire trace-one Hermitian hyperplane. -/
noncomputable def finiteDensityAffineExtendedReadout
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (A : FiniteTraceOneHermitianMatrix ι) : ℝ :=
  let τ := finiteDensityMaximallyMixedState hn
  let W := finiteDensityAffineShiftWitness_exists
    A.1 A.2.1 A.2.2 hn
  finiteDensityAffineShiftWitnessValue
    R τ (Fintype.card ι : ℝ) W

/-- On density matrices, the hyperplane extension is exactly the
original density-domain readout. -/
theorem finiteDensityAffineExtendedReadout_eq_on_density
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ρ : FiniteGeneralDensityState ι) :
    finiteDensityAffineExtendedReadout R hn
      ⟨ρ.matrix, ρ.positive.isHermitian, ρ.trace_one⟩ =
      R.value ρ := by
  let τ := finiteDensityMaximallyMixedState hn
  let W := finiteDensityAffineShiftWitness_exists
    ρ.matrix ρ.positive.isHermitian ρ.trace_one hn
  let W0 : FiniteDensityAffineShiftWitness ρ.matrix τ
      (Fintype.card ι : ℝ) :=
    { shift := 0
      state := ρ
      shift_nonneg := le_rfl
      denominator_pos := by norm_num
      shift_equation := by simp }
  have hts : W0.shift ≤ W.shift := by
    simpa [W0] using W.shift_nonneg
  have hrel :=
    finiteDensityAffineShiftWitness_mixture
      τ (Fintype.card ι : ℝ) hn W W0 hts
  have hα0 :
      0 ≤ (1 + (Fintype.card ι : ℝ) * W0.shift) /
        (1 + (Fintype.card ι : ℝ) * W.shift) := by
    positivity
  have hα1 :
      (1 + (Fintype.card ι : ℝ) * W0.shift) /
        (1 + (Fintype.card ι : ℝ) * W.shift) ≤ 1 := by
    apply (div_le_one W.denominator_pos).2
    nlinarith [W0.shift_nonneg, hts]
  change finiteDensityAffineShiftWitnessValue
    R τ (Fintype.card ι : ℝ) W = R.value ρ
  unfold finiteDensityAffineShiftWitnessValue
  rw [hrel]
  rw [R.binary_affine ρ τ
    ((1 + (Fintype.card ι : ℝ) * W0.shift) /
      (1 + (Fintype.card ι : ℝ) * W.shift)) hα0 hα1]
  simp [W0, finiteDensityAffineShiftWitnessValue]
  field_simp [ne_of_gt W.denominator_pos]
  <;> ring

end

end CRPCRD
