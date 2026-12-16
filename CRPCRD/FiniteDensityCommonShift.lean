import Mathlib
import CRPCRD.FiniteDensityAffineShiftExistence

/-!
# A common affine shift for three trace-one Hermitian matrices

The sum of three admissible nonnegative shifts is a common shift.
Raising each witness to that shift gives density states preserving
the real affine relation. No pre-existing declarations are modified.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Raise an affine-shift witness to any larger nonnegative shift.
The new density state is the corresponding convex mixture with the
reference state. -/
def finiteDensityAffineShiftWitness_raise
    {A : Matrix ι ι ℂ}
    (τ : FiniteGeneralDensityState ι) (n s : ℝ)
    (hn : 0 < n)
    (W : FiniteDensityAffineShiftWitness A τ n)
    (hs : W.shift ≤ s) :
    FiniteDensityAffineShiftWitness A τ n where
  shift := s
  state :=
    finiteDensityConvexMix W.state τ
      ((1 + n * W.shift) / (1 + n * s))
      (by positivity)
      (by
        apply (div_le_one (by positivity)).2
        nlinarith [W.shift_nonneg, hs])
  shift_nonneg := le_trans W.shift_nonneg hs
  denominator_pos := by positivity
  shift_equation := by
    have hα :
        (1 + n * s) *
          ((1 + n * W.shift) / (1 + n * s)) =
          1 + n * W.shift := by
      field_simp [ne_of_gt (show 0 < 1 + n * s by positivity)]
    have hβ :
        (1 + n * s) *
          (1 - (1 + n * W.shift) / (1 + n * s)) -
          n * s = -n * W.shift := by
      field_simp [ne_of_gt (show 0 < 1 + n * s by positivity)]
      <;> ring
    ext i j
    have hW := congrArg (fun M : Matrix ι ι ℂ => M i j) W.shift_equation
    simp only [Matrix.sub_apply, Matrix.smul_apply] at hW
    simp [finiteDensityConvexMix, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.add_apply]
    push_cast
    rw [hα, hβ]
    simpa using hW

/-- Three trace-one Hermitian matrices A, B, and
C = r A + (1-r) B admit a common nonnegative shift s. The normalized
shifted matrices are density states and preserve the same real
affine relation. -/
theorem finiteDensityCommonShift_affine
    (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htraceA : Matrix.trace A = 1)
    (htraceB : Matrix.trace B = 1)
    (r : ℝ)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    ∃ s : ℝ, 0 ≤ s ∧
      ∃ ρA ρB ρC : FiniteGeneralDensityState ι,
        A =
          ((1 + (Fintype.card ι : ℝ) * s : ℝ) : ℂ) • ρA.matrix -
            (((Fintype.card ι : ℝ) * s : ℝ) : ℂ) •
              (finiteDensityMaximallyMixedState hn).matrix ∧
        B =
          ((1 + (Fintype.card ι : ℝ) * s : ℝ) : ℂ) • ρB.matrix -
            (((Fintype.card ι : ℝ) * s : ℝ) : ℂ) •
              (finiteDensityMaximallyMixedState hn).matrix ∧
        r • A + (1 - r) • B =
          ((1 + (Fintype.card ι : ℝ) * s : ℝ) : ℂ) • ρC.matrix -
            (((Fintype.card ι : ℝ) * s : ℝ) : ℂ) •
              (finiteDensityMaximallyMixedState hn).matrix ∧
        ρC.matrix = (r : ℂ) • ρA.matrix + ((1 - r : ℝ) : ℂ) • ρB.matrix := by
  let τ := finiteDensityMaximallyMixedState hn
  let n : ℝ := Fintype.card ι
  let C : Matrix ι ι ℂ := (r : ℂ) • A + ((1 - r : ℝ) : ℂ) • B
  have hC : C.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [C, Matrix.add_apply, Matrix.smul_apply,
      hA.apply, hB.apply, Complex.conj_ofReal]
  have htraceC : Matrix.trace C = 1 := by
    simp [C, Matrix.trace_add, Matrix.trace_smul,
      htraceA, htraceB, Complex.ofReal_mul]
    ring
  let WA := finiteDensityAffineShiftWitness_exists A hA htraceA hn
  let WB := finiteDensityAffineShiftWitness_exists B hB htraceB hn
  let WC := finiteDensityAffineShiftWitness_exists C hC htraceC hn
  let s : ℝ := WA.shift + WB.shift + WC.shift
  have hsA : WA.shift ≤ s := by
    dsimp [s]
    linarith [WB.shift_nonneg, WC.shift_nonneg]
  have hsB : WB.shift ≤ s := by
    dsimp [s]
    linarith [WA.shift_nonneg, WC.shift_nonneg]
  have hsC : WC.shift ≤ s := by
    dsimp [s]
    linarith [WA.shift_nonneg, WB.shift_nonneg]
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith [WA.shift_nonneg, WB.shift_nonneg, WC.shift_nonneg]
  let WAs := finiteDensityAffineShiftWitness_raise τ n s
    (by simpa [n] using hn) WA hsA
  let WBs := finiteDensityAffineShiftWitness_raise τ n s
    (by simpa [n] using hn) WB hsB
  let WCs := finiteDensityAffineShiftWitness_raise τ n s
    (by simpa [n] using hn) WC hsC
  refine ⟨s, hs, WAs.state, WBs.state, WCs.state, ?_, ?_, ?_, ?_⟩
  · simpa [WAs, WA, τ, n] using WAs.shift_equation
  · simpa [WBs, WB, τ, n] using WBs.shift_equation
  · simpa [WCs, WC, C, τ, n] using WCs.shift_equation
  · have hden : (1 + n * s : ℝ) ≠ 0 := by positivity
    ext i j
    have ha := congrArg (fun M : Matrix ι ι ℂ => M i j) WAs.shift_equation
    have hb := congrArg (fun M : Matrix ι ι ℂ => M i j) WBs.shift_equation
    have hc := congrArg (fun M : Matrix ι ι ℂ => M i j) WCs.shift_equation
    simp only [Matrix.sub_apply, Matrix.smul_apply] at ha hb hc
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply]
    have hmul :
        ((1 + n * s : ℝ) : ℂ) *
          (WCs.state.matrix i j -
            (r : ℂ) * WAs.state.matrix i j -
            ((1 - r : ℝ) : ℂ) * WBs.state.matrix i j) = 0 := by
      simp [C] at hc
      push_cast at ha hb hc ⊢
      linear_combination hc - (r : ℂ) * ha -
        ((1 - r : ℝ) : ℂ) * hb
    have hdiff :=
      (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hden)
    linear_combination hdiff

end

end CRPCRD
