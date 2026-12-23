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
    FiniteDensityAffineShiftWitness A τ n := by
  have hs0 : 0 ≤ s := le_trans W.shift_nonneg hs
  have hns : 0 ≤ n * s := mul_nonneg hn.le hs0
  have hden : 0 < 1 + n * s := by linarith
  have hnum : 0 < 1 + n * W.shift := by
    have hnW : 0 ≤ n * W.shift :=
      mul_nonneg hn.le W.shift_nonneg
    linarith
  have hα0 :
      0 ≤ (1 + n * W.shift) / (1 + n * s) :=
    div_nonneg (le_of_lt hnum) (le_of_lt hden)
  have hα1 :
      (1 + n * W.shift) / (1 + n * s) ≤ 1 := by
    apply (div_le_one hden).2
    have hmul : n * W.shift ≤ n * s :=
      mul_le_mul_of_nonneg_left hs hn.le
    linarith
  refine
    { shift := s
      state := finiteDensityConvexMix W.state τ
        ((1 + n * W.shift) / (1 + n * s)) hα0 hα1
      shift_nonneg := hs0
      denominator_pos := hden
      shift_equation := ?_ }
  ext i j
  have hWij := congrArg (fun M : Matrix ι ι ℂ => M i j) W.shift_equation
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hWij
  simp only [finiteDensityConvexMix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hdenC : (1 + (n : ℂ) * (s : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt hden)
  push_cast at hWij ⊢
  field_simp [hdenC] at hWij ⊢
  ring_nf at hWij ⊢
  linear_combination hWij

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
  have hrealComplex (x : ℝ) (M : Matrix ι ι ℂ) :
      x • M = (x : ℂ) • M := by
    ext i j
    simp [Matrix.smul_apply, Algebra.smul_def]
  have hWAsShift : WAs.shift = s := rfl
  have hWBsShift : WBs.shift = s := rfl
  have hWCsShift : WCs.shift = s := rfl
  refine ⟨s, hs, WAs.state, WBs.state, WCs.state, ?_, ?_, ?_, ?_⟩
  · simpa [τ, n, hWAsShift] using WAs.shift_equation
  · simpa [τ, n, hWBsShift] using WBs.shift_equation
  · rw [hrealComplex r A, hrealComplex (1 - r) B]
    ext i j
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j)
      WCs.shift_equation
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Algebra.smul_def, smul_eq_mul] at h ⊢
    rw [hWCsShift] at h
    simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h ⊢
    simpa [τ, n] using h
  · have hn0 : 0 < n := by simpa [n] using hn
    have hns : 0 ≤ n * s := mul_nonneg hn0.le hs
    have hdenPos : 0 < 1 + n * s := by linarith
    have hden : (1 + n * s : ℝ) ≠ 0 := ne_of_gt hdenPos
    ext i j
    have ha := congrArg (fun M : Matrix ι ι ℂ => M i j) WAs.shift_equation
    have hb := congrArg (fun M : Matrix ι ι ℂ => M i j) WBs.shift_equation
    have hc := congrArg (fun M : Matrix ι ι ℂ => M i j) WCs.shift_equation
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha hb hc
    rw [hWAsShift] at ha
    rw [hWBsShift] at hb
    rw [hWCsShift] at hc
    simp [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc
    push_cast at ha hb hc
    have hmul :
        (1 + (n : ℂ) * (s : ℂ)) *
          (WCs.state.matrix i j -
            (r : ℂ) * WAs.state.matrix i j -
            (1 - (r : ℂ)) * WBs.state.matrix i j) = 0 := by
      calc
        (1 + (n : ℂ) * (s : ℂ)) *
            (WCs.state.matrix i j -
              (r : ℂ) * WAs.state.matrix i j -
              (1 - (r : ℂ)) * WBs.state.matrix i j) =
            ((1 + (n : ℂ) * (s : ℂ)) * WCs.state.matrix i j -
                (n : ℂ) * (s : ℂ) * τ.matrix i j) -
              (r : ℂ) *
                ((1 + (n : ℂ) * (s : ℂ)) * WAs.state.matrix i j -
                  (n : ℂ) * (s : ℂ) * τ.matrix i j) -
              (1 - (r : ℂ)) *
                ((1 + (n : ℂ) * (s : ℂ)) * WBs.state.matrix i j -
                  (n : ℂ) * (s : ℂ) * τ.matrix i j) := by ring
        _ = 0 := by
          rw [← hc, ← ha, ← hb]
          ring
    have hdiff :
        WCs.state.matrix i j -
          (r : ℂ) * WAs.state.matrix i j -
          (1 - (r : ℂ)) * WBs.state.matrix i j = 0 := by
      exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hden)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_sub]
    linear_combination hdiff <;> ring

end

end CRPCRD
