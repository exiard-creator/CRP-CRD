import Mathlib

/-!
# Finite apparatus-overlap decoherence model

A two-branch, two-dimensional-environment specialization of
Proposition 8.21 in "Complementary Relational Dynamics and
Three-Dimensional Closure".

The reduced off-diagonal system coherence is the original branch
coherence multiplied by the apparatus-state overlap. Its magnitude
therefore contracts by exactly the overlap magnitude and vanishes
for orthogonal records. The total correlated branch norm is retained
when the apparatus states are normalized. This is a finite algebraic
model, not a general partial-trace theorem.
-/

namespace CRPCRD

/-- A normalized two-component complex apparatus state. -/
abbrev FiniteApparatusState2 := ℂ × ℂ

/-- Complex inner product of two finite apparatus states. -/
def finiteApparatusInner
    (e f : FiniteApparatusState2) : ℂ :=
  Complex.conj e.1 * f.1 + Complex.conj e.2 * f.2

/-- Overlap of the two apparatus records, with the orientation
appearing in the reduced off-diagonal system element. -/
def finiteApparatusOverlap
    (e0 e1 : FiniteApparatusState2) : ℂ :=
  finiteApparatusInner e1 e0

/-- Initial coherence between two system branches. -/
def finiteBranchCoherence (c0 c1 : ℂ) : ℂ :=
  c0 * Complex.conj c1

/-- Reduced off-diagonal system coherence after correlating each
branch with its apparatus record. -/
def finiteReducedOffDiagonal
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2) : ℂ :=
  finiteBranchCoherence c0 c1 * finiteApparatusOverlap e0 e1

/-- The reduced coherence factors exactly into branch coherence
times apparatus overlap. -/
theorem finiteReducedOffDiagonal_factor
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2) :
    finiteReducedOffDiagonal c0 c1 e0 e1 =
      finiteBranchCoherence c0 c1 * finiteApparatusOverlap e0 e1 := rfl

/-- The magnitude of local coherence is suppressed by the magnitude
of the apparatus overlap. -/
theorem finiteReducedOffDiagonal_abs
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2) :
    Complex.abs (finiteReducedOffDiagonal c0 c1 e0 e1) =
      Complex.abs c0 * Complex.abs c1 *
        Complex.abs (finiteApparatusOverlap e0 e1) := by
  simp [finiteReducedOffDiagonal, finiteBranchCoherence,
    finiteApparatusOverlap, finiteApparatusInner,
    Complex.abs_mul]

/-- If the apparatus records are orthogonal, the reduced local
off-diagonal coherence vanishes exactly. -/
theorem finiteReducedOffDiagonal_eq_zero_of_orthogonal
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2)
    (horth : finiteApparatusOverlap e0 e1 = 0) :
    finiteReducedOffDiagonal c0 c1 e0 e1 = 0 := by
  simp [finiteReducedOffDiagonal, horth]

/-- If the record overlap is at most ε, the residual local coherence
is bounded by the original branch coherence times ε. -/
theorem finiteReducedOffDiagonal_abs_le
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hoverlap : Complex.abs (finiteApparatusOverlap e0 e1) ≤ ε) :
    Complex.abs (finiteReducedOffDiagonal c0 c1 e0 e1) ≤
      Complex.abs c0 * Complex.abs c1 * ε := by
  rw [finiteReducedOffDiagonal_abs]
  exact mul_le_mul_of_nonneg_left hoverlap
    (mul_nonneg (abs_nonneg c0) (abs_nonneg c1))

/-- Squared norm of a two-component apparatus state. -/
def finiteApparatusNormSq (e : FiniteApparatusState2) : ℝ :=
  Complex.normSq e.1 + Complex.normSq e.2

/-- Total squared norm of the two branch–apparatus components before
the apparatus is ignored. -/
def finiteCorrelatedBranchNormSq
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2) : ℝ :=
  Complex.normSq c0 * finiteApparatusNormSq e0 +
    Complex.normSq c1 * finiteApparatusNormSq e1

/-- The full correlated state retains the original branch norm when
both apparatus records are normalized. -/
theorem finiteCorrelatedBranchNormSq_eq
    (c0 c1 : ℂ) (e0 e1 : FiniteApparatusState2)
    (he0 : finiteApparatusNormSq e0 = 1)
    (he1 : finiteApparatusNormSq e1 = 1) :
    finiteCorrelatedBranchNormSq c0 c1 e0 e1 =
      Complex.normSq c0 + Complex.normSq c1 := by
  simp [finiteCorrelatedBranchNormSq, he0, he1]

end CRPCRD
