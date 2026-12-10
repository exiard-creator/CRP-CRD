import Mathlib
import CRPCRD.FiniteDensityReadout

/-!
# Finite unitary kernel–connection feedback

A two-level, discrete-time analogue of the constructive feedback
system in Theorem 11.1 of
"Omnidirectional Complementary Relational Dynamics".

The density state evolves by a diagonal unitary phase conjugation,
which preserves its Hermitian trace-one positivity conditions.
A scalar connection coordinate is updated by a damped recurrence
with a bounded state readout; an explicit geometric bound prevents
finite-step growth beyond the stated estimate. This does not prove
the infinite-dimensional trace-class ODE, its continuous-time
well-posedness, or the general operator-norm estimate.
-/

namespace CRPCRD.Omnidirectional

/--
Conjugation by the diagonal two-level unitary
diag(exp(iθ), 1), represented as a rotation of the off-diagonal
coherence coordinate.
-/
def finiteUnitaryPhaseConjugation
    (θ : ℝ) (ρ : FiniteHermitianDensity2) : FiniteHermitianDensity2 where
  a := ρ.a
  d := ρ.d
  re := Real.cos θ * ρ.re - Real.sin θ * ρ.im
  im := Real.sin θ * ρ.re + Real.cos θ * ρ.im
  trace_one := ρ.trace_one
  positive := by
    have hcos : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hrot :
        (Real.cos θ * ρ.re - Real.sin θ * ρ.im) ^ 2 +
          (Real.sin θ * ρ.re + Real.cos θ * ρ.im) ^ 2 =
        ρ.re ^ 2 + ρ.im ^ 2 := by
      calc
        (Real.cos θ * ρ.re - Real.sin θ * ρ.im) ^ 2 +
            (Real.sin θ * ρ.re + Real.cos θ * ρ.im) ^ 2 =
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ρ.re ^ 2 +
              (Real.sin θ ^ 2 + Real.cos θ ^ 2) * ρ.im ^ 2 := by ring
        _ = ρ.re ^ 2 + ρ.im ^ 2 := by
          rw [hcos, Real.sin_sq_add_cos_sq θ]
          ring
    rw [hrot]
    exact ρ.positive

/-- The diagonal unitary phase action preserves trace one. -/
theorem finiteUnitaryPhaseConjugation_trace_one
    (θ : ℝ) (ρ : FiniteHermitianDensity2) :
    (finiteUnitaryPhaseConjugation θ ρ).a +
      (finiteUnitaryPhaseConjugation θ ρ).d = 1 :=
  (finiteUnitaryPhaseConjugation θ ρ).trace_one

/-- The diagonal unitary phase action preserves positivity. -/
theorem finiteUnitaryPhaseConjugation_positive
    (θ : ℝ) (ρ : FiniteHermitianDensity2) :
    (finiteUnitaryPhaseConjugation θ ρ).re ^ 2 +
      (finiteUnitaryPhaseConjugation θ ρ).im ^ 2 ≤
        (finiteUnitaryPhaseConjugation θ ρ).a *
          (finiteUnitaryPhaseConjugation θ ρ).d :=
  (finiteUnitaryPhaseConjugation θ ρ).positive

/-- Consecutive diagonal unitary phase conjugations add their phases. -/
theorem finiteUnitaryPhaseConjugation_comp
    (θ φ : ℝ) (ρ : FiniteHermitianDensity2) :
    finiteUnitaryPhaseConjugation θ
      (finiteUnitaryPhaseConjugation φ ρ) =
        finiteUnitaryPhaseConjugation (θ + φ) ρ := by
  ext <;>
    simp [finiteUnitaryPhaseConjugation, Real.cos_add, Real.sin_add] <;>
    ring

/-- Geometric accumulation factor for a scalar damped feedback recurrence. -/
def finiteConnectionMemoryFactor (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + r * finiteConnectionMemoryFactor r n

/-- One discrete damped connection update with state readout j. -/
def finiteConnectionTrajectory
    (r λ a₀ : ℝ) (j : ℕ → ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => r * finiteConnectionTrajectory r λ a₀ j n + λ * j n

/--
If the damping factor is nonnegative and the state readout is bounded
by C, the connection coordinate obeys an explicit finite-time bound.
-/
theorem finiteConnectionTrajectory_bound
    (r λ a₀ C : ℝ) (j : ℕ → ℝ)
    (hr : 0 ≤ r)
    (hj : ∀ n, |j n| ≤ C) :
    ∀ n,
      |finiteConnectionTrajectory r λ a₀ j n| ≤
        r ^ n * |a₀| +
          |λ| * C * finiteConnectionMemoryFactor r n := by
  intro n
  induction n with
  | zero =>
      simp [finiteConnectionTrajectory, finiteConnectionMemoryFactor]
  | succ n ih =>
      rw [finiteConnectionTrajectory]
      calc
        |r * finiteConnectionTrajectory r λ a₀ j n + λ * j n| ≤
            |r * finiteConnectionTrajectory r λ a₀ j n| +
              |λ * j n| := abs_add_le _ _
        _ = r * |finiteConnectionTrajectory r λ a₀ j n| +
              |λ| * |j n| := by
                simp only [abs_mul, abs_of_nonneg hr]
        _ ≤ r *
              (r ^ n * |a₀| +
                |λ| * C * finiteConnectionMemoryFactor r n) +
              |λ| * C := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left ih hr
                · exact mul_le_mul_of_nonneg_left (hj n) (abs_nonneg λ)
        _ = r ^ (n + 1) * |a₀| +
              |λ| * C * (1 + r * finiteConnectionMemoryFactor r n) := by
                rw [pow_succ]
                ring
        _ = r ^ (n + 1) * |a₀| +
              |λ| * C * finiteConnectionMemoryFactor r (n + 1) := by
                simp [finiteConnectionMemoryFactor]

/-- A finite kernel–connection feedback step. The state uses the
current connection; the connection then reads the current state. -/
def finiteKernelConnectionStep
    (θ r λ : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    FiniteHermitianDensity2 × ℝ :=
  (finiteUnitaryPhaseConjugation (θ * state.2) state.1,
    r * state.2 + λ * readout state.1)

/-- Every finite feedback step preserves density positivity and trace one. -/
theorem finiteKernelConnectionStep_preserves_density
    (θ r λ : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    (finiteKernelConnectionStep θ r λ readout state).1.IsPositiveSemidefinite ∧
      (finiteKernelConnectionStep θ r λ readout state).1.trace_one := by
  constructor
  · exact finiteHermitianDensity_isPositiveSemidefinite _
  · exact (finiteKernelConnectionStep θ r λ readout state).1.trace_one

end CRPCRD.Omnidirectional
