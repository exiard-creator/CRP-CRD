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

noncomputable section

/--
Conjugation by the diagonal two-level unitary
diag(exp(-iθ), 1), represented as a rotation of the off-diagonal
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

/--
A finite diagonal-observable readout of a two-level density state.
This is the expectation of diag(c₁,c₂) in the encoded state.
-/
def finiteDiagonalObservableReadout
    (c₁ c₂ : ℝ) (ρ : FiniteHermitianDensity2) : ℝ :=
  ρ.a * c₁ + ρ.d * c₂

/-- Uniform bound for a diagonal-observable expectation on all
two-level density states. -/
theorem finiteDiagonalObservableReadout_abs_le
    (c₁ c₂ : ℝ) (ρ : FiniteHermitianDensity2) :
    |finiteDiagonalObservableReadout c₁ c₂ ρ| ≤ max |c₁| |c₂| := by
  have ha := finiteHermitianDensity_a_nonneg ρ
  have hd := finiteHermitianDensity_d_nonneg ρ
  have h₁ : |c₁| ≤ max |c₁| |c₂| := le_max_left _ _
  have h₂ : |c₂| ≤ max |c₁| |c₂| := le_max_right _ _
  calc
    |finiteDiagonalObservableReadout c₁ c₂ ρ| ≤
        |ρ.a * c₁| + |ρ.d * c₂| := abs_add_le _ _
    _ = ρ.a * |c₁| + ρ.d * |c₂| := by
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hd]
    _ ≤ ρ.a * max |c₁| |c₂| + ρ.d * max |c₁| |c₂| := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hd)
    _ = max |c₁| |c₂| := by
      rw [← add_mul, ρ.trace_one]
      ring

/-- Scalar explicit-Euler damping factor for κ>0 and step δ>0. -/
def finiteEulerDampingFactor (κ δ : ℝ) : ℝ :=
  1 - δ * κ

/-- An explicit-Euler step with 0<δκ≤1 gives a stable factor in [0,1). -/
theorem finiteEulerDampingFactor_stable
    (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ)
    (hstep : δ * κ ≤ 1) :
    0 ≤ finiteEulerDampingFactor κ δ ∧
      finiteEulerDampingFactor κ δ < 1 := by
  have hprod : 0 < δ * κ := mul_pos hδ hκ
  constructor <;> simp [finiteEulerDampingFactor] <;> linarith

/-- Geometric accumulation factor for a scalar damped feedback recurrence. -/
def finiteConnectionMemoryFactor (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + r * finiteConnectionMemoryFactor r n

/--
For a nonnegative damping factor strictly below one, the accumulated
geometric memory factor is bounded by the reciprocal damping gap.
-/
theorem finiteConnectionMemoryFactor_le_inv_one_sub
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ n, finiteConnectionMemoryFactor r n ≤ 1 / (1 - r) := by
  have hden : 0 < 1 - r := by linarith
  intro n
  induction n with
  | zero =>
      simp [finiteConnectionMemoryFactor]
      exact le_of_lt hr1
  | succ n ih =>
      rw [finiteConnectionMemoryFactor]
      calc
        1 + r * finiteConnectionMemoryFactor r n ≤
            1 + r * (1 / (1 - r)) := by
              exact add_le_add_left
                (mul_le_mul_of_nonneg_left ih hr0) 1
        _ = 1 / (1 - r) := by
              have hne : 1 - r ≠ 0 := ne_of_gt hden
              field_simp [hne]

/-- Powers of a damping factor in [0,1) remain at most one. -/
theorem finiteConnectionDampingPower_le_one
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ n, r ^ n ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        r ^ n * r ≤ 1 * 1 := by
          exact mul_le_mul ih hr1.le hr0 (by norm_num)
        _ = 1 := by norm_num

/-- One discrete damped connection update with state readout j. -/
def finiteConnectionTrajectory
    (r lam a₀ : ℝ) (j : ℕ → ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => r * finiteConnectionTrajectory r lam a₀ j n + lam * j n

/--
If the damping factor is nonnegative and the state readout is bounded
by C, the connection coordinate obeys an explicit finite-time bound.
-/
theorem finiteConnectionTrajectory_bound
    (r lam a₀ C : ℝ) (j : ℕ → ℝ)
    (hr : 0 ≤ r)
    (hj : ∀ n, |j n| ≤ C) :
    ∀ n,
      |finiteConnectionTrajectory r lam a₀ j n| ≤
        r ^ n * |a₀| +
          |lam| * C * finiteConnectionMemoryFactor r n := by
  intro n
  induction n with
  | zero =>
      simp [finiteConnectionTrajectory, finiteConnectionMemoryFactor]
  | succ n ih =>
      rw [finiteConnectionTrajectory]
      calc
        |r * finiteConnectionTrajectory r lam a₀ j n + lam * j n| ≤
            |r * finiteConnectionTrajectory r lam a₀ j n| +
              |lam * j n| := abs_add_le _ _
        _ = r * |finiteConnectionTrajectory r lam a₀ j n| +
              |lam| * |j n| := by
                simp only [abs_mul, abs_of_nonneg hr]
        _ ≤ r *
              (r ^ n * |a₀| +
                |lam| * C * finiteConnectionMemoryFactor r n) +
              |lam| * C := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left ih hr
                · exact mul_le_mul_of_nonneg_left (hj n) (abs_nonneg lam)
        _ = r ^ (n + 1) * |a₀| +
              |lam| * C * (1 + r * finiteConnectionMemoryFactor r n) := by
                rw [pow_succ]
                ring
        _ = r ^ (n + 1) * |a₀| +
              |lam| * C * finiteConnectionMemoryFactor r (n + 1) := by
                simp [finiteConnectionMemoryFactor]

/--
For 0 ≤ r < 1 and a uniformly bounded readout, the scalar connection
trajectory has a bound independent of the step number.
-/
theorem finiteConnectionTrajectory_uniform_bound
    (r lam a₀ C : ℝ) (j : ℕ → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hj : ∀ n, |j n| ≤ C) :
    ∀ n,
      |finiteConnectionTrajectory r lam a₀ j n| ≤
        |a₀| + |lam| * C / (1 - r) := by
  intro n
  have hfinite := finiteConnectionTrajectory_bound r lam a₀ C j hr0 hj n
  have hmemory := finiteConnectionMemoryFactor_le_inv_one_sub r hr0 hr1 n
  have hpower := finiteConnectionDampingPower_le_one r hr0 hr1 n
  have hcoeff : 0 ≤ |lam| * C :=
    mul_nonneg (abs_nonneg lam) hC
  calc
    |finiteConnectionTrajectory r lam a₀ j n| ≤
        r ^ n * |a₀| + |lam| * C * finiteConnectionMemoryFactor r n :=
      hfinite
    _ ≤ |a₀| + |lam| * C * (1 / (1 - r)) := by
      apply add_le_add
      · simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hpower (abs_nonneg a₀))
      · exact mul_le_mul_of_nonneg_left hmemory hcoeff
    _ = |a₀| + |lam| * C / (1 - r) := by ring

/-- A finite kernel–connection feedback step. The state uses the
current connection; the connection then reads the current state. -/
def finiteKernelConnectionStep
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    FiniteHermitianDensity2 × ℝ :=
  (finiteUnitaryPhaseConjugation (θ * state.2) state.1,
    r * state.2 + lam * readout state.1)

/--
Explicit-Euler discretization of the scalar connection equation
ȧ = -κa + lamj, coupled to the exact diagonal unitary state update
generated by H(a) = diag(h a, 0) over a step of size δ.
-/
def finiteEulerKernelConnectionStep
    (h κ k δ lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    FiniteHermitianDensity2 × ℝ :=
  finiteKernelConnectionStep (δ * h)
    (finiteEulerDampingFactor (κ * k) δ) (δ * lam) readout state

/-- Every finite feedback step preserves density positivity and trace one. -/
theorem finiteKernelConnectionStep_preserves_density
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    (finiteKernelConnectionStep θ r lam readout state).1.IsPositiveSemidefinite ∧
      (finiteKernelConnectionStep θ r lam readout state).1.a +
        (finiteKernelConnectionStep θ r lam readout state).1.d = 1 := by
  constructor
  · exact finiteHermitianDensity_isPositiveSemidefinite _
  · exact (finiteKernelConnectionStep θ r lam readout state).1.trace_one

/-- The explicit-Euler feedback step preserves the density-state
positivity and trace-one invariants. -/
theorem finiteEulerKernelConnectionStep_preserves_density
    (h κ k δ lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (state : FiniteHermitianDensity2 × ℝ) :
    (finiteEulerKernelConnectionStep h κ k δ lam readout state).1.IsPositiveSemidefinite ∧
      (finiteEulerKernelConnectionStep h κ k δ lam readout state).1.a +
        (finiteEulerKernelConnectionStep h κ k δ lam readout state).1.d = 1 := by
  exact finiteKernelConnectionStep_preserves_density
    (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam) readout state

/-- Iterate the coupled finite state/connection update from an initial pair. -/
def finiteKernelConnectionEvolution
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) : ℕ →
      FiniteHermitianDensity2 × ℝ
  | 0 => initial
  | n + 1 =>
      finiteKernelConnectionStep θ r lam readout
        (finiteKernelConnectionEvolution θ r lam readout initial n)


/-- Zero accumulated phase acts as the identity on the finite
relational density state. -/
theorem finiteUnitaryPhaseConjugation_zero
    (ρ : FiniteHermitianDensity2) :
    finiteUnitaryPhaseConjugation 0 ρ = ρ := by
  ext <;> simp [finiteUnitaryPhaseConjugation]

/-- Total phase accumulated by the density state along a finite
kernel–connection feedback trajectory. -/
def finiteKernelConnectionAccumulatedPhase
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      θ * (finiteKernelConnectionEvolution θ r lam readout initial n).2 +
        finiteKernelConnectionAccumulatedPhase θ r lam readout initial n

/-- The density component of the coupled feedback evolution is
exactly the initial density state acted on by the sum of all
connection-dependent phase increments. -/
theorem finiteKernelConnectionEvolution_state_accumulated_phase
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) :
    ∀ n,
      (finiteKernelConnectionEvolution θ r lam readout initial n).1 =
        finiteUnitaryPhaseConjugation
          (finiteKernelConnectionAccumulatedPhase θ r lam readout initial n)
          initial.1 := by
  intro n
  induction n with
  | zero =>
      simpa [finiteKernelConnectionEvolution,
        finiteKernelConnectionAccumulatedPhase] using
        (finiteUnitaryPhaseConjugation_zero initial.1).symm
  | succ n ih =>
      simp only [finiteKernelConnectionEvolution,
        finiteKernelConnectionStep]
      rw [ih, finiteUnitaryPhaseConjugation_comp]
      rfl

/-- The diagonal-observable readout remains uniformly bounded
along every finite feedback trajectory. -/
theorem finiteKernelConnectionEvolution_diagonal_readout_bound
    (θ r lam : ℝ) (c₁ c₂ : ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) :
    ∀ n,
      |finiteDiagonalObservableReadout c₁ c₂
        (finiteKernelConnectionEvolution θ r lam
          (finiteDiagonalObservableReadout c₁ c₂) initial n).1| ≤
        max |c₁| |c₂| := by
  intro n
  exact finiteDiagonalObservableReadout_abs_le c₁ c₂
    (finiteKernelConnectionEvolution θ r lam
      (finiteDiagonalObservableReadout c₁ c₂) initial n).1

/-- Every state along the finite feedback evolution remains positive semidefinite. -/
theorem finiteKernelConnectionEvolution_preserves_positivity
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) (n : ℕ) :
    (finiteKernelConnectionEvolution θ r lam readout initial n).1.IsPositiveSemidefinite := by
  induction n with
  | zero =>
      exact finiteHermitianDensity_isPositiveSemidefinite initial.1
  | succ n ih =>
      exact (finiteKernelConnectionStep_preserves_density
        θ r lam readout
        (finiteKernelConnectionEvolution θ r lam readout initial n)).1

/-- Every state along the finite feedback evolution retains trace one. -/
theorem finiteKernelConnectionEvolution_preserves_trace
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) (n : ℕ) :
    (finiteKernelConnectionEvolution θ r lam readout initial n).1.a +
      (finiteKernelConnectionEvolution θ r lam readout initial n).1.d = 1 := by
  induction n with
  | zero => exact initial.1.trace_one
  | succ n =>
      exact (finiteKernelConnectionStep_preserves_density
        θ r lam readout
        (finiteKernelConnectionEvolution θ r lam readout initial n)).2

/-- The connection coordinate of the coupled evolution is exactly
the scalar recurrence driven by the readout of its current state. -/
theorem finiteKernelConnectionEvolution_connection
    (θ r lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) :
    ∀ n,
      (finiteKernelConnectionEvolution θ r lam readout initial n).2 =
        finiteConnectionTrajectory r lam initial.2
          (fun k => readout
            (finiteKernelConnectionEvolution θ r lam readout initial k).1) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [finiteKernelConnectionEvolution, finiteKernelConnectionStep,
        finiteConnectionTrajectory, ih]

/-- If the state readout stays bounded by C and r is nonnegative,
the connection coordinate of the coupled evolution obeys the
same explicit geometric finite-time estimate. -/
theorem finiteKernelConnectionEvolution_connection_bound
    (θ r lam a₀ C : ℝ)
    (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ)
    (hinit : initial.2 = a₀)
    (hr : 0 ≤ r)
    (hreadout : ∀ n,
      |readout
        (finiteKernelConnectionEvolution θ r lam readout initial n).1| ≤ C) :
    ∀ n,
      |(finiteKernelConnectionEvolution θ r lam readout initial n).2| ≤
        r ^ n * |a₀| +
          |lam| * C * finiteConnectionMemoryFactor r n := by
  intro n
  rw [finiteKernelConnectionEvolution_connection]
  rw [hinit]
  exact finiteConnectionTrajectory_bound r lam a₀ C
    (fun k => readout
      (finiteKernelConnectionEvolution θ r lam readout initial k).1)
    hr hreadout n

/-- The coupled finite evolution inherits the uniform stable-feedback
bound whenever its current-state readout is uniformly bounded. -/
theorem finiteKernelConnectionEvolution_connection_uniform_bound
    (θ r lam a₀ C : ℝ)
    (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ)
    (hinit : initial.2 = a₀)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hreadout : ∀ n,
      |readout
        (finiteKernelConnectionEvolution θ r lam readout initial n).1| ≤ C) :
    ∀ n,
      |(finiteKernelConnectionEvolution θ r lam readout initial n).2| ≤
        |a₀| + |lam| * C / (1 - r) := by
  intro n
  rw [finiteKernelConnectionEvolution_connection, hinit]
  exact finiteConnectionTrajectory_uniform_bound r lam a₀ C
    (fun k => readout
      (finiteKernelConnectionEvolution θ r lam readout initial k).1)
    hr0 hr1 hC hreadout n

/-- Equilibrium of the scalar connection recurrence under a
constant state readout. -/
def finiteConnectionEquilibrium (r lam J : ℝ) : ℝ :=
  lam * J / (1 - r)

/-- The constant-readout equilibrium is a fixed point of the
damped connection update whenever r ≠ 1. -/
theorem finiteConnectionEquilibrium_fixed
    (r lam J : ℝ) (hr : r ≠ 1) :
    r * finiteConnectionEquilibrium r lam J + lam * J =
      finiteConnectionEquilibrium r lam J := by
  unfold finiteConnectionEquilibrium
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp [hden]
  ring

/-- Exact closed form for the finite connection trajectory when its
readout is constant. The deviation from equilibrium is multiplied
by r at every step. -/
theorem finiteConnectionTrajectory_constant_readout
    (r lam a₀ J : ℝ) (hr : r ≠ 1) :
    ∀ n,
      finiteConnectionTrajectory r lam a₀ (fun _ => J) n =
        finiteConnectionEquilibrium r lam J +
          r ^ n * (a₀ - finiteConnectionEquilibrium r lam J) := by
  intro n
  induction n with
  | zero =>
      simp [finiteConnectionTrajectory] <;> ring
  | succ n ih =>
      rw [finiteConnectionTrajectory, ih]
      have hfixed := finiteConnectionEquilibrium_fixed r lam J hr
      calc
        r * (finiteConnectionEquilibrium r lam J +
            r ^ n * (a₀ - finiteConnectionEquilibrium r lam J)) +
            lam * J =
          (r * finiteConnectionEquilibrium r lam J + lam * J) +
            r * (r ^ n * (a₀ - finiteConnectionEquilibrium r lam J)) := by
              ring
        _ = finiteConnectionEquilibrium r lam J +
            r * (r ^ n * (a₀ - finiteConnectionEquilibrium r lam J)) := by
              rw [hfixed]
        _ = finiteConnectionEquilibrium r lam J +
            r ^ (n + 1) * (a₀ - finiteConnectionEquilibrium r lam J) := by
              rw [pow_succ]
              ring


/-- Exact absolute error relative to equilibrium for a constant
readout: the deviation is scaled by |r|^n. -/
theorem finiteConnectionTrajectory_constant_readout_error
    (r lam a₀ J : ℝ) (hr : r ≠ 1) :
    ∀ n,
      |finiteConnectionTrajectory r lam a₀ (fun _ => J) n -
        finiteConnectionEquilibrium r lam J| =
      |r| ^ n * |a₀ - finiteConnectionEquilibrium r lam J| := by
  intro n
  rw [finiteConnectionTrajectory_constant_readout r lam a₀ J hr n]
  have hdiff :
      finiteConnectionEquilibrium r lam J +
          r ^ n * (a₀ - finiteConnectionEquilibrium r lam J) -
          finiteConnectionEquilibrium r lam J =
        r ^ n * (a₀ - finiteConnectionEquilibrium r lam J) := by
    ring
  rw [hdiff, abs_mul, abs_pow]

/-- For a nonnegative damping factor, the absolute equilibrium
error is exactly r^n times its initial value. -/
theorem finiteConnectionTrajectory_constant_readout_error_nonneg
    (r lam a₀ J : ℝ) (hr : r ≠ 1) (hr0 : 0 ≤ r) :
    ∀ n,
      |finiteConnectionTrajectory r lam a₀ (fun _ => J) n -
        finiteConnectionEquilibrium r lam J| =
      r ^ n * |a₀ - finiteConnectionEquilibrium r lam J| := by
  intro n
  rw [finiteConnectionTrajectory_constant_readout_error r lam a₀ J hr n,
    abs_of_nonneg hr0]


/-- If 0 ≤ r < 1, the distance to the constant-readout equilibrium
never exceeds its initial value. -/
theorem finiteConnectionTrajectory_constant_readout_error_nonincreasing
    (r lam a₀ J : ℝ) (hr : r ≠ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ n,
      |finiteConnectionTrajectory r lam a₀ (fun _ => J) n -
        finiteConnectionEquilibrium r lam J| ≤
      |a₀ - finiteConnectionEquilibrium r lam J| := by
  intro n
  rw [finiteConnectionTrajectory_constant_readout_error_nonneg
    r lam a₀ J hr hr0 n]
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right
      (finiteConnectionDampingPower_le_one r hr0 hr1 n)
      (abs_nonneg (a₀ - finiteConnectionEquilibrium r lam J)))


/-- A concrete uniform stability estimate for feedback driven by a
diagonal two-level observable. Its readout bound follows from the
density-state trace and positivity conditions, rather than an
independent boundedness assumption. -/
theorem finiteKernelConnectionEvolution_diagonal_observable_bound
    (θ r lam a₀ c₁ c₂ : ℝ)
    (initial : FiniteHermitianDensity2 × ℝ)
    (hinit : initial.2 = a₀)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ n,
      |(finiteKernelConnectionEvolution θ r lam
        (finiteDiagonalObservableReadout c₁ c₂) initial n).2| ≤
          |a₀| + |lam| * max |c₁| |c₂| / (1 - r) := by
  apply finiteKernelConnectionEvolution_connection_uniform_bound
    θ r lam a₀ (max |c₁| |c₂|)
    (finiteDiagonalObservableReadout c₁ c₂) initial
    hinit hr0 hr1
  · positivity
  · exact finiteKernelConnectionEvolution_diagonal_readout_bound
      θ r lam c₁ c₂ initial


/-- Iterate the explicit-Euler feedback step with scalar stiffness k. -/
def finiteEulerKernelConnectionEvolution
    (h κ k δ lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) : ℕ →
      FiniteHermitianDensity2 × ℝ :=
  finiteKernelConnectionEvolution (δ * h)
    (finiteEulerDampingFactor (κ * k) δ) (δ * lam) readout initial

/-- Every state in the explicit-Euler feedback iteration remains a
positive trace-one density state. -/
theorem finiteEulerKernelConnectionEvolution_preserves_density
    (h κ k δ lam : ℝ) (readout : FiniteHermitianDensity2 → ℝ)
    (initial : FiniteHermitianDensity2 × ℝ) (n : ℕ) :
    (finiteEulerKernelConnectionEvolution h κ k δ lam readout initial n).1.IsPositiveSemidefinite ∧
      (finiteEulerKernelConnectionEvolution h κ k δ lam readout initial n).1.a +
        (finiteEulerKernelConnectionEvolution h κ k δ lam readout initial n).1.d = 1 := by
  exact ⟨
    finiteKernelConnectionEvolution_preserves_positivity
      (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam)
      readout initial n,
    finiteKernelConnectionEvolution_preserves_trace
      (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam)
      readout initial n⟩

/-- Under 0<δκk≤1, a diagonal-observable Euler feedback trajectory
has the uniform bound |a₀| + |lam| max(|c₁|,|c₂|)/(κk). -/
theorem finiteEulerKernelConnectionEvolution_diagonal_observable_bound
    (h κ k δ lam a₀ c₁ c₂ : ℝ)
    (initial : FiniteHermitianDensity2 × ℝ)
    (hinit : initial.2 = a₀)
    (hκ : 0 < κ) (hk : 0 < k) (hδ : 0 < δ)
    (hstep : δ * κ * k ≤ 1) :
    ∀ n,
      |(finiteEulerKernelConnectionEvolution h κ k δ lam
        (finiteDiagonalObservableReadout c₁ c₂) initial n).2| ≤
          |a₀| + |lam| * max |c₁| |c₂| / (κ * k) := by
  have hκk : 0 < κ * k := mul_pos hκ hk
  have hstep' : δ * (κ * k) ≤ 1 := by nlinarith
  have hstable := finiteEulerDampingFactor_stable
    (κ * k) δ hκk hδ hstep'
  have hbound := finiteKernelConnectionEvolution_diagonal_observable_bound
    (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam)
    a₀ c₁ c₂ initial hinit hstable.1 hstable.2
  intro n
  change |(finiteKernelConnectionEvolution
    (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam)
    (finiteDiagonalObservableReadout c₁ c₂) initial n).2| ≤
      |a₀| + |lam| * max |c₁| |c₂| / (κ * k)
  calc
    |(finiteKernelConnectionEvolution
        (δ * h) (finiteEulerDampingFactor (κ * k) δ) (δ * lam)
        (finiteDiagonalObservableReadout c₁ c₂) initial n).2| ≤
        |a₀| + |δ * lam| * max |c₁| |c₂| /
          (1 - finiteEulerDampingFactor (κ * k) δ) := hbound n
    _ = |a₀| + |lam| * max |c₁| |c₂| / (κ * k) := by
      simp only [finiteEulerDampingFactor]
      rw [abs_mul, abs_of_pos hδ]
      field_simp [ne_of_gt hδ, ne_of_gt hκk]
      ring


end

end CRPCRD.Omnidirectional
