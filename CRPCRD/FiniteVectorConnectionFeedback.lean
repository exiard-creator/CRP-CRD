import Mathlib
import CRPCRD.FiniteUnitaryFeedback

/-!
# Finite vector-valued kernel–connection feedback

A finite-dimensional diagonal-mode extension of the scalar
connection feedback estimate used in Theorem 11.1 of
"Omnidirectional Complementary Relational Dynamics".

Each connection coordinate is a damped mode with its own factor
r_i. The state readout may depend on the full history, but each
coordinate is assumed uniformly bounded. The scalar geometric
estimate then applies mode by mode. Later sections add conditional
non-diagonal discrete contraction and forced row-sum stability, as well
as an implicit-Euler derivation for positive diagonal stiffness. The
row-sum condition is not derived from positive definiteness of a
general non-diagonal matrix, and the continuous trace-class ODE
remains outside the formalization.
-/

namespace CRPCRD.Omnidirectional

/-- Finite vector connection trajectory with diagonal damping.
Each mode evolves as a scalar damped recurrence. -/
def finiteVectorConnectionTrajectory
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ :=
  fun n i =>
    finiteConnectionTrajectory (r i) lam (a₀ i)
      (fun k => j k i) n

/-- The vector trajectory starts at its prescribed connection. -/
theorem finiteVectorConnectionTrajectory_zero
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ) (i : Fin m) :
    finiteVectorConnectionTrajectory r lam a₀ j 0 i = a₀ i := by
  simp [finiteVectorConnectionTrajectory, finiteConnectionTrajectory]

/-- Each coordinate satisfies its own damped feedback recurrence. -/
theorem finiteVectorConnectionTrajectory_step
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (n : ℕ) (i : Fin m) :
    finiteVectorConnectionTrajectory r lam a₀ j (n + 1) i =
      r i * finiteVectorConnectionTrajectory r lam a₀ j n i +
        lam * j n i := by
  simp [finiteVectorConnectionTrajectory, finiteConnectionTrajectory]

/--
Exact finite convolution formula for a diagonal vector connection
with an arbitrary time-dependent forcing history. The contribution
of the initial state is damped by the n-th power, while each forcing
sample at time k is propagated through the remaining n-1-k updates.

**Assumptions:** a finite real coordinate type, arbitrary real
modewise damping factors and feedback gain, an arbitrary initial
vector, and an arbitrary time-dependent forcing vector. No
boundedness, positivity, or stability assumption is required.
-/
theorem finiteVectorConnectionTrajectory_finite_forcing_convolution
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (n : ℕ) (i : Fin m) :
    finiteVectorConnectionTrajectory r lam a₀ j n i =
      r i ^ n * a₀ i +
        lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * j k i) := by
  induction n with
  | zero =>
      simp [finiteVectorConnectionTrajectory, finiteConnectionTrajectory]
  | succ n ih =>
      rw [finiteVectorConnectionTrajectory_step, ih]
      have hsum :
          r i * (∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * j k i) =
          ∑ k ∈ Finset.range n,
            r i ^ (n - k) * j k i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < n := Finset.mem_range.mp hk
        have hexp : n - k = (n - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [← hsum, pow_succ]
      ring





/--
Exact finite input-sensitivity formula for a diagonal vector connection.
For two arbitrary time-dependent forcing histories with the same initial
state, the difference of the resulting trajectories is the finite
convolution of the forcing difference. This identifies the complete
coordinatewise response to a forcing perturbation, without stability,
positivity, or boundedness assumptions.

**Assumptions:** a finite real coordinate type, arbitrary real modewise
damping factors and feedback gain, a common arbitrary initial vector, and
two arbitrary real-valued forcing histories.
-/
theorem finiteVectorConnectionTrajectory_forcing_difference_convolution
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (n : ℕ) (i : Fin m) :
    finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i =
      lam * (∑ k ∈ Finset.range n,
        r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)) := by
  rw [finiteVectorConnectionTrajectory_finite_forcing_convolution,
    finiteVectorConnectionTrajectory_finite_forcing_convolution]
  calc
    (r i ^ n * a₀ i +
        lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * j₁ k i)) -
      (r i ^ n * a₀ i +
        lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * j₂ k i))
        = lam * ((∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * j₁ k i) -
          (∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * j₂ k i)) := by ring
    _ = lam * (∑ k ∈ Finset.range n,
          (r i ^ (n - 1 - k) * j₁ k i -
            r i ^ (n - 1 - k) * j₂ k i)) := by
          rw [← Finset.sum_sub_distrib]
    _ = lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          ring


/--
Interval input-response identity for two diagonal vector-connection
trajectories. At an arbitrary intermediate horizon, the later
trajectory difference splits exactly into the damped difference of
the intermediate states and the finite convolution of subsequent
forcing differences. This combines initial-state and forcing
perturbations without requiring a common initial state.

**Assumptions:** a finite real coordinate type, arbitrary real
modewise damping factors and feedback gain, two arbitrary initial
vectors, two arbitrary time-dependent forcing histories, and ordered
finite horizons. No boundedness, positivity, or stability assumption
is required.
-/
theorem finiteVectorConnectionTrajectory_interval_difference_convolution
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₁ a₂ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (M n : ℕ) (i : Fin m) :
    finiteVectorConnectionTrajectory r lam a₁ j₁ (M + n) i -
        finiteVectorConnectionTrajectory r lam a₂ j₂ (M + n) i =
      r i ^ n *
          (finiteVectorConnectionTrajectory r lam a₁ j₁ M i -
            finiteVectorConnectionTrajectory r lam a₂ j₂ M i) +
        lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * (j₁ (M + k) i - j₂ (M + k) i)) := by
  have hshift₁ : ∀ k i,
      finiteVectorConnectionTrajectory r lam a₁ j₁ (M + k) i =
        finiteVectorConnectionTrajectory r lam
          (finiteVectorConnectionTrajectory r lam a₁ j₁ M)
          (fun t => j₁ (M + t)) k i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp [finiteVectorConnectionTrajectory_zero]
    | succ k ih =>
        intro i
        rw [Nat.add_succ, finiteVectorConnectionTrajectory_step,
          finiteVectorConnectionTrajectory_step, ih]
  have hshift₂ : ∀ k i,
      finiteVectorConnectionTrajectory r lam a₂ j₂ (M + k) i =
        finiteVectorConnectionTrajectory r lam
          (finiteVectorConnectionTrajectory r lam a₂ j₂ M)
          (fun t => j₂ (M + t)) k i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp [finiteVectorConnectionTrajectory_zero]
    | succ k ih =>
        intro i
        rw [Nat.add_succ, finiteVectorConnectionTrajectory_step,
          finiteVectorConnectionTrajectory_step, ih]
  have hconv₁ :=
    finiteVectorConnectionTrajectory_finite_forcing_convolution
      r lam (finiteVectorConnectionTrajectory r lam a₁ j₁ M)
      (fun t => j₁ (M + t)) n i
  have hconv₂ :=
    finiteVectorConnectionTrajectory_finite_forcing_convolution
      r lam (finiteVectorConnectionTrajectory r lam a₂ j₂ M)
      (fun t => j₂ (M + t)) n i
  rw [hshift₁ n i, hshift₂ n i, hconv₁, hconv₂]
  calc
    (r i ^ n *
        finiteVectorConnectionTrajectory r lam a₁ j₁ M i +
      lam * (∑ k ∈ Finset.range n,
        r i ^ (n - 1 - k) * j₁ (M + k) i)) -
      (r i ^ n *
        finiteVectorConnectionTrajectory r lam a₂ j₂ M i +
      lam * (∑ k ∈ Finset.range n,
        r i ^ (n - 1 - k) * j₂ (M + k) i)) =
      r i ^ n *
          (finiteVectorConnectionTrajectory r lam a₁ j₁ M i -
            finiteVectorConnectionTrajectory r lam a₂ j₂ M i) +
        lam * ((∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * j₁ (M + k) i) -
          (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * j₂ (M + k) i)) := by ring
    _ = r i ^ n *
          (finiteVectorConnectionTrajectory r lam a₁ j₁ M i -
            finiteVectorConnectionTrajectory r lam a₂ j₂ M i) +
        lam * (∑ k ∈ Finset.range n,
          r i ^ (n - 1 - k) * (j₁ (M + k) i - j₂ (M + k) i)) := by
      congr 2
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/--
Finite-horizon input robustness for a diagonally damped vector connection.
If every mode has damping magnitude at most one and the two forcing
histories differ by at most D in each coordinate at every step, then
their trajectories from the same initial state differ by at most
n * |lam| * D after n updates.

**Assumptions:** finite real coordinates, modewise damping in [-1,1],
a common arbitrary initial vector, and a uniform coordinatewise bound
on the forcing difference. No positivity or strict contraction is
required.
-/
theorem finiteVectorConnectionTrajectory_forcing_difference_bound
    {m : ℕ} (r : Fin m → ℝ) (lam D : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hr : ∀ i, |r i| ≤ 1)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D)
    (hD_nonneg : 0 ≤ D) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i| ≤
      n * |lam| * D := by
  intro n
  induction n with
  | zero =>
      intro i
      simp [finiteVectorConnectionTrajectory_zero]
  | succ n ih =>
      intro i
      rw [finiteVectorConnectionTrajectory_step,
        finiteVectorConnectionTrajectory_step]
      let diff := finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i
      have hstep :
          |r i * diff + lam * (j₁ n i - j₂ n i)| ≤
            |r i * diff| + |lam * (j₁ n i - j₂ n i)| :=
        abs_add _ _
      have hfirst : |r i * diff| ≤ n * |lam| * D := by
        rw [abs_mul]
        calc
          |r i| * |diff| ≤ 1 * |diff| :=
            mul_le_mul_of_nonneg_right (hr i) (abs_nonneg diff)
          _ = |diff| := by ring
          _ ≤ n * |lam| * D := ih i
      have hsecond :
          |lam * (j₁ n i - j₂ n i)| ≤ |lam| * D := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD n i) (abs_nonneg lam)
      have hregroup :
          (r i * finiteVectorConnectionTrajectory r lam a₀ j₁ n i +
              lam * j₁ n i) -
            (r i * finiteVectorConnectionTrajectory r lam a₀ j₂ n i +
              lam * j₂ n i) =
            r i * diff + lam * (j₁ n i - j₂ n i) := by
        dsimp [diff]
        ring
      rw [hregroup]
      calc
        |r i * diff + lam * (j₁ n i - j₂ n i)| ≤
            |r i * diff| + |lam * (j₁ n i - j₂ n i)| := hstep
        _ ≤ n * |lam| * D + |lam| * D :=
          add_le_add hfirst hsecond
        _ = ((n : ℝ) + 1) * |lam| * D := by ring
        _ = ((n + 1 : ℕ) : ℝ) * |lam| * D := by
          push_cast
          ring

/--
Sharp geometric input-robustness bound for a diagonally damped vector
connection. If every mode has damping magnitude at most q < 1 and
the difference between two forcing histories is uniformly bounded by
D, then the trajectory difference is bounded by the accumulated
geometric memory factor, rather than the linear-in-time estimate.

**Assumptions:** a finite real coordinate type, 0 ≤ q < 1, modewise
damping |rᵢ| ≤ q, a common arbitrary initial vector, nonnegative D,
and a uniform coordinatewise forcing-difference bound D. -/
theorem finiteVectorConnectionTrajectory_forcing_difference_geometric_bound
    {m : ℕ} (r : Fin m → ℝ) (lam q D : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ i, |r i| ≤ q)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D)
    (hD_nonneg : 0 ≤ D) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i| ≤
      |lam| * D * finiteConnectionMemoryFactor q n := by
  intro n
  induction n with
  | zero =>
      intro i
      simp [finiteVectorConnectionTrajectory_zero,
        finiteConnectionMemoryFactor]
  | succ n ih =>
      intro i
      rw [finiteVectorConnectionTrajectory_step,
        finiteVectorConnectionTrajectory_step]
      let diff := finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i
      have hfirst : |r i * diff| ≤
          q * (|lam| * D * finiteConnectionMemoryFactor q n) := by
        rw [abs_mul]
        calc
          |r i| * |diff| ≤ q * |diff| :=
            mul_le_mul_of_nonneg_right (hr i) (abs_nonneg diff)
          _ ≤ q * (|lam| * D * finiteConnectionMemoryFactor q n) :=
            mul_le_mul_of_nonneg_left (ih i) hq0
      have hsecond : |lam * (j₁ n i - j₂ n i)| ≤ |lam| * D := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD n i) (abs_nonneg lam)
      have hregroup :
          (r i * finiteVectorConnectionTrajectory r lam a₀ j₁ n i +
              lam * j₁ n i) -
            (r i * finiteVectorConnectionTrajectory r lam a₀ j₂ n i +
              lam * j₂ n i) =
            r i * diff + lam * (j₁ n i - j₂ n i) := by
        dsimp [diff]
        ring
      rw [hregroup]
      calc
        |r i * diff + lam * (j₁ n i - j₂ n i)| ≤
            |r i * diff| + |lam * (j₁ n i - j₂ n i)| := abs_add _ _
        _ ≤ q * (|lam| * D * finiteConnectionMemoryFactor q n) +
              |lam| * D := add_le_add hfirst hsecond
        _ = |lam| * D * finiteConnectionMemoryFactor q (n + 1) := by
          rw [finiteConnectionMemoryFactor]
          ring


/-- Coordinatewise finite-time stability for a vector connection
with diagonal damping and bounded modewise readout. -/
theorem finiteVectorConnectionTrajectory_coordinate_bound
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ C : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j n i| ≤
        r i ^ n * |a₀ i| +
          |lam| * C i * finiteConnectionMemoryFactor (r i) n := by
  intro n i
  exact finiteConnectionTrajectory_bound
    (r i) lam (a₀ i) (C i) (fun k => j k i)
    (hr i) (fun k => hreadout k i) n

/-- If every diagonal damping factor lies in [0,1), every
connection coordinate has a time-uniform bound. -/
theorem finiteVectorConnectionTrajectory_coordinate_uniform_bound
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ C : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1)
    (hC : ∀ i, 0 ≤ C i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j n i| ≤
        |a₀ i| + |lam| * C i / (1 - r i) := by
  intro n i
  exact finiteConnectionTrajectory_uniform_bound
    (r i) lam (a₀ i) (C i) (fun k => j k i)
    (hr0 i) (hr1 i) (hC i) (fun k => hreadout k i) n

/-- A single common source bound applies to all modes when each
mode has its own stable damping factor. -/
theorem finiteVectorConnectionTrajectory_common_source_bound
    {m : ℕ} (r : Fin m → ℝ) (lam C : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1)
    (hC : 0 ≤ C)
    (hreadout : ∀ n i, |j n i| ≤ C) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j n i| ≤
        |a₀ i| + |lam| * C / (1 - r i) := by
  apply finiteVectorConnectionTrajectory_coordinate_uniform_bound
    r lam a₀ (fun _ => C) j hr0 hr1
  · intro i
    exact hC
  · exact hreadout


/-- Closed form of the accumulated geometric memory factor when
the damping factor is not one. -/
theorem finiteConnectionMemoryFactor_eq_geom
    (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    finiteConnectionMemoryFactor r n = (1 - r ^ n) / (1 - r) := by
  induction n with
  | zero =>
      simp [finiteConnectionMemoryFactor]
  | succ n ih =>
      rw [finiteConnectionMemoryFactor, ih, pow_succ]
      field_simp [sub_ne_zero.mpr (Ne.symm hr)]
      ring

/-- Exact solution of a scalar damped feedback recurrence with a
constant state readout. -/
theorem finiteConnectionTrajectory_const_readout
    (r lam a₀ c : ℝ) :
    ∀ n,
      finiteConnectionTrajectory r lam a₀ (fun _ => c) n =
        r ^ n * a₀ +
          lam * c * finiteConnectionMemoryFactor r n := by
  intro n
  induction n with
  | zero =>
      simp [finiteConnectionTrajectory, finiteConnectionMemoryFactor]
  | succ n ih =>
      rw [finiteConnectionTrajectory, ih, finiteConnectionMemoryFactor]
      rw [pow_succ]
      ring

/-- For a constant readout, the deviation from the equilibrium
connection value is multiplied by r at every step. -/
theorem finiteConnectionTrajectory_const_equilibrium_error
    (r lam a₀ c : ℝ) (hr : r ≠ 1) :
    ∀ n,
      finiteConnectionTrajectory r lam a₀ (fun _ => c) n -
        lam * c / (1 - r) =
      r ^ n * (a₀ - lam * c / (1 - r)) := by
  intro n
  rw [finiteConnectionTrajectory_const_readout,
    finiteConnectionMemoryFactor_eq_geom r hr]
  field_simp [hr]
  ring

/-- The exact constant-readout solution for each diagonal mode of
a finite vector connection. -/
theorem finiteVectorConnectionTrajectory_const_readout
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ c : Fin m → ℝ) (i : Fin m) :
    ∀ n,
      finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) n i =
      r i ^ n * a₀ i +
        lam * c i * finiteConnectionMemoryFactor (r i) n := by
  intro n
  exact finiteConnectionTrajectory_const_readout
    (r i) lam (a₀ i) (c i) n

/-- The equilibrium deviation of every constant-readout mode
decays by the exact factor rᵢⁿ. -/
theorem finiteVectorConnectionTrajectory_const_equilibrium_error
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ c : Fin m → ℝ) (hr : ∀ i, r i ≠ 1) :
    ∀ n i,
      finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) n i -
          lam * c i / (1 - r i) =
        r i ^ n * (a₀ i - lam * c i / (1 - r i)) := by
  intro n i
  exact finiteConnectionTrajectory_const_equilibrium_error
    (r i) lam (a₀ i) (c i) (hr i) n



/-- Exact finite-dimensional squared-error identity for constant
readout: every equilibrium-deviation coordinate is multiplied by
its own factor rᵢⁿ. -/
theorem finiteVectorConnectionTrajectory_const_equilibrium_error_sq_sum
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ c : Fin m → ℝ) (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) n i - lam * c i / (1 - r i)) ^ 2) =
    ∑ i : Fin m,
      (r i ^ n * (a₀ i - lam * c i / (1 - r i))) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r lam a₀ c hr n i]

/-- If all modes share one damping factor, the total squared
equilibrium error scales by its exact squared geometric factor. -/
theorem finiteVectorConnectionTrajectory_common_damping_error_sq_sum
    {m : ℕ} (r lam : ℝ) (a₀ c : Fin m → ℝ)
    (hr : r ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory (fun _ : Fin m => r) lam a₀
        (fun _ => c) n i - lam * c i / (1 - r)) ^ 2) =
      r ^ (2 * n) *
        (∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2) := by
  simp_rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    (fun _ : Fin m => r) lam a₀ c (fun _ => hr) n]
  calc
    (∑ i : Fin m,
        (r ^ n * (a₀ i - lam * c i / (1 - r))) ^ 2) =
      ∑ i : Fin m,
        (r ^ n) ^ 2 * (a₀ i - lam * c i / (1 - r)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_pow]
    _ = ∑ i : Fin m,
        r ^ (n * 2) * (a₀ i - lam * c i / (1 - r)) ^ 2 := by
          simp_rw [← pow_mul]
    _ = r ^ (2 * n) *
        (∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2) := by
          rw [Nat.mul_comm n 2, ← Finset.mul_sum]



/-- For a common damping factor in [0,1], the total squared
equilibrium error under constant readout never exceeds its initial
value. This is a discrete Lyapunov estimate; it is an inequality
rather than an assertion of a continuous-time limit. -/
theorem finiteVectorConnectionTrajectory_common_damping_error_sq_sum_le
    {m : ℕ} (r lam : ℝ) (a₀ c : Fin m → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory (fun _ : Fin m => r) lam a₀
        (fun _ => c) n i - lam * c i / (1 - r)) ^ 2) ≤
      ∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2 := by
  rw [finiteVectorConnectionTrajectory_common_damping_error_sq_sum
    r lam a₀ c hr n]
  have hpow : r ^ (2 * n) ≤ 1 := by
    induction 2 * n with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ]
        calc
          r ^ k * r ≤ 1 * 1 :=
            mul_le_mul ih hr1 hr0 (by norm_num)
          _ = 1 := by norm_num
  have hsum :
      0 ≤ ∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2 := by
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  calc
    r ^ (2 * n) *
        (∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2) ≤
      1 * (∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow hsum
    _ = ∑ i : Fin m, (a₀ i - lam * c i / (1 - r)) ^ 2 := by
      simp


/-- With mode-dependent damping factors in [0,1], the total
squared equilibrium error is nonincreasing under constant readout.
No common damping factor is required. -/
theorem finiteVectorConnectionTrajectory_diagonal_damping_error_sq_sum_le
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ c : Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) n i - lam * c i / (1 - r i)) ^ 2) ≤
      ∑ i : Fin m, (a₀ i - lam * c i / (1 - r i)) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r lam a₀ c hr n i]
  have hpow : (r i) ^ (2 * n) ≤ 1 := by
    induction 2 * n with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ]
        calc
          (r i) ^ k * r i ≤ 1 * 1 :=
            mul_le_mul ih (hr1 i) (hr0 i) (by norm_num)
          _ = 1 := by norm_num
  calc
    (r i ^ n * (a₀ i - lam * c i / (1 - r i))) ^ 2 =
        (r i) ^ (2 * n) *
          (a₀ i - lam * c i / (1 - r i)) ^ 2 := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
    _ ≤ 1 * (a₀ i - lam * c i / (1 - r i)) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = (a₀ i - lam * c i / (1 - r i)) ^ 2 := by ring


/-- The squared equilibrium-error energy is nonincreasing at each
individual update for diagonal damping factors in [0,1]. -/
theorem finiteVectorConnectionTrajectory_diagonal_damping_energy_step
    {m : ℕ} (r : Fin m → ℝ) (lam : ℝ)
    (a₀ c : Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) (n + 1) i - lam * c i / (1 - r i)) ^ 2) ≤
    ∑ i : Fin m,
      (finiteVectorConnectionTrajectory r lam a₀
        (fun _ => c) n i - lam * c i / (1 - r i)) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r lam a₀ c hr (n + 1) i,
    finiteVectorConnectionTrajectory_const_equilibrium_error
    r lam a₀ c hr n i]
  have hr2 : (r i) ^ 2 ≤ 1 := by
    nlinarith [hr0 i, hr1 i]
  calc
    ((r i) ^ (n + 1) *
        (a₀ i - lam * c i / (1 - r i))) ^ 2 =
      (r i) ^ 2 * ((r i) ^ n *
        (a₀ i - lam * c i / (1 - r i))) ^ 2 := by
          rw [pow_succ]
          ring
    _ ≤ 1 * ((r i) ^ n *
        (a₀ i - lam * c i / (1 - r i))) ^ 2 :=
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ = ((r i) ^ n *
        (a₀ i - lam * c i / (1 - r i))) ^ 2 := by ring









/--
Coordinatewise finite-time stability when both the initial vector and
the forcing history are perturbed. Each mode has its own nonnegative
geometric envelope, and no strict-contraction assumption is needed
for this finite-horizon estimate.

**Assumptions:** a finite real coordinate type; modewise nonnegative
bounds q i on |r i|; nonnegative initial discrepancy bounds M i;
nonnegative forcing discrepancy bounds D i; and uniform-in-time
coordinatewise bounds on both discrepancies. No symmetry, positivity
of coupling entries, or strict contraction is assumed.
-/
theorem finiteVectorConnectionTrajectory_coordinatewise_joint_perturbation_bound
    {m : ℕ} (r q M D : Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hq0 : ∀ i, 0 ≤ q i)
    (hr : ∀ i, |r i| ≤ q i)
    (hM : ∀ i, |a i - b i| ≤ M i)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D i) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r lam a j₁ n i -
        finiteVectorConnectionTrajectory r lam b j₂ n i| ≤
      q i ^ n * M i +
        |lam| * D i * finiteConnectionMemoryFactor (q i) n := by
  intro n
  induction n with
  | zero =>
      intro i
      simpa [finiteVectorConnectionTrajectory_zero,
        finiteConnectionMemoryFactor] using hM i
  | succ n ih =>
      intro i
      rw [finiteVectorConnectionTrajectory_step,
        finiteVectorConnectionTrajectory_step]
      let diff :=
        finiteVectorConnectionTrajectory r lam a j₁ n i -
          finiteVectorConnectionTrajectory r lam b j₂ n i
      have hfirst :
          |r i * diff| ≤
            q i * (q i ^ n * M i +
              |lam| * D i * finiteConnectionMemoryFactor (q i) n) := by
        rw [abs_mul]
        calc
          |r i| * |diff| ≤ q i * |diff| :=
            mul_le_mul_of_nonneg_right (hr i) (abs_nonneg diff)
          _ ≤ q i *
              (q i ^ n * M i +
                |lam| * D i * finiteConnectionMemoryFactor (q i) n) :=
            mul_le_mul_of_nonneg_left (ih i) (hq0 i)
      have hsecond :
          |lam * (j₁ n i - j₂ n i)| ≤ |lam| * D i := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD n i) (abs_nonneg lam)
      have hregroup :
          (r i * finiteVectorConnectionTrajectory r lam a j₁ n i +
              lam * j₁ n i) -
            (r i * finiteVectorConnectionTrajectory r lam b j₂ n i +
              lam * j₂ n i) =
            r i * diff + lam * (j₁ n i - j₂ n i) := by
        dsimp [diff]
        ring
      rw [hregroup]
      calc
        |r i * diff + lam * (j₁ n i - j₂ n i)| ≤
            |r i * diff| + |lam * (j₁ n i - j₂ n i)| :=
          abs_add _ _
        _ ≤
            q i * (q i ^ n * M i +
              |lam| * D i * finiteConnectionMemoryFactor (q i) n) +
              |lam| * D i := add_le_add hfirst hsecond
        _ = q i ^ (n + 1) * M i +
              |lam| * D i * finiteConnectionMemoryFactor (q i) (n + 1) := by
          rw [finiteConnectionMemoryFactor, pow_succ]
          ring











end CRPCRD.Omnidirectional

/-!
## General coupled contraction

The paper's equation (111) uses a symmetric positive-definite stiffness
matrix. The following result isolates a finite-dimensional discrete
contraction statement for a genuinely coupled matrix (off-diagonal
entries are allowed). The Euclidean-energy contraction inequality is
an explicit hypothesis; this module does not derive it from positive
definiteness of a matrix or identify the recurrence with the continuous
ODE (110)--(111).
-/

namespace CRPCRD.Omnidirectional

/-- Sum-of-squares energy of a finite real connection vector. -/
def finiteConnectionEnergy {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i) ^ 2

/-- One update by an arbitrary finite real coupling matrix. -/
def finiteCoupledConnectionLinearStep
    {m : ℕ} (A : Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ j : Fin m, A i j * x j

/-- Iteration of a finite coupled linear connection update. -/
def finiteCoupledConnectionTrajectory
    {m : ℕ} (A : Fin m → Fin m → ℝ) (a₀ : Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => a₀
  | n + 1 =>
      finiteCoupledConnectionLinearStep A
        (finiteCoupledConnectionTrajectory A a₀ n)

/-- The finite Euclidean energy is nonnegative. -/
theorem finiteConnectionEnergy_nonneg
    {m : ℕ} (x : Fin m → ℝ) :
    0 ≤ finiteConnectionEnergy x := by
  unfold finiteConnectionEnergy
  exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)

/--
Finite-dimensional energy stability for time-varying, coordinatewise
forcing perturbations in a diagonally damped vector connection.
Each coordinate has its own forcing-error budget at every time step;
the resulting energy bound is the sum of the squared finite
convolution budgets, retaining the actual damping powers instead of
replacing them by a uniform worst-case geometric envelope.

**Assumptions:** a finite real coordinate type, arbitrary real
modewise damping factors and feedback gain, a common arbitrary initial
vector, and nonnegative coordinate/time-dependent bounds on the
difference between two forcing histories. No contraction, positivity
of damping, or uniform-in-time forcing bound is required.
-/
theorem finiteVectorConnectionTrajectory_time_varying_forcing_energy_bound
    {m : ℕ} (r : Fin m → ℝ) (D : ℕ → Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D k i)
    (hD_nonneg : ∀ k i, 0 ≤ D k i) :
    ∀ n,
      finiteConnectionEnergy
        (fun i =>
          finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ≤
      ∑ i : Fin m,
        (|lam| * (∑ k ∈ Finset.range n,
          |r i| ^ (n - 1 - k) * D k i)) ^ 2 := by
  have hcoord : ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i| ≤
      |lam| * (∑ k ∈ Finset.range n,
        |r i| ^ (n - 1 - k) * D k i) := by
    intro n i
    rw [finiteVectorConnectionTrajectory_forcing_difference_convolution]
    rw [abs_mul]
    calc
      |lam| *
          |∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)| ≤
        |lam| *
          (∑ k ∈ Finset.range n,
            |r i| ^ (n - 1 - k) * D k i) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg lam)
          calc
            |∑ k ∈ Finset.range n,
                r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)| ≤
              ∑ k ∈ Finset.range n,
                |r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)| := by
                  exact Finset.abs_sum_le_sum_abs _ _
            _ ≤
              ∑ k ∈ Finset.range n,
                |r i| ^ (n - 1 - k) * D k i := by
                  apply Finset.sum_le_sum
                  intro k hk
                  rw [abs_mul, abs_pow]
                  exact mul_le_mul_of_nonneg_left
                    (hD k i)
                    (pow_nonneg (abs_nonneg (r i)) _)
      _ = |lam| *
          (∑ k ∈ Finset.range n,
            |r i| ^ (n - 1 - k) * D k i) := rfl
  intro n
  unfold finiteConnectionEnergy
  apply Finset.sum_le_sum
  intro i hi
  let B : ℝ :=
    |lam| * (∑ k ∈ Finset.range n,
      |r i| ^ (n - 1 - k) * D k i)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (abs_nonneg lam)
      (Finset.sum_nonneg fun k hk =>
        mul_nonneg
          (pow_nonneg (abs_nonneg (r i)) _)
          (hD_nonneg k i))
  have hbound := hcoord n i
  have hproduct :
      0 ≤
        (B -
          |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) *
        (B +
          |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) :=
    mul_nonneg (sub_nonneg.mpr (by simpa [B] using hbound))
      (add_nonneg hB (abs_nonneg _))
  show
    (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
      finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ^ 2 ≤ B ^ 2
  nlinarith [sq_abs
    (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
      finiteVectorConnectionTrajectory r lam a₀ j₂ n i), hproduct,
    sq_nonneg B]

/--
Finite-dimensional energy stability for simultaneous coordinatewise
initial-state errors and time-varying forcing errors in a diagonally
damped vector connection. Each coordinate and each forcing time has
its own nonnegative error budget; the estimate retains the exact
mode-dependent damping powers in the finite convolution.

**Assumptions:** a finite real coordinate type, arbitrary real
modewise damping factors and feedback gain, coordinatewise initial
error bounds M i, and nonnegative time- and coordinate-dependent
forcing error bounds D k i. No contraction or uniform-in-time bound
is required.
-/
theorem finiteVectorConnectionTrajectory_coordinatewise_time_varying_joint_perturbation_energy_bound
    {m : ℕ} (r M : Fin m → ℝ) (D : ℕ → Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hM : ∀ i, |a i - b i| ≤ M i)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D k i)
    (hM_nonneg : ∀ i, 0 ≤ M i)
    (hD_nonneg : ∀ k i, 0 ≤ D k i) :
    ∀ n,
      finiteConnectionEnergy
        (fun i =>
          finiteVectorConnectionTrajectory r lam a j₁ n i -
            finiteVectorConnectionTrajectory r lam b j₂ n i) ≤
      ∑ i : Fin m,
        (|r i| ^ n * M i +
          |lam| * (∑ k ∈ Finset.range n,
            |r i| ^ (n - 1 - k) * D k i)) ^ 2 := by
  have hcoord : ∀ n i,
      |finiteVectorConnectionTrajectory r lam a j₁ n i -
        finiteVectorConnectionTrajectory r lam b j₂ n i| ≤
      |r i| ^ n * M i +
        |lam| * (∑ k ∈ Finset.range n,
          |r i| ^ (n - 1 - k) * D k i) := by
    intro n i
    have hformula :=
      finiteVectorConnectionTrajectory_interval_difference_convolution
        r lam a b j₁ j₂ 0 n i
    have hformula' :
        finiteVectorConnectionTrajectory r lam a j₁ n i -
          finiteVectorConnectionTrajectory r lam b j₂ n i =
        r i ^ n * (a i - b i) +
          lam * (∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)) := by
      simpa [finiteVectorConnectionTrajectory_zero] using hformula
    rw [hformula']
    calc
      |r i ^ n * (a i - b i) +
          lam * (∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * (j₁ k i - j₂ k i))| ≤
        |r i ^ n * (a i - b i)| +
          |lam * (∑ k ∈ Finset.range n,
            r i ^ (n - 1 - k) * (j₁ k i - j₂ k i))| := abs_add _ _
      _ ≤ |r i| ^ n * M i +
          |lam| * (∑ k ∈ Finset.range n,
            |r i| ^ (n - 1 - k) * D k i) := by
        rw [abs_mul, abs_pow, abs_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hM i)
            (pow_nonneg (abs_nonneg (r i)) n)
        · apply mul_le_mul_of_nonneg_left _ (abs_nonneg lam)
          calc
            |∑ k ∈ Finset.range n,
                r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)| ≤
              ∑ k ∈ Finset.range n,
                |r i ^ (n - 1 - k) * (j₁ k i - j₂ k i)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range n,
                |r i| ^ (n - 1 - k) * D k i := by
              apply Finset.sum_le_sum
              intro k hk
              rw [abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_left (hD k i)
                (pow_nonneg (abs_nonneg (r i)) _)
  intro n
  unfold finiteConnectionEnergy
  apply Finset.sum_le_sum
  intro i hi
  let B : ℝ :=
    |r i| ^ n * M i +
      |lam| * (∑ k ∈ Finset.range n,
        |r i| ^ (n - 1 - k) * D k i)
  have hB : 0 ≤ B := by
    dsimp [B]
    apply add_nonneg
    · exact mul_nonneg
        (pow_nonneg (abs_nonneg (r i)) n) (hM_nonneg i)
    · exact mul_nonneg (abs_nonneg lam)
        (Finset.sum_nonneg fun k hk =>
          mul_nonneg
            (pow_nonneg (abs_nonneg (r i)) _)
            (hD_nonneg k i))
  have hbound := hcoord n i
  have hproduct :
      0 ≤
        (B -
          |finiteVectorConnectionTrajectory r lam a j₁ n i -
            finiteVectorConnectionTrajectory r lam b j₂ n i|) *
        (B +
          |finiteVectorConnectionTrajectory r lam a j₁ n i -
            finiteVectorConnectionTrajectory r lam b j₂ n i|) :=
    mul_nonneg (sub_nonneg.mpr (by simpa [B] using hbound))
      (add_nonneg hB (abs_nonneg _))
  show
    (finiteVectorConnectionTrajectory r lam a j₁ n i -
      finiteVectorConnectionTrajectory r lam b j₂ n i) ^ 2 ≤ B ^ 2
  nlinarith [sq_abs
    (finiteVectorConnectionTrajectory r lam a j₁ n i -
      finiteVectorConnectionTrajectory r lam b j₂ n i), hproduct,
    sq_nonneg B]

/-- Every iterate of an arbitrary coupled matrix contracts at the
geometric rate q^(2n), provided its one-step energy contraction
inequality holds. -/
theorem finiteCoupledConnectionTrajectory_energy_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (q : ℝ)
    (a₀ : Fin m → ℝ)
    (hcontract : ∀ x,
      finiteConnectionEnergy (finiteCoupledConnectionLinearStep A x) ≤
        q ^ 2 * finiteConnectionEnergy x) :
    ∀ n,
      finiteConnectionEnergy (finiteCoupledConnectionTrajectory A a₀ n) ≤
        q ^ (2 * n) * finiteConnectionEnergy a₀ := by
  intro n
  induction n with
  | zero =>
      simp [finiteCoupledConnectionTrajectory]
  | succ n ih =>
      change finiteConnectionEnergy
          (finiteCoupledConnectionLinearStep A
            (finiteCoupledConnectionTrajectory A a₀ n)) ≤
          q ^ (2 * (n + 1)) * finiteConnectionEnergy a₀
      calc
        finiteConnectionEnergy
            (finiteCoupledConnectionLinearStep A
              (finiteCoupledConnectionTrajectory A a₀ n)) ≤
            q ^ 2 *
              finiteConnectionEnergy
                (finiteCoupledConnectionTrajectory A a₀ n) :=
          hcontract _
        _ ≤ q ^ 2 * (q ^ (2 * n) * finiteConnectionEnergy a₀) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg q)
        _ = q ^ (2 * (n + 1)) * finiteConnectionEnergy a₀ := by
          rw [Nat.mul_succ, pow_add]
          ring

/-- A coupled update satisfying the stated energy contraction
hypothesis is nonincreasing in squared Euclidean energy. -/
theorem finiteCoupledConnectionLinearStep_energy_le
    {m : ℕ} (A : Fin m → Fin m → ℝ) (q : ℝ)
    (hq : q ^ 2 ≤ 1)
    (hcontract : ∀ x,
      finiteConnectionEnergy (finiteCoupledConnectionLinearStep A x) ≤
        q ^ 2 * finiteConnectionEnergy x) :
    ∀ x, finiteConnectionEnergy (finiteCoupledConnectionLinearStep A x) ≤
      finiteConnectionEnergy x := by
  intro x
  calc
    finiteConnectionEnergy (finiteCoupledConnectionLinearStep A x) ≤
        q ^ 2 * finiteConnectionEnergy x := hcontract x
    _ ≤ 1 * finiteConnectionEnergy x :=
      mul_le_mul_of_nonneg_right hq (finiteConnectionEnergy_nonneg x)
    _ = finiteConnectionEnergy x := by ring



end CRPCRD.Omnidirectional

namespace CRPCRD.Omnidirectional

/-- One forced update for a finite coupled connection matrix. -/
def finiteCoupledConnectionForcedStep
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (x f : Fin m → ℝ) : Fin m → ℝ :=
  fun i => (∑ j : Fin m, A i j * x j) + lam * f i

/-- Iteration of a finite coupled connection matrix with a
time-dependent bounded forcing vector. -/
def finiteCoupledConnectionForcedTrajectory
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (f : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => a₀
  | n + 1 =>
      finiteCoupledConnectionForcedStep A lam
        (finiteCoupledConnectionForcedTrajectory A lam a₀ f n) (f n)

/-- A row-sum bound on the absolute matrix coefficients gives
a coordinatewise contraction estimate in the sup norm. -/
theorem finiteCoupledConnectionLinearStep_coordinate_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r B : ℝ)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hB : 0 ≤ B) (x : Fin m → ℝ)
    (hx : ∀ j, |x j| ≤ B) :
    ∀ i,
      |finiteCoupledConnectionLinearStep A x i| ≤ r * B := by
  intro i
  unfold finiteCoupledConnectionLinearStep
  calc
    |∑ j : Fin m, A i j * x j| ≤
        ∑ j : Fin m, |A i j * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |A i j| * |x j| := by
      simp [abs_mul]
    _ ≤ ∑ j : Fin m, |A i j| * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = B * (∑ j : Fin m, |A i j|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ B * r := mul_le_mul_of_nonneg_left (hrow i) hB
    _ = r * B := by ring

/-- A bounded forcing term adds at most |lam| C to the
coordinatewise contraction estimate for one update. -/
theorem finiteCoupledConnectionForcedStep_coordinate_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r B lam C : ℝ)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hB : 0 ≤ B)
    (x f : Fin m → ℝ)
    (hx : ∀ j, |x j| ≤ B)
    (hf : ∀ i, |f i| ≤ C) :
    ∀ i,
      |finiteCoupledConnectionForcedStep A lam x f i| ≤
        r * B + |lam| * C := by
  intro i
  unfold finiteCoupledConnectionForcedStep
  calc
    |(∑ j : Fin m, A i j * x j) + lam * f i| ≤
        |∑ j : Fin m, A i j * x j| + |lam * f i| :=
      abs_add _ _
    _ ≤ r * B + |lam| * C :=
      add_le_add
        (finiteCoupledConnectionLinearStep_coordinate_bound
          A r B hrow hB x hx i)
        (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg lam))

/-- Uniform coordinatewise stability for a finite coupled
forced system. If every absolute row sum is at most r<1 and
the forcing is bounded by C, then every coordinate remains
bounded by M + |lam| C/(1-r), independently of time.

This is a discrete sup-norm counterpart of the connection bound
in Theorem 11.1. It does not identify the row-sum condition with
the paper's symmetric positive-definite matrix hypothesis. -/
theorem finiteCoupledConnectionForcedTrajectory_uniform_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r lam M C : ℝ)
    (hr1 : r < 1)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (a₀ : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (hinit : ∀ i, |a₀ i| ≤ M)
    (hforce : ∀ n i, |f n i| ≤ C) :
    ∀ n i,
      |finiteCoupledConnectionForcedTrajectory A lam a₀ f n i| ≤
        M + |lam| * C / (1 - r) := by
  let P : ℝ := |lam| * C
  have hP : 0 ≤ P := by
    dsimp [P]
    exact mul_nonneg (abs_nonneg lam) hC
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hB : 0 ≤ M + P / (1 - r) :=
    add_nonneg hM (div_nonneg hP hden.le)
  have hfixed :
      r * (M + P / (1 - r)) + P ≤ M + P / (1 - r) := by
    have hremoved : 0 ≤ (1 - r) * M :=
      mul_nonneg (sub_nonneg.mpr hr1.le) hM
    have heq :
        r * (M + P / (1 - r)) + P =
          M + P / (1 - r) - (1 - r) * M := by
      field_simp [ne_of_gt hden]
      ring
    rw [heq]
    linarith
  have hbase : M ≤ M + P / (1 - r) :=
    le_add_of_nonneg_right (div_nonneg hP hden.le)
  have hbound :
      ∀ n i,
        |finiteCoupledConnectionForcedTrajectory A lam a₀ f n i| ≤
          M + P / (1 - r) := by
    intro n
    induction n with
    | zero =>
        intro i
        exact le_trans (hinit i) hbase
    | succ n ih =>
        intro i
        change
          |finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) i| ≤ M + P / (1 - r)
        calc
          |finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) i| ≤
              r * (M + P / (1 - r)) + |lam| * C :=
            finiteCoupledConnectionForcedStep_coordinate_bound
              A r (M + P / (1 - r)) lam C hrow hB
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) (ih) (hforce n) i
          _ = r * (M + P / (1 - r)) + P := by
            simp [P]
          _ ≤ M + P / (1 - r) := hfixed
  intro n i
  simpa [P] using hbound n i


/-- Finite-time coordinatewise estimate for the coupled forced
recurrence. The first term records the damped initial condition;
the second is the accumulated bounded forcing. -/
theorem finiteCoupledConnectionForcedTrajectory_finite_time_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r lam M C : ℝ)
    (hr0 : 0 ≤ r) (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (a₀ : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (hinit : ∀ i, |a₀ i| ≤ M)
    (hforce : ∀ n i, |f n i| ≤ C) :
    ∀ n i,
      |finiteCoupledConnectionForcedTrajectory A lam a₀ f n i| ≤
        r ^ n * M +
          |lam| * C * finiteConnectionMemoryFactor r n := by
  have hmem_nonneg : ∀ n, 0 ≤ finiteConnectionMemoryFactor r n := by
    intro n
    induction n with
    | zero => simp [finiteConnectionMemoryFactor]
    | succ n ih =>
        simp [finiteConnectionMemoryFactor]
        positivity
  have hbound :
      ∀ n i,
        |finiteCoupledConnectionForcedTrajectory A lam a₀ f n i| ≤
          r ^ n * M +
            |lam| * C * finiteConnectionMemoryFactor r n := by
    intro n
    induction n with
    | zero =>
        intro i
        simpa [finiteCoupledConnectionForcedTrajectory,
          finiteConnectionMemoryFactor] using hinit i
    | succ n ih =>
        intro i
        have hB :
            0 ≤ r ^ n * M +
              |lam| * C * finiteConnectionMemoryFactor r n :=
          add_nonneg
            (mul_nonneg (pow_nonneg hr0 n) hM)
            (mul_nonneg
              (mul_nonneg (abs_nonneg lam) hC) (hmem_nonneg n))
        change
          |finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) i| ≤
            r ^ (n + 1) * M +
              |lam| * C * finiteConnectionMemoryFactor r (n + 1)
        calc
          |finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) i| ≤
              r * (r ^ n * M +
                |lam| * C * finiteConnectionMemoryFactor r n) +
                |lam| * C :=
            finiteCoupledConnectionForcedStep_coordinate_bound
              A r (r ^ n * M +
                |lam| * C * finiteConnectionMemoryFactor r n)
              lam C hrow hB
              (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
              (f n) ih (hforce n) i
          _ = r ^ (n + 1) * M +
                |lam| * C *
                  (1 + r * finiteConnectionMemoryFactor r n) := by
            rw [pow_succ]
            ring
          _ = r ^ (n + 1) * M +
                |lam| * C * finiteConnectionMemoryFactor r (n + 1) := by
            simp [finiteConnectionMemoryFactor]
  intro n i
  exact hbound n i


/-- Finite-time sensitivity to the initial connection vector when
two coupled trajectories share the same forcing sequence. Under the
absolute row-sum contraction, an initial coordinatewise discrepancy
M decays at least as r^n M. -/
theorem finiteCoupledConnectionForcedTrajectory_initial_difference_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r lam M : ℝ)
    (hr0 : 0 ≤ r)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hM : 0 ≤ M)
    (a b : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (hinit : ∀ i, |a i - b i| ≤ M) :
    ∀ n i,
      |finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b f n i| ≤
          r ^ n * M := by
  have hbound :
      ∀ n i,
        |finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i| ≤
            r ^ n * M := by
    intro n
    induction n with
    | zero =>
        intro i
        simpa [finiteCoupledConnectionForcedTrajectory] using hinit i
    | succ n ih =>
        intro i
        have hB : 0 ≤ r ^ n * M :=
          mul_nonneg (pow_nonneg hr0 n) hM
        have heq :
            (finiteCoupledConnectionForcedStep A lam
                (finiteCoupledConnectionForcedTrajectory A lam a f n) (f n) i) -
            (finiteCoupledConnectionForcedStep A lam
                (finiteCoupledConnectionForcedTrajectory A lam b f n) (f n) i) =
              finiteCoupledConnectionLinearStep A
                (fun j =>
                  finiteCoupledConnectionForcedTrajectory A lam a f n j -
                  finiteCoupledConnectionForcedTrajectory A lam b f n j) i := by
          simp [finiteCoupledConnectionForcedStep,
            finiteCoupledConnectionLinearStep, Finset.sum_sub_distrib]
          simp only [mul_sub, Finset.sum_sub_distrib]
        change
          |finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam a f n) (f n) i -
            finiteCoupledConnectionForcedStep A lam
              (finiteCoupledConnectionForcedTrajectory A lam b f n) (f n) i| ≤
            r ^ (n + 1) * M
        rw [heq]
        calc
          |finiteCoupledConnectionLinearStep A
              (fun j =>
                finiteCoupledConnectionForcedTrajectory A lam a f n j -
                finiteCoupledConnectionForcedTrajectory A lam b f n j) i| ≤
              r * (r ^ n * M) :=
            finiteCoupledConnectionLinearStep_coordinate_bound
              A r (r ^ n * M) hrow hB
              (fun j =>
                finiteCoupledConnectionForcedTrajectory A lam a f n j -
                finiteCoupledConnectionForcedTrajectory A lam b f n j)
              ih i
          _ = r ^ (n + 1) * M := by
            rw [pow_succ]
            ring
  intro n i
  exact hbound n i


/-!
## Positive diagonal stiffness and implicit-Euler damping

For a diagonal positive stiffness operator K, the implicit Euler
resolvent has mode factor (1 + τ κᵢ)⁻¹. These results derive strict
damping from τ>0 and κᵢ>0, rather than assuming an unrelated
contraction factor. This is the diagonal finite-mode case only; it
does not diagonalize a general positive-definite matrix.
-/

/-- Implicit-Euler damping factor for a positive diagonal stiffness
coefficient. -/
noncomputable def finiteImplicitStiffnessFactor (τ κ : ℝ) : ℝ :=
  1 / (1 + τ * κ)

/-- Positive time step and positive stiffness give a positive
implicit-Euler factor. -/
theorem finiteImplicitStiffnessFactor_pos
    (τ κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) :
    0 < finiteImplicitStiffnessFactor τ κ := by
  unfold finiteImplicitStiffnessFactor
  apply div_pos one_pos
  positivity

/-- Positive time step and positive stiffness make the
implicit-Euler factor strictly smaller than one. -/
theorem finiteImplicitStiffnessFactor_lt_one
    (τ κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) :
    finiteImplicitStiffnessFactor τ κ < 1 := by
  unfold finiteImplicitStiffnessFactor
  have hden : 0 < 1 + τ * κ := by positivity
  have hprod : 0 < τ * κ := mul_pos hτ hκ
  rw [div_lt_iff₀ hden]
  nlinarith [hprod]

/-- Every power of the positive diagonal implicit-Euler factor
lies in [0,1]. -/
theorem finiteImplicitStiffnessFactor_pow_le_one
    (τ κ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) (n : ℕ) :
    0 ≤ (finiteImplicitStiffnessFactor τ κ) ^ n ∧
      (finiteImplicitStiffnessFactor τ κ) ^ n ≤ 1 := by
  have hpos := finiteImplicitStiffnessFactor_pos τ κ hτ hκ
  have hle := finiteImplicitStiffnessFactor_lt_one τ κ hτ hκ
  constructor
  · exact pow_nonneg hpos.le n
  · induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        calc
          (finiteImplicitStiffnessFactor τ κ) ^ n *
              finiteImplicitStiffnessFactor τ κ ≤ 1 * 1 :=
            mul_le_mul ih hle.le hpos.le (by norm_num)
          _ = 1 := by norm_num

/-- One diagonal stiffness mode under implicit Euler. -/
noncomputable def finiteImplicitStiffnessMode
    (τ κ a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 =>
      finiteImplicitStiffnessFactor τ κ *
        finiteImplicitStiffnessMode τ κ a₀ n

/-- Exact closed form for a diagonal implicit-Euler mode. -/
theorem finiteImplicitStiffnessMode_eq
    (τ κ a₀ : ℝ) (n : ℕ) :
    finiteImplicitStiffnessMode τ κ a₀ n =
      (finiteImplicitStiffnessFactor τ κ) ^ n * a₀ := by
  induction n with
  | zero => simp [finiteImplicitStiffnessMode]
  | succ n ih =>
      rw [finiteImplicitStiffnessMode, ih, pow_succ]
      ring

/-- A positive diagonal stiffness mode never grows in absolute
value under implicit Euler. -/
theorem finiteImplicitStiffnessMode_abs_le_initial
    (τ κ a₀ : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) (n : ℕ) :
    |finiteImplicitStiffnessMode τ κ a₀ n| ≤ |a₀| := by
  rw [finiteImplicitStiffnessMode_eq]
  calc
    |(finiteImplicitStiffnessFactor τ κ) ^ n * a₀| =
        |(finiteImplicitStiffnessFactor τ κ) ^ n| * |a₀| := abs_mul _ _
    _ = (finiteImplicitStiffnessFactor τ κ) ^ n * |a₀| := by
      rw [abs_of_nonneg
        (finiteImplicitStiffnessFactor_pow_le_one τ κ hτ hκ n).1]
    _ ≤ 1 * |a₀| :=
      mul_le_mul_of_nonneg_right
        (finiteImplicitStiffnessFactor_pow_le_one τ κ hτ hκ n).2
        (abs_nonneg a₀)
    _ = |a₀| := by ring

/-- Finite diagonal positive stiffness vector, evolved modewise by
implicit Euler. -/
noncomputable def finiteDiagonalImplicitStiffnessTrajectory
    {m : ℕ} (τ : ℝ) (κ a₀ : Fin m → ℝ) :
    ℕ → Fin m → ℝ :=
  fun n i => finiteImplicitStiffnessMode τ (κ i) (a₀ i) n

/-- Every mode of a positive diagonal stiffness vector is
nonincreasing in absolute value under implicit Euler. -/
theorem finiteDiagonalImplicitStiffnessTrajectory_coordinate_bound
    {m : ℕ} (τ : ℝ) (κ a₀ : Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i) :
    ∀ n i,
      |finiteDiagonalImplicitStiffnessTrajectory τ κ a₀ n i| ≤
        |a₀ i| := by
  intro n i
  exact finiteImplicitStiffnessMode_abs_le_initial
    τ (κ i) (a₀ i) hτ (hκ i) n


/-- Implicit-Euler discretization of the forced diagonal
stiffness equation a'ᵢ = -κᵢ aᵢ + lam jᵢ, with the readout sampled
at the previous time level. -/
noncomputable def finiteDiagonalImplicitFeedbackTrajectory
    {m : ℕ} (τ lam : ℝ) (κ a₀ : Fin m → ℝ)
    (j : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun n i =>
    finiteConnectionTrajectory
      (finiteImplicitStiffnessFactor τ (κ i))
      (τ * lam * finiteImplicitStiffnessFactor τ (κ i))
      (a₀ i) (fun k => j k i) n

/-- One-step equation for the implicit-Euler diagonal feedback
trajectory. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_step
    {m : ℕ} (τ lam : ℝ) (κ a₀ : Fin m → ℝ)
    (j : ℕ → Fin m → ℝ) (n : ℕ) (i : Fin m) :
    finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀ j (n + 1) i =
      finiteImplicitStiffnessFactor τ (κ i) *
        finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀ j n i +
      τ * lam * finiteImplicitStiffnessFactor τ (κ i) * j n i := by
  simp [finiteDiagonalImplicitFeedbackTrajectory,
    finiteConnectionTrajectory]

/-- Finite-time bound for the implicit-Euler diagonal feedback
equation with bounded readout. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_coordinate_bound
    {m : ℕ} (τ lam : ℝ) (κ a₀ C : Fin m → ℝ)
    (j : ℕ → Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀ j n i| ≤
        (finiteImplicitStiffnessFactor τ (κ i)) ^ n * |a₀ i| +
          |τ * lam * finiteImplicitStiffnessFactor τ (κ i)| * C i *
            finiteConnectionMemoryFactor
              (finiteImplicitStiffnessFactor τ (κ i)) n := by
  intro n i
  exact finiteConnectionTrajectory_bound
    (finiteImplicitStiffnessFactor τ (κ i))
    (τ * lam * finiteImplicitStiffnessFactor τ (κ i))
    (a₀ i) (C i) (fun k => j k i)
    (finiteImplicitStiffnessFactor_pos τ (κ i) hτ (hκ i)).le
    (fun k => hreadout k i) n

/-- Uniform bound for the implicit-Euler diagonal feedback
equation. Positive stiffness makes each mode strictly contractive,
so bounded detector readouts yield a time-uniform connection bound. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_coordinate_uniform_bound
    {m : ℕ} (τ lam : ℝ) (κ a₀ C : Fin m → ℝ)
    (j : ℕ → Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i)
    (hC : ∀ i, 0 ≤ C i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀ j n i| ≤
        |a₀ i| +
          |τ * lam * finiteImplicitStiffnessFactor τ (κ i)| * C i /
            (1 - finiteImplicitStiffnessFactor τ (κ i)) := by
  intro n i
  exact finiteConnectionTrajectory_uniform_bound
    (finiteImplicitStiffnessFactor τ (κ i))
    (τ * lam * finiteImplicitStiffnessFactor τ (κ i))
    (a₀ i) (C i) (fun k => j k i)
    (finiteImplicitStiffnessFactor_pos τ (κ i) hτ (hκ i)).le
    (finiteImplicitStiffnessFactor_lt_one τ (κ i) hτ (hκ i))
    (hC i) (fun k => hreadout k i) n



/-- The diagonal implicit-Euler forcing radius simplifies exactly
to |lam| Cᵢ / κᵢ. This is the discrete counterpart of the
|lam| Cⱼ / (κ κ*) contribution in the continuous estimate (114),
with the mode stiffness κᵢ playing the role of the decay rate. -/
theorem finiteImplicitStiffness_forcing_radius
    (τ κ lam C : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) :
    |τ * lam * finiteImplicitStiffnessFactor τ κ| * C /
      (1 - finiteImplicitStiffnessFactor τ κ) =
        |lam| * C / κ := by
  have hden : 0 < 1 + τ * κ := by positivity
  have hdenne : 1 + τ * κ ≠ 0 := ne_of_gt hden
  have hgap :
      1 - 1 / (1 + τ * κ) = τ * κ / (1 + τ * κ) := by
    field_simp [hdenne]
    <;> ring
  have hfrac : 0 < 1 / (1 + τ * κ) := div_pos one_pos hden
  have habs :
      |τ * lam * (1 / (1 + τ * κ))| =
        τ * |lam| / (1 + τ * κ) := by
    rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hfrac]
    <;> ring
  unfold finiteImplicitStiffnessFactor
  rw [hgap, habs]
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hκne : κ ≠ 0 := ne_of_gt hκ
  field_simp [hτne, hκne, hdenne]
  <;> ring

/-- A positive diagonal stiffness mode driven by a uniformly
bounded readout has the explicit time-uniform radius
|a₀ᵢ| + |lam| Cᵢ / κᵢ. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_coordinate_uniform_bound_sharp
    {m : ℕ} (τ lam : ℝ) (κ a₀ C : Fin m → ℝ)
    (j : ℕ → Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i)
    (hC : ∀ i, 0 ≤ C i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀ j n i| ≤
        |a₀ i| + |lam| * C i / κ i := by
  intro n i
  have hbound :=
    finiteDiagonalImplicitFeedbackTrajectory_coordinate_uniform_bound
      τ lam κ a₀ C j hτ hκ hC hreadout n i
  have hradius :=
    finiteImplicitStiffness_forcing_radius
      τ (κ i) lam (C i) hτ (hκ i)
  rw [hradius] at hbound
  exact hbound



/-- Exact closed form for a diagonal implicit-Euler mode under a
constant readout. The trajectory is the geometric interpolation
between its initial value and the forced equilibrium lamj/κ. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_constant_readout
    {m : ℕ} (τ lam : ℝ) (κ a₀ j₀ : Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i)
    (i : Fin m) (n : ℕ) :
    finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀
      (fun _ => j₀) n i =
      (finiteImplicitStiffnessFactor τ (κ i)) ^ n * a₀ i +
        (lam * j₀ i / κ i) *
          (1 - (finiteImplicitStiffnessFactor τ (κ i)) ^ n) := by
  let ρ := finiteImplicitStiffnessFactor τ (κ i)
  have hforcing :
      τ * lam * ρ * j₀ i = (1 - ρ) * (lam * j₀ i / κ i) := by
    dsimp [ρ, finiteImplicitStiffnessFactor]
    have hκne : κ i ≠ 0 := ne_of_gt (hκ i)
    have hτκ : 0 < τ * κ i := mul_pos hτ (hκ i)
    have hdenne : 1 + τ * κ i ≠ 0 := by
      have hden : 0 < 1 + τ * κ i := by linarith
      exact ne_of_gt hden
    field_simp [hκne, hdenne]
    <;> ring
  induction n with
  | zero =>
      simp [finiteDiagonalImplicitFeedbackTrajectory,
        finiteConnectionTrajectory, ρ]
  | succ n ih =>
      rw [finiteDiagonalImplicitFeedbackTrajectory_step,
        ih]
      rw [hforcing]
      dsimp [ρ]
      rw [pow_succ]
      ring

/-- If the initial diagonal connection already equals the
constant-readout equilibrium in every mode, the implicit feedback
trajectory is stationary at every discrete time. -/
theorem finiteDiagonalImplicitFeedbackTrajectory_constant_equilibrium
    {m : ℕ} (τ lam : ℝ) (κ a₀ j₀ : Fin m → ℝ)
    (hτ : 0 < τ) (hκ : ∀ i, 0 < κ i)
    (hinitial : ∀ i, a₀ i = lam * j₀ i / κ i) :
    ∀ n i,
      finiteDiagonalImplicitFeedbackTrajectory τ lam κ a₀
        (fun _ => j₀) n i = lam * j₀ i / κ i := by
  intro n i
  rw [finiteDiagonalImplicitFeedbackTrajectory_constant_readout
    τ lam κ a₀ j₀ hτ hκ i n]
  rw [hinitial i]
  ring

end CRPCRD.Omnidirectional


namespace CRPCRD.Omnidirectional

/-- One implicit-Euler step for a genuinely coupled finite stiffness
matrix is nonexpansive in Euclidean energy when the stiffness is
symmetric positive definite. The step relation is
`x = y + τ K y`; the positive-definite quadratic form supplies the
dissipative cross term. This is a finite discrete stability result,
not a continuous-time semigroup estimate. -/
theorem finiteCoupledImplicitEuler_energy_nonincreasing_of_posDef
    {m : ℕ} (A : Fin m → Fin m → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ)
    (hsymm : ∀ i j, A i j = A j i)
    (hpos : ∀ y : Fin m → ℝ, y ≠ 0 →
      0 < ∑ i : Fin m, y i * (∑ j : Fin m, A i j * y j))
    (x y : Fin m → ℝ)
    (hstep : ∀ i, x i = y i + τ * (∑ j : Fin m, A i j * y j)) :
    finiteConnectionEnergy y ≤ finiteConnectionEnergy x := by
  let q : ℝ := ∑ i : Fin m, y i * (∑ j : Fin m, A i j * y j)
  let z : ℝ := ∑ i : Fin m, (∑ j : Fin m, A i j * y j) ^ 2
  have hq : 0 ≤ q := by
    dsimp [q]
    by_cases hy : y = 0
    · simp [hy]
    · exact (hpos y hy).le
  have hz : 0 ≤ z := by
    dsimp [z]
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have henergy :
      finiteConnectionEnergy x =
        finiteConnectionEnergy y + 2 * τ * q + τ ^ 2 * z := by
    rw [finiteConnectionEnergy, finiteConnectionEnergy]
    calc
      (∑ i : Fin m, x i ^ 2) =
          ∑ i : Fin m, (y i + τ * (∑ j : Fin m, A i j * y j)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
      _ = ∑ i : Fin m,
          ((y i) ^ 2 +
            2 * τ * (y i * (∑ j : Fin m, A i j * y j)) +
            τ ^ 2 * (∑ j : Fin m, A i j * y j) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i : Fin m, y i ^ 2) +
          (∑ i : Fin m, 2 * τ *
            (y i * (∑ j : Fin m, A i j * y j))) +
          (∑ i : Fin m, τ ^ 2 *
            (∑ j : Fin m, A i j * y j) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = finiteConnectionEnergy y + 2 * τ * q + τ ^ 2 * z := by
            simp [finiteConnectionEnergy, q, z, ← Finset.mul_sum]
  rw [henergy]
  dsimp [finiteConnectionEnergy]
  nlinarith




/-- Quantitative energy decay for a genuinely coupled implicit-Euler
step under uniform coercivity. If the quadratic form of the stiffness
matrix is bounded below by μ times the squared Euclidean norm, then
the energy before the step is bounded by the energy after the step
with the explicit factor 1 + 2τμ.

**Assumptions:** finite real coordinate space Fin m; nonnegative
time step τ; a real coupling matrix A whose quadratic form satisfies
μ * ‖y‖² ≤ ⟪y, Ay⟫ for every vector y, with μ > 0; and the implicit
step relation x = y + τ A y. Symmetry is not separately required:
the stated coercivity of the quadratic form is the exact property
used. This is a finite discrete estimate, not a continuous-time
semigroup or decay-rate theorem. -/
theorem finiteCoupledImplicitEuler_energy_quantitative_contraction_of_coercive
    {m : ℕ} (A : Fin m → Fin m → ℝ) (τ μ : ℝ)
    (hτ : 0 ≤ τ) (hμ : 0 < μ)
    (hcoercive : ∀ y : Fin m → ℝ,
      μ * finiteConnectionEnergy y ≤
        ∑ i : Fin m, y i * (∑ j : Fin m, A i j * y j))
    (x y : Fin m → ℝ)
    (hstep : ∀ i,
      x i = y i + τ * (∑ j : Fin m, A i j * y j)) :
    (1 + 2 * τ * μ) * finiteConnectionEnergy y ≤
      finiteConnectionEnergy x := by
  let q : ℝ :=
    ∑ i : Fin m, y i * (∑ j : Fin m, A i j * y j)
  let z : ℝ :=
    ∑ i : Fin m, (∑ j : Fin m, A i j * y j) ^ 2
  have hq : μ * finiteConnectionEnergy y ≤ q := by
    exact hcoercive y
  have hz : 0 ≤ z := by
    dsimp [z]
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have henergy :
      finiteConnectionEnergy x =
        finiteConnectionEnergy y + 2 * τ * q + τ ^ 2 * z := by
    rw [finiteConnectionEnergy, finiteConnectionEnergy]
    calc
      (∑ i : Fin m, x i ^ 2) =
          ∑ i : Fin m, (y i + τ * (∑ j : Fin m, A i j * y j)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
      _ = ∑ i : Fin m,
          ((y i) ^ 2 +
            2 * τ * (y i * (∑ j : Fin m, A i j * y j)) +
            τ ^ 2 * (∑ j : Fin m, A i j * y j) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i : Fin m, y i ^ 2) +
          (∑ i : Fin m, 2 * τ *
            (y i * (∑ j : Fin m, A i j * y j))) +
          (∑ i : Fin m, τ ^ 2 *
            (∑ j : Fin m, A i j * y j) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = finiteConnectionEnergy y + 2 * τ * q + τ ^ 2 * z := by
            simp [finiteConnectionEnergy, q, z, ← Finset.mul_sum]
  have hE : 0 ≤ finiteConnectionEnergy y :=
    finiteConnectionEnergy_nonneg y
  have hcross :
      2 * τ * (μ * finiteConnectionEnergy y) ≤ 2 * τ * q :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  rw [henergy]
  have hEdef : finiteConnectionEnergy y = ∑ i : Fin m, y i ^ 2 := rfl
  nlinarith [hz, hE, hcross, hτ, hEdef]

end CRPCRD.Omnidirectional


namespace CRPCRD.Omnidirectional

/-- An affine, genuinely coupled implicit-Euler step is nonexpansive
relative to any stated equilibrium. The forcing vector must equal
the stiffness matrix applied to that equilibrium. Thus the estimate
controls deviations from the forced stationary state, not merely
decay of the unforced origin. -/
theorem finiteCoupledImplicitEuler_affine_energy_nonincreasing_of_posDef
    {m : ℕ} (A : Fin m → Fin m → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ)
    (hsymm : ∀ i j, A i j = A j i)
    (hpos : ∀ y : Fin m → ℝ, y ≠ 0 →
      0 < ∑ i : Fin m, y i * (∑ j : Fin m, A i j * y j))
    (b e x y : Fin m → ℝ)
    (hforce : ∀ i, b i = ∑ j : Fin m, A i j * e j)
    (hstep : ∀ i, x i =
      y i + τ * ((∑ j : Fin m, A i j * y j) - b i)) :
    finiteConnectionEnergy (fun i => y i - e i) ≤
      finiteConnectionEnergy (fun i => x i - e i) := by
  have hshift : ∀ i,
      x i - e i =
        (y i - e i) +
          τ * (∑ j : Fin m, A i j * (y j - e j)) := by
    intro i
    rw [hstep i, hforce i]
    rw [← Finset.sum_sub_distrib]
    have hsum :
        (∑ j : Fin m, (A i j * y j - A i j * e j)) =
          ∑ j : Fin m, A i j * (y j - e j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    ring
  exact finiteCoupledImplicitEuler_energy_nonincreasing_of_posDef
    A τ hτ hsymm hpos (fun i => x i - e i)
    (fun i => y i - e i) hshift




/-- Quantitative contraction of an affine, genuinely coupled
implicit-Euler step relative to a prescribed equilibrium. If the
forcing is exactly A e and the quadratic form of A is uniformly
coercive with constant μ > 0, then the equilibrium error energy
contracts by the explicit factor (1 + 2 τ μ)⁻¹.

**Assumptions:** finite real coordinate space Fin m; nonnegative
time step τ; a real matrix A whose quadratic form satisfies
μ * ‖v‖² ≤ ⟪v, A v⟫ for every v, with μ > 0; a prescribed
equilibrium e; forcing b = A e; and the implicit step
x = y + τ (A y - b). Symmetry is not separately assumed.
This is a finite one-step estimate and makes no continuous-time
decay claim. -/
theorem finiteCoupledImplicitEuler_affine_energy_quantitative_contraction_of_coercive
    {m : ℕ} (A : Fin m → Fin m → ℝ) (τ μ : ℝ)
    (hτ : 0 ≤ τ) (hμ : 0 < μ)
    (hcoercive : ∀ v : Fin m → ℝ,
      μ * finiteConnectionEnergy v ≤
        ∑ i : Fin m, v i * (∑ j : Fin m, A i j * v j))
    (b e x y : Fin m → ℝ)
    (hforce : ∀ i, b i = ∑ j : Fin m, A i j * e j)
    (hstep : ∀ i,
      x i = y i + τ * ((∑ j : Fin m, A i j * y j) - b i)) :
    (1 + 2 * τ * μ) *
        finiteConnectionEnergy (fun i => y i - e i) ≤
      finiteConnectionEnergy (fun i => x i - e i) := by
  have hshift : ∀ i,
      x i - e i =
        (y i - e i) +
          τ * (∑ j : Fin m, A i j * (y j - e j)) := by
    intro i
    rw [hstep i, hforce i]
    rw [← Finset.sum_sub_distrib]
    have hsum :
        (∑ j : Fin m, (A i j * y j - A i j * e j)) =
          ∑ j : Fin m, A i j * (y j - e j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    ring
  exact finiteCoupledImplicitEuler_energy_quantitative_contraction_of_coercive
    A τ μ hτ hμ hcoercive
    (fun i => x i - e i) (fun i => y i - e i) hshift

end CRPCRD.Omnidirectional

namespace CRPCRD.Omnidirectional

/-- Exact superposition principle for a finite coupled connection
recurrence with arbitrary time-dependent forcing. Evolving the sum
of two initial states under the sum of their forcing sequences is
identical to adding the two separately evolved trajectories.

**Assumptions:** a finite real coordinate type, an arbitrary real
coupling matrix and feedback gain, arbitrary initial vectors, and
arbitrary time-dependent forcing vectors. No symmetry, positivity,
contraction, or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_superposition
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (f g : ℕ → Fin m → ℝ) (n : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam
        (fun i => a i + b i)
        (fun k i => f k i + g k i) n =
      fun i =>
        finiteCoupledConnectionForcedTrajectory A lam a f n i +
        finiteCoupledConnectionForcedTrajectory A lam b g n i := by
  induction n with
  | zero =>
      funext i
      simp [finiteCoupledConnectionForcedTrajectory]
  | succ n ih =>
      funext i
      simp only [finiteCoupledConnectionForcedTrajectory,
        finiteCoupledConnectionForcedStep]
      rw [ih]
      simp [finiteCoupledConnectionLinearStep,
        Finset.sum_add_distrib, mul_add]
      ring


/-- Exact perturbation decomposition for a finite coupled forced
connection recurrence. The difference between two trajectories is
itself the trajectory generated by the difference of their initial
states and the pointwise difference of their forcing histories. This
is an exact finite-time sensitivity identity, not merely an upper
bound.

**Assumptions:** a finite real coordinate type, an arbitrary real
coupling matrix and feedback gain, two arbitrary initial vectors,
two arbitrary time-dependent forcing sequences, and a finite horizon.
No symmetry, positivity, contraction, or boundedness assumption is
required. -/
theorem finiteCoupledConnectionForcedTrajectory_difference_decomposition
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (f g : ℕ → Fin m → ℝ) (n : ℕ) :
    ∀ i,
      finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b g n i =
      finiteCoupledConnectionForcedTrajectory A lam
        (fun j => a j - b j)
        (fun k j => f k j - g k j) n i := by
  intro i
  have hinit :
      (fun j => b j + (a j - b j)) = a := by
    funext j
    ring
  have hforce :
      (fun k j => g k j + (f k j - g k j)) = f := by
    funext k
    funext j
    ring
  have hsuper := congrFun
    (finiteCoupledConnectionForcedTrajectory_superposition
      A lam b (fun j => a j - b j) g
      (fun k j => f k j - g k j) n) i
  rw [hinit, hforce] at hsuper
  linarith



/-- Finite-ensemble superposition for a coupled connection
recurrence. For any finite index set of independently chosen initial
vectors and time-dependent forcing sequences, evolving their
pointwise sums is exactly the pointwise sum of their individual
trajectories. This gives closure under arbitrary finite aggregation,
not only the two-channel case.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, a finite ensemble, and arbitrary
initial vectors and time-dependent forcing vectors. No symmetry,
positivity, contraction, or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_finite_sum
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam
        (fun i => ∑ p : Fin ι, a p i)
        (fun k i => ∑ p : Fin ι, f p k i) n =
      fun i => ∑ p : Fin ι,
        finiteCoupledConnectionForcedTrajectory A lam (a p)
          (fun k => f p k) n i := by
  induction n with
  | zero =>
      funext i
      simp [finiteCoupledConnectionForcedTrajectory]
  | succ n ih =>
      funext i
      simp only [finiteCoupledConnectionForcedTrajectory,
        finiteCoupledConnectionForcedStep]
      rw [ih]
      have hmatrix :
          (∑ j : Fin m, A i j *
              (∑ p : Fin ι,
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j)) =
            ∑ p : Fin ι,
              ∑ j : Fin m, A i j *
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j := by
        calc
          (∑ j : Fin m, A i j *
              (∑ p : Fin ι,
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j)) =
              ∑ j : Fin m, ∑ p : Fin ι,
                A i j *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun k => f p k) n j := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [Finset.mul_sum]
          _ = ∑ p : Fin ι, ∑ j : Fin m,
                A i j *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun k => f p k) n j := by
                rw [Finset.sum_comm]
      have hforce :
          lam * (∑ p : Fin ι, f p n i) =
            ∑ p : Fin ι, lam * f p n i := by
        rw [Finset.mul_sum]
      rw [hmatrix, hforce, Finset.sum_add_distrib]


/-- Weighted finite-ensemble superposition for a coupled connection
recurrence. Arbitrary real weights may be assigned independently to
each initial state and its time-dependent forcing sequence; evolving
the weighted aggregate is exactly the weighted aggregate of the
individual trajectories.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, a finite ensemble, arbitrary real
weights, initial vectors, and time-dependent forcing vectors. No
symmetry, positivity, contraction, or boundedness assumption is
required. -/
theorem finiteCoupledConnectionForcedTrajectory_weighted_finite_sum
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam
        (fun i => ∑ p : Fin ι, w p * a p i)
        (fun k i => ∑ p : Fin ι, w p * f p k i) n =
      fun i => ∑ p : Fin ι,
        w p * finiteCoupledConnectionForcedTrajectory A lam (a p)
          (fun k => f p k) n i := by
  induction n with
  | zero =>
      funext i
      simp [finiteCoupledConnectionForcedTrajectory]
  | succ n ih =>
      funext i
      simp only [finiteCoupledConnectionForcedTrajectory,
        finiteCoupledConnectionForcedStep]
      rw [ih]
      have hmatrix :
          (∑ j : Fin m, A i j *
              (∑ p : Fin ι,
                w p * finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j)) =
            ∑ p : Fin ι, w p *
              (∑ j : Fin m, A i j *
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j) := by
        calc
          (∑ j : Fin m, A i j *
              (∑ p : Fin ι,
                w p * finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun k => f p k) n j)) =
              ∑ j : Fin m, ∑ p : Fin ι,
                A i j * (w p *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun k => f p k) n j) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [Finset.mul_sum]
          _ = ∑ p : Fin ι, ∑ j : Fin m,
                A i j * (w p *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun k => f p k) n j) := by
                rw [Finset.sum_comm]
          _ = ∑ p : Fin ι, w p *
                (∑ j : Fin m, A i j *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun k => f p k) n j) := by
                apply Finset.sum_congr rfl
                intro p hp
                calc
                  (∑ j : Fin m, A i j *
                      (w p *
                        finiteCoupledConnectionForcedTrajectory A lam (a p)
                          (fun k => f p k) n j)) =
                    ∑ j : Fin m,
                      (A i j *
                        finiteCoupledConnectionForcedTrajectory A lam (a p)
                          (fun k => f p k) n j) * w p := by
                          apply Finset.sum_congr rfl
                          intro j hj
                          ring
                  _ = (∑ j : Fin m, A i j *
                        finiteCoupledConnectionForcedTrajectory A lam (a p)
                          (fun k => f p k) n j) * w p := by
                          rw [Finset.sum_mul]
                  _ = w p *
                        (∑ j : Fin m, A i j *
                          finiteCoupledConnectionForcedTrajectory A lam (a p)
                            (fun k => f p k) n j) := by ring
      have hforce :
          lam * (∑ p : Fin ι, w p * f p n i) =
            ∑ p : Fin ι, w p * (lam * f p n i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      rw [hmatrix, hforce, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring


/-- Exact restart law for a finite coupled connection recurrence
with time-dependent forcing. The tail of a trajectory after n steps
is the trajectory restarted from its state at n and driven by the
forcing sequence shifted by n.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, an arbitrary initial vector, and
an arbitrary time-dependent forcing sequence. No symmetry,
positivity, contraction, or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (n k : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam a₀ f (n + k) =
      finiteCoupledConnectionForcedTrajectory A lam
        (finiteCoupledConnectionForcedTrajectory A lam a₀ f n)
        (fun q => f (n + q)) k := by
  induction k with
  | zero =>
      simp [finiteCoupledConnectionForcedTrajectory]
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [finiteCoupledConnectionForcedTrajectory]
      rw [ih]



/-- Weighted finite-ensemble restart composition for a finite coupled
connection recurrence. Evolving a weighted aggregate through two
consecutive intervals is exactly the weighted aggregate of the
individual trajectories restarted at the intermediate time, each
with its own correspondingly shifted forcing history. Thus finite
ensemble aggregation commutes with non-autonomous interval restart.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, a finite ensemble with arbitrary
real weights, arbitrary initial vectors and time-dependent forcing
sequences, and two finite interval lengths. No symmetry, positivity,
contraction, or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_weighted_finite_sum_restart_interval
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n k : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam
        (fun i => ∑ p : Fin ι, w p * a p i)
        (fun t i => ∑ p : Fin ι, w p * f p t i) (n + k) =
      fun i => ∑ p : Fin ι,
        w p *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n)
            (fun t => f p (n + t)) k i := by
  have haggregate :=
    finiteCoupledConnectionForcedTrajectory_weighted_finite_sum
      A lam w a f (n + k)
  funext i
  rw [congrFun haggregate i]
  apply Finset.sum_congr rfl
  intro p hp
  rw [finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing]


/-- Exact Gram expansion of the squared connection energy of a finite
weighted ensemble of coupled forced trajectories. The aggregate energy
is the double weighted sum of all pairwise trajectory inner products,
so cross-ensemble interference is retained rather than discarded.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary real
ensemble weights, initial vectors, time-dependent forcing histories,
and a finite horizon. No symmetry, positivity, contraction, or
boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_energy_gram_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ) :
    finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam
            (fun j => ∑ p : Fin ι, w p * a p j)
            (fun t j => ∑ p : Fin ι, w p * f p t j) n i) =
      ∑ p : Fin ι, ∑ q : Fin ι,
        w p * w q *
          (∑ i : Fin m,
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) := by
  rw [finiteCoupledConnectionForcedTrajectory_weighted_finite_sum]
  unfold finiteConnectionEnergy
  have hexpand (i : Fin m) :
      (∑ p : Fin ι,
          w p * finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i) ^ 2 =
        ∑ p : Fin ι, ∑ q : Fin ι,
          (w p *
              finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n i) *
            (w q *
              finiteCoupledConnectionForcedTrajectory A lam (a q)
                (fun t => f q t) n i) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
  calc
    (∑ i : Fin m,
        (∑ p : Fin ι,
          w p * finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i) ^ 2) =
      ∑ i : Fin m, ∑ p : Fin ι, ∑ q : Fin ι,
        (w p *
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i) *
          (w q *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hexpand i
    _ = ∑ p : Fin ι, ∑ q : Fin ι, ∑ i : Fin m,
        (w p *
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i) *
          (w q *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
    _ = ∑ p : Fin ι, ∑ q : Fin ι,
        w p * w q *
          (∑ i : Fin m,
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        calc
          (∑ i : Fin m,
              (w p *
                  finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun t => f p t) n i) *
                (w q *
                  finiteCoupledConnectionForcedTrajectory A lam (a q)
                    (fun t => f q t) n i)) =
              ∑ i : Fin m,
                (w p * w q) *
                  (finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun t => f p t) n i *
                  finiteCoupledConnectionForcedTrajectory A lam (a q)
                    (fun t => f q t) n i) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = w p * w q *
              (∑ i : Fin m,
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun t => f p t) n i *
                finiteCoupledConnectionForcedTrajectory A lam (a q)
                  (fun t => f q t) n i) := by
                rw [Finset.mul_sum]


/-- Exact Gram expansion for the tail of a weighted finite ensemble
after an arbitrary restart time. The aggregate trajectory over the
combined horizon is represented by the double weighted sum of pairwise
inner products of the individually restarted trajectories, with each
forcing history shifted to the restart time. This retains all cross
terms across the restarted interval.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary real
weights, initial vectors and time-dependent forcing histories, and
two finite interval lengths. No symmetry, positivity, contraction,
or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_restart_interval_energy_gram_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n k : ℕ) :
    finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam
            (fun j => ∑ p : Fin ι, w p * a p j)
            (fun t j => ∑ p : Fin ι, w p * f p t j) (n + k) i) =
      ∑ p : Fin ι, ∑ q : Fin ι,
        w p * w q *
          (∑ i : Fin m,
            finiteCoupledConnectionForcedTrajectory A lam
              (finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n)
              (fun t => f p (n + t)) k i *
            finiteCoupledConnectionForcedTrajectory A lam
              (finiteCoupledConnectionForcedTrajectory A lam (a q)
                (fun t => f q t) n)
              (fun t => f q (n + t)) k i) := by
  rw [finiteCoupledConnectionForcedTrajectory_weighted_finite_sum_restart_interval]
  rw [← finiteCoupledConnectionForcedTrajectory_weighted_finite_sum]
  exact finiteCoupledConnectionForcedTrajectory_weighted_ensemble_energy_gram_identity
    A lam w
    (fun p =>
      finiteCoupledConnectionForcedTrajectory A lam (a p)
        (fun t => f p t) n)
    (fun p t => f p (n + t)) k


/--
Exact cross-Gram expansion for two independently weighted finite
ensembles of coupled forced trajectories after a common restart time.
The inner product of the two aggregate restarted states is the double
sum of all pairwise cross-inner-products, weighted by the product of
the two ensembles' independent weights. The ensembles may have
different finite index types, initial states, weights, and forcing
histories.

**Assumptions:** a finite real coordinate space and two finite
ensembles, an arbitrary real coupling matrix and feedback gain,
arbitrary real weights, initial vectors and time-dependent forcing
histories for each ensemble, and two finite interval lengths. No
symmetry, positivity, contraction, or boundedness assumption is
required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_restart_interval_cross_gram_identity
    {m ι κ : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (u : Fin ι → ℝ) (v : Fin κ → ℝ)
    (a : Fin ι → Fin m → ℝ) (b : Fin κ → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ)
    (g : Fin κ → ℕ → Fin m → ℝ) (n k : ℕ) :
    (∑ i : Fin m,
      finiteCoupledConnectionForcedTrajectory A lam
        (fun j => ∑ p : Fin ι, u p * a p j)
        (fun t j => ∑ p : Fin ι, u p * f p t j) (n + k) i *
      finiteCoupledConnectionForcedTrajectory A lam
        (fun j => ∑ q : Fin κ, v q * b q j)
        (fun t j => ∑ q : Fin κ, v q * g q t j) (n + k) i) =
    ∑ p : Fin ι, ∑ q : Fin κ,
      u p * v q *
        (∑ i : Fin m,
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n)
            (fun t => f p (n + t)) k i *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n)
            (fun t => g q (n + t)) k i) := by
  rw [finiteCoupledConnectionForcedTrajectory_weighted_finite_sum_restart_interval,
    finiteCoupledConnectionForcedTrajectory_weighted_finite_sum_restart_interval]
  calc
    (∑ i : Fin m,
        (∑ p : Fin ι, u p *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n)
            (fun t => f p (n + t)) k i) *
        (∑ q : Fin κ, v q *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n)
            (fun t => g q (n + t)) k i)) =
      ∑ i : Fin m, ∑ p : Fin ι, ∑ q : Fin κ,
        (u p *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n)
            (fun t => f p (n + t)) k i) *
        (v q *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n)
            (fun t => g q (n + t)) k i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
    _ = ∑ p : Fin ι, ∑ q : Fin κ, ∑ i : Fin m,
        (u p *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n)
            (fun t => f p (n + t)) k i) *
        (v q *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n)
            (fun t => g q (n + t)) k i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
    _ = ∑ p : Fin ι, ∑ q : Fin κ,
        u p * v q *
          (∑ i : Fin m,
            finiteCoupledConnectionForcedTrajectory A lam
              (finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n)
              (fun t => f p (n + t)) k i *
            finiteCoupledConnectionForcedTrajectory A lam
              (finiteCoupledConnectionForcedTrajectory A lam (b q)
                (fun t => g q t) n)
              (fun t => g q (n + t)) k i) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        calc
          (∑ i : Fin m,
              (u p *
                finiteCoupledConnectionForcedTrajectory A lam
                  (finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun t => f p t) n)
                  (fun t => f p (n + t)) k i) *
              (v q *
                finiteCoupledConnectionForcedTrajectory A lam
                  (finiteCoupledConnectionForcedTrajectory A lam (b q)
                    (fun t => g q t) n)
                  (fun t => g q (n + t)) k i)) =
              ∑ i : Fin m,
                (u p * v q) *
                  (finiteCoupledConnectionForcedTrajectory A lam
                    (finiteCoupledConnectionForcedTrajectory A lam (a p)
                      (fun t => f p t) n)
                    (fun t => f p (n + t)) k i *
                  finiteCoupledConnectionForcedTrajectory A lam
                    (finiteCoupledConnectionForcedTrajectory A lam (b q)
                      (fun t => g q t) n)
                    (fun t => g q (n + t)) k i) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = u p * v q *
              (∑ i : Fin m,
                finiteCoupledConnectionForcedTrajectory A lam
                  (finiteCoupledConnectionForcedTrajectory A lam (a p)
                    (fun t => f p t) n)
                  (fun t => f p (n + t)) k i *
                finiteCoupledConnectionForcedTrajectory A lam
                  (finiteCoupledConnectionForcedTrajectory A lam (b q)
                    (fun t => g q t) n)
                  (fun t => g q (n + t)) k i) := by
                rw [Finset.mul_sum]


/--
Cross-Gram identity for two independently restarted weighted ensembles
whose restart times may differ. The ensembles are compared at a common
terminal horizon, but each ensemble may be decomposed at its own
intermediate time; every pairwise cross-inner-product then uses the
corresponding independently shifted forcing histories.

**Assumptions:** a finite real coordinate space and two finite
ensembles, an arbitrary real coupling matrix and feedback gain,
independent arbitrary real weights, initial vectors and time-dependent
forcing histories, a common finite terminal horizon, and two restart
decompositions of that horizon. No symmetry, positivity, contraction,
or boundedness assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_independent_restart_cross_gram_identity
    {m ι κ : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (u : Fin ι → ℝ) (v : Fin κ → ℝ)
    (a : Fin ι → Fin m → ℝ) (b : Fin κ → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ)
    (g : Fin κ → ℕ → Fin m → ℝ)
    (N n₁ k₁ n₂ k₂ : ℕ)
    (h₁ : n₁ + k₁ = N) (h₂ : n₂ + k₂ = N) :
    (∑ i : Fin m,
      finiteCoupledConnectionForcedTrajectory A lam
        (fun j => ∑ p : Fin ι, u p * a p j)
        (fun t j => ∑ p : Fin ι, u p * f p t j) N i *
      finiteCoupledConnectionForcedTrajectory A lam
        (fun j => ∑ q : Fin κ, v q * b q j)
        (fun t j => ∑ q : Fin κ, v q * g q t j) N i) =
    ∑ p : Fin ι, ∑ q : Fin κ,
      u p * v q *
        (∑ i : Fin m,
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n₁)
            (fun t => f p (n₁ + t)) k₁ i *
          finiteCoupledConnectionForcedTrajectory A lam
            (finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n₂)
            (fun t => g q (n₂ + t)) k₂ i) := by
  have hcross :=
    finiteCoupledConnectionForcedTrajectory_weighted_ensemble_restart_interval_cross_gram_identity
      A lam u v a b f g 0 N
  have hleft : ∀ p : Fin ι,
      finiteCoupledConnectionForcedTrajectory A lam (a p)
        (fun t => f p t) N =
      finiteCoupledConnectionForcedTrajectory A lam
        (finiteCoupledConnectionForcedTrajectory A lam (a p)
          (fun t => f p t) n₁)
        (fun t => f p (n₁ + t)) k₁ := by
    intro p
    simpa [h₁] using
      (finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing
        A lam (a p) (fun t => f p t) n₁ k₁)
  have hright : ∀ q : Fin κ,
      finiteCoupledConnectionForcedTrajectory A lam (b q)
        (fun t => g q t) N =
      finiteCoupledConnectionForcedTrajectory A lam
        (finiteCoupledConnectionForcedTrajectory A lam (b q)
          (fun t => g q t) n₂)
        (fun t => g q (n₂ + t)) k₂ := by
    intro q
    simpa [h₂] using
      (finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing
        A lam (b q) (fun t => g q t) n₂ k₂)
  simp only [finiteCoupledConnectionForcedTrajectory, Nat.zero_add] at hcross
  simp only [hleft, hright] at hcross
  exact hcross


/-- Affine-shift covariance for a finite coupled connection recurrence
with time-dependent forcing. Translating every state by a fixed vector
e preserves the recurrence exactly when the added constant forcing c
balances the defect e - A e.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix, feedback gain, initial vector and time-dependent
forcing, together with fixed vectors e and c satisfying
A e + lam * c = e coordinatewise. No symmetry, positivity,
contraction, or boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_affine_shift_covariant
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a₀ e c : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (hbalance : ∀ i,
      (∑ j : Fin m, A i j * e j) + lam * c i = e i)
    (n : ℕ) :
    finiteCoupledConnectionForcedTrajectory A lam
        (fun i => a₀ i + e i)
        (fun k i => f k i + c i) n =
      fun i =>
        finiteCoupledConnectionForcedTrajectory A lam a₀ f n i + e i := by
  induction n with
  | zero =>
      funext i
      simp [finiteCoupledConnectionForcedTrajectory]
  | succ n ih =>
      funext i
      simp only [finiteCoupledConnectionForcedTrajectory,
        finiteCoupledConnectionForcedStep]
      rw [ih]
      simp only [mul_add, Finset.sum_add_distrib]
      linear_combination hbalance i


/-- Necessary and sufficient balance criterion for affine-shift
covariance of a finite coupled forced recurrence. For fixed initial
state and forcing history, translating the initial state by e and
every forcing value by c translates the trajectory by e at every
discrete time exactly when A e + lam * c = e coordinatewise.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix, feedback gain, initial vector, forcing history, and
translation vectors. No symmetry, positivity, contraction, or
boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_affine_shift_iff_balance
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a₀ e c : Fin m → ℝ) (f : ℕ → Fin m → ℝ) :
    (∀ n,
      finiteCoupledConnectionForcedTrajectory A lam
        (fun i => a₀ i + e i)
        (fun k i => f k i + c i) n =
      fun i =>
        finiteCoupledConnectionForcedTrajectory A lam a₀ f n i + e i) ↔
      ∀ i, (∑ j : Fin m, A i j * e j) + lam * c i = e i := by
  constructor
  · intro h i
    have hstep := congrFun (h 1) i
    simp only [finiteCoupledConnectionForcedTrajectory,
      finiteCoupledConnectionForcedStep,
      finiteCoupledConnectionLinearStep] at hstep
    simp only [mul_add, Finset.sum_add_distrib] at hstep
    linear_combination hstep
  · intro h n
    exact finiteCoupledConnectionForcedTrajectory_affine_shift_covariant
      A lam a₀ e c f h n



/-- Time-dependent affine-shift covariance criterion for a finite
coupled forced recurrence. The translation may vary at every step:
the shifted trajectory follows the original trajectory plus e n at
all times exactly when each update satisfies A (e n) + lam * (c n)
= e (n+1).

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, an arbitrary initial vector and
time-dependent forcing, and arbitrary time-dependent translation and
forcing-correction vectors. No symmetry, positivity, contraction, or
boundedness assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_time_varying_affine_shift_iff_balance
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ) (f : ℕ → Fin m → ℝ)
    (e c : ℕ → Fin m → ℝ) :
    (∀ n,
      finiteCoupledConnectionForcedTrajectory A lam
        (fun i => a₀ i + e 0 i)
        (fun k i => f k i + c k i) n =
      fun i =>
        finiteCoupledConnectionForcedTrajectory A lam a₀ f n i +
          e n i) ↔
    ∀ n i, (∑ j : Fin m, A i j * e n j) + lam * c n i =
      e (n + 1) i := by
  constructor
  · intro h n i
    have hnext := congrFun (h (n + 1)) i
    have hcurr := h n
    simp only [finiteCoupledConnectionForcedTrajectory] at hnext
    rw [hcurr] at hnext
    simp only [finiteCoupledConnectionForcedStep,
      mul_add, Finset.sum_add_distrib] at hnext
    linear_combination hnext
  · intro h n
    induction n with
    | zero =>
        funext i
        simp [finiteCoupledConnectionForcedTrajectory]
    | succ n ih =>
        funext i
        simp only [finiteCoupledConnectionForcedTrajectory,
          finiteCoupledConnectionForcedStep]
        rw [ih]
        simp only [mul_add, Finset.sum_add_distrib]
        linear_combination h n i




/-- Exact equilibrium criterion for a finite coupled recurrence with
constant forcing. The trajectory remains at a prescribed state at
every discrete time if and only if the coupling matrix applied to
that state plus the scaled constant forcing reproduces the state.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix, feedback gain, equilibrium candidate and constant
forcing vector. No symmetry, positivity, contraction, or boundedness
assumption is required. -/
theorem finiteCoupledConnectionForcedTrajectory_constant_iff_equilibrium_balance
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (e c : Fin m → ℝ) :
    (∀ n,
      finiteCoupledConnectionForcedTrajectory A lam e
        (fun _ => c) n = e) ↔
      ∀ i, (∑ j : Fin m, A i j * e j) + lam * c i = e i := by
  constructor
  · intro h i
    have hstep := congrFun (h 1) i
    simpa [finiteCoupledConnectionForcedTrajectory,
      finiteCoupledConnectionForcedStep,
      finiteCoupledConnectionLinearStep] using hstep
  · intro h n
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        funext i
        simp only [finiteCoupledConnectionForcedTrajectory,
          finiteCoupledConnectionForcedStep]
        rw [ih]
        exact h i


/--
Finite-dimensional energy estimate for the response to a bounded
forcing perturbation under strict modewise contraction. The coordinate
geometric-memory estimate combines into a global sum-of-squares bound,
with the number of active coordinates appearing explicitly.

**Assumptions:** a finite real coordinate space, a common contraction
factor q with 0 ≤ q < 1 bounding every modewise damping magnitude,
a common arbitrary initial vector, nonnegative D, and a uniform
coordinatewise bound D on the difference of the two forcing histories.
-/
theorem finiteVectorConnectionTrajectory_forcing_difference_energy_geometric_bound
    {m : ℕ} (r : Fin m → ℝ) (lam q D : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ i, |r i| ≤ q)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D)
    (hD_nonneg : 0 ≤ D) :
    ∀ n,
      finiteConnectionEnergy
        (fun i => finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
          finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ≤
      (m : ℝ) *
        (|lam| * D * finiteConnectionMemoryFactor q n) ^ 2 := by
  intro n
  have hmem : 0 ≤ finiteConnectionMemoryFactor q n := by
    induction n with
    | zero =>
        simp [finiteConnectionMemoryFactor]
    | succ n ih =>
        simp [finiteConnectionMemoryFactor]
        positivity
  let B : ℝ := |lam| * D * finiteConnectionMemoryFactor q n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcoord : ∀ i,
      |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i| ≤ B := by
    intro i
    exact finiteVectorConnectionTrajectory_forcing_difference_geometric_bound
      r lam q D a₀ j₁ j₂ hq0 hq1 hr hD hD_nonneg n i
  unfold finiteConnectionEnergy
  calc
    (∑ i : Fin m,
        (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
          finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ^ 2) ≤
        ∑ i : Fin m, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hbound := hcoord i
      have hproduct :
          0 ≤ (B -
              |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
                finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) *
            (B +
              |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
                finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) :=
        mul_nonneg (sub_nonneg.mpr hbound)
          (add_nonneg hB (abs_nonneg _))
      nlinarith [sq_abs
        (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
          finiteVectorConnectionTrajectory r lam a₀ j₂ n i), hproduct]
    _ = (m : ℝ) *
        (|lam| * D * finiteConnectionMemoryFactor q n) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, B]


/--
Joint finite-time stability estimate for a genuinely coupled forced
connection recurrence. It separates the propagated initial-state
discrepancy from the accumulated forcing discrepancy, with the latter
controlled by the finite geometric-memory factor.

**Assumptions:** a finite real coordinate space, nonnegative row-sum
contraction factor r, absolute row sums of the coupling matrix bounded
by r, initial states differing coordinatewise by at most M, and
forcing histories differing coordinatewise by at most D, where
M,D ≥ 0. No symmetry or positivity of the coupling entries is needed.
-/
theorem finiteCoupledConnectionForcedTrajectory_joint_initial_forcing_perturbation_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r lam M D : ℝ)
    (hr0 : 0 ≤ r)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (a b : Fin m → ℝ)
    (f g : ℕ → Fin m → ℝ)
    (hinit : ∀ i, |a i - b i| ≤ M)
    (hforce : ∀ k i, |f k i - g k i| ≤ D) :
    ∀ n i,
      |finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b g n i| ≤
      r ^ n * M +
        |lam| * D * finiteConnectionMemoryFactor r n := by
  intro n i
  have hinitial :=
    finiteCoupledConnectionForcedTrajectory_initial_difference_bound
      A r lam M hr0 hrow hM a b f hinit n i
  have hforcing :=
    finiteCoupledConnectionForcedTrajectory_finite_time_bound
      A r lam 0 D hr0 hrow (le_rfl) hD
      (fun _ => 0) (fun k j => f k j - g k j)
      (by intro j; simp)
      (by intro k j; exact hforce k j) n i
  have hsuper :=
    finiteCoupledConnectionForcedTrajectory_superposition
      A lam b (fun _ => 0) g
      (fun k j => f k j - g k j) n
  have hfg :
      (fun k j => g k j + (f k j - g k j)) = f := by
    funext k j
    ring
  have hsplit :
      finiteCoupledConnectionForcedTrajectory A lam b f n i =
        finiteCoupledConnectionForcedTrajectory A lam b g n i +
          finiteCoupledConnectionForcedTrajectory A lam
            (fun _ => 0) (fun k j => f k j - g k j) n i := by
    have hcoord := congrFun hsuper i
    simpa [hfg] using hcoord
  have hdecomp :
      finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b g n i =
      (finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b f n i) +
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i := by
    rw [hsplit]
    ring
  rw [hdecomp]
  calc
    |(finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b f n i) +
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i| ≤
      |finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b f n i| +
        |finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i| := abs_add _ _
    _ ≤ r ^ n * M +
        (r ^ n * 0 +
          |lam| * D * finiteConnectionMemoryFactor r n) :=
      add_le_add hinitial hforcing
    _ = r ^ n * M +
        |lam| * D * finiteConnectionMemoryFactor r n := by ring


/--
Finite-dimensional squared-energy estimate for simultaneous initial-state
and forcing perturbations in a genuinely coupled connection recurrence.
The coordinatewise contraction estimate is aggregated into a global
sum-of-squares bound with the finite dimension appearing explicitly.

**Assumptions:** a finite real coordinate space, a nonnegative row-sum
contraction factor r bounding every absolute row sum of the coupling
matrix, nonnegative initial and forcing discrepancy bounds M and D,
and the corresponding coordinatewise initial-state and uniform
forcing-history bounds. No symmetry or positivity of the coupling
entries is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_joint_perturbation_energy_bound
    {m : ℕ} (A : Fin m → Fin m → ℝ) (r lam M D : ℝ)
    (hr0 : 0 ≤ r)
    (hrow : ∀ i, (∑ j : Fin m, |A i j|) ≤ r)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (a b : Fin m → ℝ)
    (f g : ℕ → Fin m → ℝ)
    (hinit : ∀ i, |a i - b i| ≤ M)
    (hforce : ∀ k i, |f k i - g k i| ≤ D) :
    ∀ n,
      finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam a f n i -
            finiteCoupledConnectionForcedTrajectory A lam b g n i) ≤
      (m : ℝ) *
        (r ^ n * M +
          |lam| * D * finiteConnectionMemoryFactor r n) ^ 2 := by
  intro n
  have hmem : 0 ≤ finiteConnectionMemoryFactor r n := by
    induction n with
    | zero =>
        simp [finiteConnectionMemoryFactor]
    | succ n ih =>
        simp [finiteConnectionMemoryFactor]
        positivity
  let B : ℝ :=
    r ^ n * M + |lam| * D * finiteConnectionMemoryFactor r n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcoord : ∀ i,
      |finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b g n i| ≤ B := by
    intro i
    simpa [B] using
      finiteCoupledConnectionForcedTrajectory_joint_initial_forcing_perturbation_bound
        A r lam M D hr0 hrow hM hD a b f g hinit hforce n i
  unfold finiteConnectionEnergy
  calc
    (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b g n i) ^ 2) ≤
        ∑ i : Fin m, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hbound := hcoord i
      have hproduct :
          0 ≤
            (B -
                |finiteCoupledConnectionForcedTrajectory A lam a f n i -
                  finiteCoupledConnectionForcedTrajectory A lam b g n i|) *
              (B +
                |finiteCoupledConnectionForcedTrajectory A lam a f n i -
                  finiteCoupledConnectionForcedTrajectory A lam b g n i|) :=
        mul_nonneg (sub_nonneg.mpr hbound)
          (add_nonneg hB (abs_nonneg _))
      nlinarith [sq_abs
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b g n i), hproduct]
    _ = (m : ℝ) *
        (r ^ n * M +
          |lam| * D * finiteConnectionMemoryFactor r n) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, B]



/--
Exact finite-dimensional energy decomposition for simultaneous
initial-state and forcing perturbations in a coupled forced
connection recurrence. The total squared discrepancy splits into
the propagated initial-state discrepancy, the zero-initial-state
forcing response, and an explicit cross-interference term. Thus the
two perturbation channels need not be orthogonal; their interaction
is retained exactly.

**Assumptions:** a finite real coordinate space, an arbitrary real
coupling matrix and feedback gain, two arbitrary initial vectors,
two arbitrary time-dependent forcing histories, and a finite
observation horizon. No symmetry, positivity, contraction, or
boundedness assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_joint_perturbation_energy_interference_identity
    {m : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (f g : ℕ → Fin m → ℝ) (n : ℕ) :
    finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam a f n i -
            finiteCoupledConnectionForcedTrajectory A lam b g n i) =
      finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam a f n i -
            finiteCoupledConnectionForcedTrajectory A lam b f n i) +
      finiteConnectionEnergy
        (fun i =>
          finiteCoupledConnectionForcedTrajectory A lam
            (fun _ => 0) (fun k j => f k j - g k j) n i) +
      (∑ i : Fin m, 2 *
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i) *
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i) := by
  have hfg : (fun k j => g k j + (f k j - g k j)) = f := by
    funext k j
    ring
  have hsuper :=
    finiteCoupledConnectionForcedTrajectory_superposition
      A lam b (fun _ => 0) g (fun k j => f k j - g k j) n
  have hsplit (i : Fin m) :
      finiteCoupledConnectionForcedTrajectory A lam b f n i =
        finiteCoupledConnectionForcedTrajectory A lam b g n i +
          finiteCoupledConnectionForcedTrajectory A lam
            (fun _ => 0) (fun k j => f k j - g k j) n i := by
    have hcoord := congrFun hsuper i
    simpa [hfg] using hcoord
  have hdecomp (i : Fin m) :
      finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b g n i =
      (finiteCoupledConnectionForcedTrajectory A lam a f n i -
        finiteCoupledConnectionForcedTrajectory A lam b f n i) +
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i := by
    rw [hsplit i]
    ring
  unfold finiteConnectionEnergy
  calc
    (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b g n i) ^ 2) =
      ∑ i : Fin m,
        ((finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i) ^ 2 +
        (finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i) ^ 2 +
        2 *
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i) *
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hdecomp i]
      ring
    _ =
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i) ^ 2) +
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i) ^ 2) +
      (∑ i : Fin m, 2 *
        (finiteCoupledConnectionForcedTrajectory A lam a f n i -
          finiteCoupledConnectionForcedTrajectory A lam b f n i) *
        finiteCoupledConnectionForcedTrajectory A lam
          (fun _ => 0) (fun k j => f k j - g k j) n i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]


/--
Mode-dependent finite-time energy stability for diagonal vector
connections. Each coordinate may have its own strict contraction
factor and its own forcing-discrepancy bound; the resulting global
energy estimate is the exact sum of the corresponding squared
geometric-memory budgets, without replacing them by a common worst-case
constant.

**Assumptions:** a finite real coordinate space; coordinatewise
bounds 0 ≤ q i < 1 on the damping magnitudes |r i|; nonnegative
coordinatewise forcing bounds D i; a common initial vector; and
uniform-in-time forcing discrepancy bounded by D i in coordinate i.
-/
theorem finiteVectorConnectionTrajectory_coordinatewise_geometric_energy_bound
    {m : ℕ} (r q D : Fin m → ℝ) (lam : ℝ)
    (a₀ : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1)
    (hr : ∀ i, |r i| ≤ q i)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D i)
    (hD_nonneg : ∀ i, 0 ≤ D i) :
    ∀ n,
      finiteConnectionEnergy
        (fun i => finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
          finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ≤
      ∑ i : Fin m,
        (|lam| * D i * finiteConnectionMemoryFactor (q i) n) ^ 2 := by
  have hcoord : ∀ n i,
      |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
        finiteVectorConnectionTrajectory r lam a₀ j₂ n i| ≤
        |lam| * D i * finiteConnectionMemoryFactor (q i) n := by
    intro n
    induction n with
    | zero =>
        intro i
        simp [finiteVectorConnectionTrajectory_zero,
          finiteConnectionMemoryFactor]
    | succ n ih =>
        intro i
        rw [finiteVectorConnectionTrajectory_step,
          finiteVectorConnectionTrajectory_step]
        let diff :=
          finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i
        have hfirst : |r i * diff| ≤
            q i * (|lam| * D i * finiteConnectionMemoryFactor (q i) n) := by
          rw [abs_mul]
          calc
            |r i| * |diff| ≤ q i * |diff| :=
              mul_le_mul_of_nonneg_right (hr i) (abs_nonneg diff)
            _ ≤ q i *
                (|lam| * D i * finiteConnectionMemoryFactor (q i) n) :=
              mul_le_mul_of_nonneg_left (ih i) (hq0 i)
        have hsecond : |lam * (j₁ n i - j₂ n i)| ≤
            |lam| * D i := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hD n i) (abs_nonneg lam)
        have hregroup :
            (r i * finiteVectorConnectionTrajectory r lam a₀ j₁ n i +
                lam * j₁ n i) -
              (r i * finiteVectorConnectionTrajectory r lam a₀ j₂ n i +
                lam * j₂ n i) =
              r i * diff + lam * (j₁ n i - j₂ n i) := by
          dsimp [diff]
          ring
        rw [hregroup]
        calc
          |r i * diff + lam * (j₁ n i - j₂ n i)| ≤
              |r i * diff| + |lam * (j₁ n i - j₂ n i)| := abs_add _ _
          _ ≤ q i *
                (|lam| * D i * finiteConnectionMemoryFactor (q i) n) +
                |lam| * D i := add_le_add hfirst hsecond
          _ = |lam| * D i * finiteConnectionMemoryFactor (q i) (n + 1) := by
            rw [finiteConnectionMemoryFactor]
            ring
  intro n
  unfold finiteConnectionEnergy
  apply Finset.sum_le_sum
  intro i hi
  let B := |lam| * D i * finiteConnectionMemoryFactor (q i) n
  have hmem : ∀ k, 0 ≤ finiteConnectionMemoryFactor (q i) k := by
    intro k
    induction k with
    | zero => simp [finiteConnectionMemoryFactor]
    | succ k ih =>
        rw [finiteConnectionMemoryFactor]
        exact add_nonneg zero_le_one (mul_nonneg (hq0 i) ih)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (abs_nonneg lam) (hD_nonneg i)) (hmem n)
  have hbound := hcoord n i
  have hproduct :
      0 ≤ (B -
          |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) *
        (B +
          |finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
            finiteVectorConnectionTrajectory r lam a₀ j₂ n i|) :=
    mul_nonneg (sub_nonneg.mpr (by simpa [B] using hbound))
      (add_nonneg hB (abs_nonneg _))
  show (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
      finiteVectorConnectionTrajectory r lam a₀ j₂ n i) ^ 2 ≤ B ^ 2
  nlinarith [sq_abs
    (finiteVectorConnectionTrajectory r lam a₀ j₁ n i -
      finiteVectorConnectionTrajectory r lam a₀ j₂ n i), hproduct,
    sq_nonneg B]



/--
Restarted finite-horizon energy stability for simultaneous
coordinatewise state and time-varying forcing perturbations. The
estimate starts at any intermediate time: the state discrepancy at
that time is propagated by the exact remaining damping powers, while
only forcing discrepancies from the subsequent interval enter the
finite convolution budget.

**Assumptions:** a finite real coordinate type, arbitrary real
modewise damping factors and feedback gain, coordinatewise bounds on
the state discrepancy at the restart time, and nonnegative
time- and coordinate-dependent bounds on all subsequent forcing
discrepancies. No contraction or uniform-in-time bound is required.
-/
theorem finiteVectorConnectionTrajectory_interval_joint_perturbation_energy_bound
    {m : ℕ} (r : Fin m → ℝ) (D : ℕ → Fin m → ℝ) (lam : ℝ)
    (a b : Fin m → ℝ)
    (j₁ j₂ : ℕ → Fin m → ℝ)
    (start : ℕ) (H : Fin m → ℝ)
    (hH : ∀ i,
      |finiteVectorConnectionTrajectory r lam a j₁ start i -
        finiteVectorConnectionTrajectory r lam b j₂ start i| ≤ H i)
    (hD : ∀ k i, |j₁ k i - j₂ k i| ≤ D k i)
    (hH_nonneg : ∀ i, 0 ≤ H i)
    (hD_nonneg : ∀ k i, 0 ≤ D k i) :
    ∀ n,
      finiteConnectionEnergy
        (fun i =>
          finiteVectorConnectionTrajectory r lam a j₁ (start + n) i -
            finiteVectorConnectionTrajectory r lam b j₂ (start + n) i) ≤
      ∑ i : Fin m,
        (|r i| ^ n * H i +
          |lam| * (∑ k ∈ Finset.range n,
            |r i| ^ (n - 1 - k) * D (start + k) i)) ^ 2 := by
  have hshift₁ : ∀ k i,
      finiteVectorConnectionTrajectory r lam a j₁ (start + k) i =
        finiteVectorConnectionTrajectory r lam
          (finiteVectorConnectionTrajectory r lam a j₁ start)
          (fun t => j₁ (start + t)) k i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp [finiteVectorConnectionTrajectory_zero]
    | succ k ih =>
        intro i
        rw [Nat.add_succ, finiteVectorConnectionTrajectory_step,
          finiteVectorConnectionTrajectory_step, ih]
  have hshift₂ : ∀ k i,
      finiteVectorConnectionTrajectory r lam b j₂ (start + k) i =
        finiteVectorConnectionTrajectory r lam
          (finiteVectorConnectionTrajectory r lam b j₂ start)
          (fun t => j₂ (start + t)) k i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp [finiteVectorConnectionTrajectory_zero]
    | succ k ih =>
        intro i
        rw [Nat.add_succ, finiteVectorConnectionTrajectory_step,
          finiteVectorConnectionTrajectory_step, ih]
  intro n
  have hbound :=
    finiteVectorConnectionTrajectory_coordinatewise_time_varying_joint_perturbation_energy_bound
      r H (fun k i => D (start + k) i) lam
      (finiteVectorConnectionTrajectory r lam a j₁ start)
      (finiteVectorConnectionTrajectory r lam b j₂ start)
      (fun t i => j₁ (start + t) i)
      (fun t i => j₂ (start + t) i)
      (hH) (fun k i => hD (start + k) i) hH_nonneg
      (fun k i => hD_nonneg (start + k) i) n
  simpa only [hshift₁, hshift₂] using hbound


/--
Exact centered-energy decomposition for a finite weighted ensemble of
coupled forced connection trajectories. If the total ensemble weight is
nonzero, the weighted sum of squared distances from the normalized
ensemble barycenter equals the weighted sum of individual squared
energies minus the squared energy of the aggregate divided by the total
weight. The identity retains signed weights and does not require
positivity, symmetry, contraction, or boundedness.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary real
ensemble weights, initial vectors and time-dependent forcing histories,
a finite horizon, and nonzero total ensemble weight.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_energy_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι,
      w p *
        finiteConnectionEnergy
          (fun i => finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) n i -
            (∑ q : Fin ι, w q *
              finiteCoupledConnectionForcedTrajectory A lam
                (a q) (fun t => f q t) n i) /
              (∑ q : Fin ι, w q))) =
      (∑ p : Fin ι,
        w p * finiteConnectionEnergy
          (finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) n)) -
        finiteConnectionEnergy
          (fun i => ∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n i) /
          (∑ p : Fin ι, w p) := by
  let W : ℝ := ∑ p : Fin ι, w p
  let X : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam (a p)
      (fun t => f p t) n i
  let S : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * X p i
  have hW' : W ≠ 0 := hW
  have hmean (i : Fin m) : (∑ p : Fin ι, w p * X p i) =
      W * (S i / W) := by
    dsimp [W, S]
    field_simp [hW']
  have hcoord (i : Fin m) :
      (∑ p : Fin ι, w p * (X p i - S i / W) ^ 2) =
        (∑ p : Fin ι, w p * (X p i) ^ 2) -
          W * (S i / W) ^ 2 := by
    have hsum1 :
        (∑ p : Fin ι,
          (w p * (X p i) ^ 2 -
            (2 * (S i / W)) * (w p * X p i) +
            w p * (S i / W) ^ 2)) =
          (∑ p : Fin ι, w p * (X p i) ^ 2) -
            (2 * (S i / W)) * (∑ p : Fin ι, w p * X p i) +
            (S i / W) ^ 2 * W := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    calc
      (∑ p : Fin ι, w p * (X p i - S i / W) ^ 2) =
          ∑ p : Fin ι,
            (w p * (X p i) ^ 2 -
              (2 * (S i / W)) * (w p * X p i) +
              w p * (S i / W) ^ 2) := by
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ = (∑ p : Fin ι, w p * (X p i) ^ 2) -
            (2 * (S i / W)) * (∑ p : Fin ι, w p * X p i) +
            (S i / W) ^ 2 * W := hsum1
      _ = (∑ p : Fin ι, w p * (X p i) ^ 2) -
            W * (S i / W) ^ 2 := by
        rw [hmean i]
        ring
  unfold finiteConnectionEnergy
  dsimp [W, X, S]
  calc
    (∑ p : Fin ι,
        w p * ∑ i : Fin m,
          (finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i -
            (∑ q : Fin ι, w q *
              finiteCoupledConnectionForcedTrajectory A lam (a q)
                (fun t => f q t) n i) /
              (∑ q : Fin ι, w q)) ^ 2) =
        (∑ i : Fin m, ∑ p : Fin ι,
          w p *
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n i -
              (∑ q : Fin ι, w q *
                finiteCoupledConnectionForcedTrajectory A lam (a q)
                  (fun t => f q t) n i) /
                (∑ q : Fin ι, w q)) ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ =
        ∑ i : Fin m,
          ((∑ p : Fin ι,
              w p * (finiteCoupledConnectionForcedTrajectory A lam
                (a p) (fun t => f p t) n i) ^ 2) -
            (∑ p : Fin ι, w p) *
              ((∑ p : Fin ι, w p *
                finiteCoupledConnectionForcedTrajectory A lam
                  (a p) (fun t => f p t) n i) /
                (∑ p : Fin ι, w p)) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          simpa [W, X, S] using hcoord i
    _ = (∑ p : Fin ι,
          w p * (∑ i : Fin m,
            (finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n i) ^ 2)) -
        (∑ i : Fin m,
          (∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n i) ^ 2) /
          (∑ p : Fin ι, w p) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          congr 1
          · apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
          · rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i hi
            field_simp [hW]
            ring
    _ = (∑ p : Fin ι,
          w p * finiteConnectionEnergy
            (finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n)) -
        finiteConnectionEnergy
          (fun i => ∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n i) /
          (∑ p : Fin ι, w p) := by
          rfl



/--
Pairwise-distance representation of the centered energy of a finite
weighted ensemble of forced connection trajectories. The total
weighted squared distance over all ordered pairs is exactly twice
the total ensemble weight times the centered energy about the
normalized barycenter. This identity retains signed weights and
therefore does not rely on a positivity or variance interpretation.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary real
ensemble weights with nonzero total weight, arbitrary initial states
and time-dependent forcing histories, and a finite horizon.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_pairwise_energy_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι, ∑ q : Fin ι,
      w p * w q *
        finiteConnectionEnergy
          (fun i =>
            finiteCoupledConnectionForcedTrajectory A lam
                (a p) (fun t => f p t) n i -
              finiteCoupledConnectionForcedTrajectory A lam
                (a q) (fun t => f q t) n i)) =
      2 * (∑ p : Fin ι, w p) *
        (∑ p : Fin ι,
          w p * finiteConnectionEnergy
            (fun i =>
              finiteCoupledConnectionForcedTrajectory A lam
                  (a p) (fun t => f p t) n i -
                (∑ q : Fin ι, w q *
                  finiteCoupledConnectionForcedTrajectory A lam
                    (a q) (fun t => f q t) n i) /
                  (∑ q : Fin ι, w q))) := by
  classical
  let X : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam
      (a p) (fun t => f p t) n i
  let W : ℝ := ∑ p : Fin ι, w p
  let S : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * X p i
  have hW' : W ≠ 0 := hW
  have hcoord (i : Fin m) :
      (∑ p : Fin ι, ∑ q : Fin ι,
        w p * w q * (X p i - X q i) ^ 2) =
      2 * W * (∑ p : Fin ι,
        w p * (X p i - S i / W) ^ 2) := by
    set T : ℝ := ∑ p : Fin ι, w p * X p i ^ 2 with hTdef
    have hinner : ∀ p : Fin ι,
        (∑ q : Fin ι, w p * w q * (X p i - X q i) ^ 2) =
          w p * (W * X p i ^ 2 - 2 * X p i * S i + T) := by
      intro p
      calc (∑ q : Fin ι, w p * w q * (X p i - X q i) ^ 2)
          = ∑ q : Fin ι, ((w p * X p i ^ 2) * w q
              - (2 * w p * X p i) * (w q * X q i)
              + w p * (w q * X q i ^ 2)) := by
            apply Finset.sum_congr rfl
            intro q _
            ring
        _ = (w p * X p i ^ 2) * W - (2 * w p * X p i) * S i
              + w p * T := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = w p * (W * X p i ^ 2 - 2 * X p i * S i + T) := by ring
    have hL : (∑ p : Fin ι, ∑ q : Fin ι,
          w p * w q * (X p i - X q i) ^ 2) =
        2 * W * T - 2 * S i ^ 2 := by
      calc (∑ p : Fin ι, ∑ q : Fin ι,
            w p * w q * (X p i - X q i) ^ 2)
          = ∑ p : Fin ι, (W * (w p * X p i ^ 2)
              - (2 * S i) * (w p * X p i) + T * w p) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [hinner p]
            ring
        _ = W * T - (2 * S i) * S i + T * W := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * W * T - 2 * S i ^ 2 := by ring
    have hR : (∑ p : Fin ι, w p * (X p i - S i / W) ^ 2) =
        T - S i ^ 2 / W := by
      calc (∑ p : Fin ι, w p * (X p i - S i / W) ^ 2)
          = ∑ p : Fin ι, (w p * X p i ^ 2
              - (2 * (S i / W)) * (w p * X p i)
              + (S i / W) ^ 2 * w p) := by
            apply Finset.sum_congr rfl
            intro p _
            ring
        _ = T - (2 * (S i / W)) * S i + (S i / W) ^ 2 * W := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
        _ = T - S i ^ 2 / W := by
            field_simp [hW']
            ring
    rw [hL, hR]
    field_simp [hW']
    ring
  calc (∑ p : Fin ι, ∑ q : Fin ι,
          w p * w q *
            finiteConnectionEnergy
              (fun i =>
                finiteCoupledConnectionForcedTrajectory A lam
                    (a p) (fun t => f p t) n i -
                  finiteCoupledConnectionForcedTrajectory A lam
                    (a q) (fun t => f q t) n i))
      = ∑ p : Fin ι, ∑ q : Fin ι, ∑ i : Fin m,
          w p * w q * (X p i - X q i) ^ 2 := by
        unfold finiteConnectionEnergy
        simp_rw [Finset.mul_sum]
        rfl
    _ = ∑ p : Fin ι, ∑ i : Fin m, ∑ q : Fin ι,
          w p * w q * (X p i - X q i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m, ∑ p : Fin ι, ∑ q : Fin ι,
          w p * w q * (X p i - X q i) ^ 2 := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m, 2 * W *
          (∑ p : Fin ι, w p * (X p i - S i / W) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord i
    _ = ∑ i : Fin m, ∑ p : Fin ι,
          2 * W * (w p * (X p i - S i / W) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = ∑ p : Fin ι, ∑ i : Fin m,
          2 * W * (w p * (X p i - S i / W) ^ 2) := by
        rw [Finset.sum_comm]
    _ = ∑ p : Fin ι, 2 * W *
          (w p * ∑ i : Fin m, (X p i - S i / W) ^ 2) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
    _ = 2 * W * (∑ p : Fin ι,
          w p * ∑ i : Fin m, (X p i - S i / W) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = 2 * (∑ p : Fin ι, w p) *
          (∑ p : Fin ι,
            w p * finiteConnectionEnergy
              (fun i =>
                finiteCoupledConnectionForcedTrajectory A lam
                    (a p) (fun t => f p t) n i -
                  (∑ q : Fin ι, w q *
                    finiteCoupledConnectionForcedTrajectory A lam
                      (a q) (fun t => f q t) n i) /
                    (∑ q : Fin ι, w q))) := by
        unfold finiteConnectionEnergy
        rfl

/--
A positively weighted finite ensemble has zero centered connection
energy exactly when every member trajectory at the chosen horizon
equals the normalized weighted barycenter coordinatewise. This is
the precise degeneracy criterion for the weighted ensemble variance.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, strictly
positive real ensemble weights with nonzero total weight, arbitrary
initial vectors and time-dependent forcing histories, and a finite
horizon. No symmetry, contraction, or boundedness assumption is
required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_energy_zero_iff_each_member_equals_weighted_barycenter
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0)
    (hw : ∀ p : Fin ι, 0 < w p) :
    (∑ p : Fin ι,
      w p *
        finiteConnectionEnergy
          (fun i => finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) n i -
            (∑ q : Fin ι, w q *
              finiteCoupledConnectionForcedTrajectory A lam
                (a q) (fun t => f q t) n i) /
              (∑ q : Fin ι, w q))) = 0 ↔
    ∀ p : Fin ι, ∀ i : Fin m,
      finiteCoupledConnectionForcedTrajectory A lam
        (a p) (fun t => f p t) n i =
        (∑ q : Fin ι, w q *
          finiteCoupledConnectionForcedTrajectory A lam
            (a q) (fun t => f q t) n i) /
          (∑ q : Fin ι, w q) := by
  let X : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam
      (a p) (fun t => f p t) n i
  let W : ℝ := ∑ p : Fin ι, w p
  let M : Fin m → ℝ := fun i =>
    (∑ q : Fin ι, w q * X q i) / W
  change (∑ p : Fin ι,
      w p * finiteConnectionEnergy (fun i => X p i - M i)) = 0 ↔
    ∀ p : Fin ι, ∀ i : Fin m, X p i = M i
  constructor
  · intro hzero p i
    have hterms :
        ∀ p : Fin ι,
          w p * finiteConnectionEnergy (fun i => X p i - M i) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p hp =>
          mul_nonneg (le_of_lt (hw p))
            (finiteConnectionEnergy_nonneg (fun i => X p i - M i)))).mp
          hzero
      intro p
      exact h p (Finset.mem_univ p)
    have henergy :
        finiteConnectionEnergy (fun i => X p i - M i) = 0 := by
      rcases mul_eq_zero.mp (hterms p) with hweight | henergy
      · exact False.elim ((ne_of_gt (hw p)) hweight)
      · exact henergy
    have hcoords :
        ∀ i : Fin m, (X p i - M i) ^ 2 = 0 := by
      unfold finiteConnectionEnergy at henergy
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => sq_nonneg (X p i - M i))).mp henergy
      intro i
      exact h i (Finset.mem_univ i)
    have hi := hcoords i
    nlinarith
  · intro hmean
    apply Finset.sum_eq_zero
    intro p hp
    rw [finiteConnectionEnergy]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i hi
    rw [hmean p i]
    simp


/--
Restart-interval centered-energy decomposition for a finite weighted
ensemble of coupled forced connection trajectories. At any intermediate
time, the centered energy over the subsequent interval is the weighted
sum of the individual restarted energies minus the energy of the
restarted weighted aggregate divided by the nonzero total weight. The
forcing histories are shifted separately for each ensemble member.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary signed
real weights with nonzero total weight, arbitrary initial vectors and
time-dependent forcing histories, and two finite interval lengths.
No positivity, symmetry, contraction, or boundedness assumption is
required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_energy_restart_interval_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a : Fin ι → Fin m → ℝ)
    (f : Fin ι → ℕ → Fin m → ℝ) (n k : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι,
      w p *
        finiteConnectionEnergy
          (fun i =>
            finiteCoupledConnectionForcedTrajectory A lam
                (a p) (fun t => f p t) (n + k) i -
              (∑ q : Fin ι, w q *
                finiteCoupledConnectionForcedTrajectory A lam
                  (a q) (fun t => f q t) (n + k) i) /
                (∑ q : Fin ι, w q))) =
      (∑ p : Fin ι,
        w p * finiteConnectionEnergy
          (finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n + k))) -
        finiteConnectionEnergy
          (finiteCoupledConnectionForcedTrajectory A lam
            (fun i => ∑ p : Fin ι, w p *
              finiteCoupledConnectionForcedTrajectory A lam
                (a p) (fun t => f p t) n i)
            (fun t i => ∑ p : Fin ι, w p * f p (n + t) i) k) /
          (∑ p : Fin ι, w p) := by
  have hcenter :=
    finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_energy_identity
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (a p) (fun t => f p t) n i)
      (fun p t i => f p (n + t) i) k hW
  have haggregate :=
    finiteCoupledConnectionForcedTrajectory_weighted_finite_sum
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (a p) (fun t => f p t) n i)
      (fun p t i => f p (n + t) i) k
  rw [haggregate]
  simpa only [finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing]
    using hcenter


/--
Weighted centered cross-inner-product decomposition for two finite
ensembles of coupled forced connection trajectories. The weighted
cross-inner product of the two ensembles after subtracting their
respective normalized barycenters equals the raw weighted cross
inner product minus the cross inner product of the two aggregate
states divided by the total weight.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary signed
real weights with nonzero total weight, two arbitrary families of
initial vectors and time-dependent forcing histories, and a finite
horizon. No positivity, symmetry, contraction, or boundedness
assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a b : Fin ι → Fin m → ℝ)
    (f g : Fin ι → ℕ → Fin m → ℝ) (n : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι, w p *
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) /
            (∑ q : Fin ι, w q)) *
        (finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n i) /
            (∑ q : Fin ι, w q)))) =
      (∑ p : Fin ι, w p *
        (∑ i : Fin m,
          finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i *
          finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i)) -
      (∑ i : Fin m,
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i) *
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i)) /
        (∑ p : Fin ι, w p) := by
  let W : ℝ := ∑ p : Fin ι, w p
  let X : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam (a p)
      (fun t => f p t) n i
  let Y : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam (b p)
      (fun t => g p t) n i
  let SX : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * X p i
  let SY : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * Y p i
  have hW' : W ≠ 0 := hW
  have hcoord (i : Fin m) :
      (∑ p : Fin ι, w p * (X p i - SX i / W) * (Y p i - SY i / W)) =
        (∑ p : Fin ι, w p * X p i * Y p i) -
          SX i * SY i / W := by
    have hsumX : (∑ p : Fin ι, w p * X p i) = SX i := by
      rfl
    have hsumY : (∑ p : Fin ι, w p * Y p i) = SY i := by
      rfl
    calc
      (∑ p : Fin ι, w p * (X p i - SX i / W) * (Y p i - SY i / W)) =
          ∑ p : Fin ι,
            (w p * X p i * Y p i -
              (SX i / W) * (w p * Y p i) -
              (SY i / W) * (w p * X p i) +
              w p * (SX i / W) * (SY i / W)) := by
            apply Finset.sum_congr rfl
            intro p hp
            ring
      _ = (∑ p : Fin ι, w p * X p i * Y p i) -
            (SX i / W) * (∑ p : Fin ι, w p * Y p i) -
            (SY i / W) * (∑ p : Fin ι, w p * X p i) +
            (SX i / W) * (SY i / W) * W := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_mul]
            dsimp [W]
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            ring
      _ = (∑ p : Fin ι, w p * X p i * Y p i) -
            SX i * SY i / W := by
            rw [hsumX, hsumY]
            field_simp [hW']
            ring
  calc
    (∑ p : Fin ι, w p *
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) /
            (∑ q : Fin ι, w q)) *
        (finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n i) /
            (∑ q : Fin ι, w q)))) =
        (∑ i : Fin m, ∑ p : Fin ι,
          w p *
            (finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n i -
              (∑ q : Fin ι, w q *
                finiteCoupledConnectionForcedTrajectory A lam (a q)
                  (fun t => f q t) n i) /
                (∑ q : Fin ι, w q)) *
            (finiteCoupledConnectionForcedTrajectory A lam (b p)
                (fun t => g p t) n i -
              (∑ q : Fin ι, w q *
                finiteCoupledConnectionForcedTrajectory A lam (b q)
                  (fun t => g q t) n i) /
                (∑ q : Fin ι, w q))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
    _ = ∑ i : Fin m,
          ((∑ p : Fin ι,
              w p *
                finiteCoupledConnectionForcedTrajectory A lam (a p)
                  (fun t => f p t) n i *
                finiteCoupledConnectionForcedTrajectory A lam (b p)
                  (fun t => g p t) n i) -
            (∑ p : Fin ι, w p *
              finiteCoupledConnectionForcedTrajectory A lam (a p)
                (fun t => f p t) n i) *
            (∑ p : Fin ι, w p *
              finiteCoupledConnectionForcedTrajectory A lam (b p)
                (fun t => g p t) n i) /
              (∑ p : Fin ι, w p)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hcoord i
    _ = (∑ p : Fin ι, w p *
          (∑ i : Fin m,
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i *
            finiteCoupledConnectionForcedTrajectory A lam (b p)
              (fun t => g p t) n i)) -
        (∑ i : Fin m,
          (∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i) *
          (∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam (b p)
              (fun t => g p t) n i)) /
          (∑ p : Fin ι, w p) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          congr 1
          · apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          · rw [Finset.sum_div]


/--
Restart-interval centered cross-inner-product decomposition for two
finite weighted ensembles of coupled forced connection trajectories.
After subtracting each ensemble's normalized barycenter, their
weighted cross inner product over the later interval equals the
individual cross-inner-product sum minus the cross inner product of
the two restarted weighted aggregate trajectories divided by the
total ensemble weight.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary signed
real weights with nonzero total weight, two families of initial
vectors and time-dependent forcing histories, and two finite interval
lengths. No positivity, symmetry, contraction, or boundedness
assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_restart_interval_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a b : Fin ι → Fin m → ℝ)
    (f g : Fin ι → ℕ → Fin m → ℝ) (n k : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι, w p *
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n + k) i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam
              (a q) (fun t => f q t) (n + k) i) /
            (∑ q : Fin ι, w q)) *
        (finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) (n + k) i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam
              (b q) (fun t => g q t) (n + k) i) /
            (∑ q : Fin ι, w q)))) =
      (∑ p : Fin ι, w p *
        (∑ i : Fin m,
          finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n + k) i *
          finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) (n + k) i)) -
      (∑ i : Fin m,
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n + k) i) *
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) (n + k) i)) /
        (∑ p : Fin ι, w p) := by
  have hcenter :=
    finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_identity
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (a p) (fun t => f p t) n i)
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (b p) (fun t => g p t) n i)
      (fun p t i => f p (n + t) i)
      (fun p t i => g p (n + t) i)
      k hW
  simpa only [finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing]
    using hcenter


/--
Independent-restart centered cross-inner-product decomposition for a
finite weighted ensemble of coupled forced connection trajectories.
The two members of each paired ensemble may be restarted at different
intermediate times. After centering each side by its own normalized
weighted barycenter, the cross-inner product over the common subsequent
horizon equals the raw weighted cross-inner product minus the product
of the two independently restarted weighted aggregate states divided
by the total ensemble weight.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary signed
real weights with nonzero total weight, two families of initial vectors
and time-dependent forcing histories, two independent natural-number
restart times, and a common finite subsequent horizon. No positivity,
symmetry, contraction, or boundedness assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_independent_restart_intervals_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ)
    (a b : Fin ι → Fin m → ℝ)
    (f g : Fin ι → ℕ → Fin m → ℝ) (n₁ n₂ k : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι, w p *
      (∑ i : Fin m,
        (finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n₁ + k) i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam
              (a q) (fun t => f q t) (n₁ + k) i) /
            (∑ q : Fin ι, w q)) *
        (finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) (n₂ + k) i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam
              (b q) (fun t => g q t) (n₂ + k) i) /
            (∑ q : Fin ι, w q)))) =
      (∑ p : Fin ι, w p *
        (∑ i : Fin m,
          finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) (n₁ + k) i *
          finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) (n₂ + k) i)) -
      (∑ i : Fin m,
        finiteCoupledConnectionForcedTrajectory A lam
          (fun i => ∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam
              (a p) (fun t => f p t) n₁ i)
          (fun t i => ∑ p : Fin ι, w p * f p (n₁ + t) i) k i *
        finiteCoupledConnectionForcedTrajectory A lam
          (fun i => ∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam
              (b p) (fun t => g p t) n₂ i)
          (fun t i => ∑ p : Fin ι, w p * g p (n₂ + t) i) k i) /
        (∑ p : Fin ι, w p) := by
  have hcenter :=
    finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_identity
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (a p) (fun t => f p t) n₁ i)
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (b p) (fun t => g p t) n₂ i)
      (fun p t i => f p (n₁ + t) i)
      (fun p t i => g p (n₂ + t) i)
      k hW
  have haggregateA :=
    finiteCoupledConnectionForcedTrajectory_weighted_finite_sum
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (a p) (fun t => f p t) n₁ i)
      (fun p t i => f p (n₁ + t) i) k
  have haggregateB :=
    finiteCoupledConnectionForcedTrajectory_weighted_finite_sum
      A lam w
      (fun p i =>
        finiteCoupledConnectionForcedTrajectory A lam
          (b p) (fun t => g p t) n₂ i)
      (fun p t i => g p (n₂ + t) i) k
  have haggregateA_coord (i : Fin m) :
      (∑ p : Fin ι, w p *
        finiteCoupledConnectionForcedTrajectory A lam
          (finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n₁)
          (fun t => f p (n₁ + t)) k i) =
      finiteCoupledConnectionForcedTrajectory A lam
        (fun i => ∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam
            (a p) (fun t => f p t) n₁ i)
        (fun t i => ∑ p : Fin ι, w p * f p (n₁ + t) i) k i := by
    have h := congrFun haggregateA i
    exact h.symm
  have haggregateB_coord (i : Fin m) :
      (∑ p : Fin ι, w p *
        finiteCoupledConnectionForcedTrajectory A lam
          (finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n₂)
          (fun t => g p (n₂ + t)) k i) =
      finiteCoupledConnectionForcedTrajectory A lam
        (fun i => ∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam
            (b p) (fun t => g p t) n₂ i)
        (fun t i => ∑ p : Fin ι, w p * g p (n₂ + t) i) k i := by
    have h := congrFun haggregateB i
    exact h.symm
  simpa only [finiteCoupledConnectionForcedTrajectory_restart_shifted_forcing,
    haggregateA_coord, haggregateB_coord] using hcenter


/--
Coordinate-weighted centered cross-inner-product decomposition for a
finite ensemble of coupled forced connection trajectories. The
coordinate pairing may use an arbitrary real coefficient at each
coordinate, including negative or zero coefficients. Centering by
the normalized weighted barycenter subtracts exactly the corresponding
weighted aggregate cross term divided by the total ensemble weight.

**Assumptions:** a finite real coordinate space and finite ensemble,
an arbitrary real coupling matrix and feedback gain, arbitrary signed
ensemble weights with nonzero total weight, arbitrary coordinate
weights, two arbitrary families of initial vectors and time-dependent
forcing histories, and a finite horizon. No positivity, symmetry,
contraction, or boundedness assumption is required.
-/
theorem finiteCoupledConnectionForcedTrajectory_weighted_ensemble_centered_cross_inner_product_diagonal_metric_identity
    {m ι : ℕ} (A : Fin m → Fin m → ℝ) (lam : ℝ)
    (w : Fin ι → ℝ) (d : Fin m → ℝ)
    (a b : Fin ι → Fin m → ℝ)
    (f g : Fin ι → ℕ → Fin m → ℝ) (n : ℕ)
    (hW : (∑ p : Fin ι, w p) ≠ 0) :
    (∑ p : Fin ι, w p *
      (∑ i : Fin m, d i *
        (finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (a q)
              (fun t => f q t) n i) /
            (∑ q : Fin ι, w q)) *
        (finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i -
          (∑ q : Fin ι, w q *
            finiteCoupledConnectionForcedTrajectory A lam (b q)
              (fun t => g q t) n i) /
            (∑ q : Fin ι, w q)))) =
      (∑ p : Fin ι, w p *
        (∑ i : Fin m, d i *
          finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i *
          finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i)) -
      (∑ i : Fin m, d i *
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam (a p)
            (fun t => f p t) n i) *
        (∑ p : Fin ι, w p *
          finiteCoupledConnectionForcedTrajectory A lam (b p)
            (fun t => g p t) n i)) /
        (∑ p : Fin ι, w p) := by
  classical
  let W : ℝ := ∑ p : Fin ι, w p
  let X : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam (a p)
      (fun t => f p t) n i
  let Y : Fin ι → Fin m → ℝ := fun p i =>
    finiteCoupledConnectionForcedTrajectory A lam (b p)
      (fun t => g p t) n i
  let SX : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * X p i
  let SY : Fin m → ℝ := fun i => ∑ p : Fin ι, w p * Y p i
  have hW' : W ≠ 0 := hW
  have hcoord (i : Fin m) :
      (∑ p : Fin ι, w p * (X p i - SX i / W) *
        (Y p i - SY i / W)) =
        (∑ p : Fin ι, w p * X p i * Y p i) -
          SX i * SY i / W := by
    calc
      (∑ p : Fin ι, w p * (X p i - SX i / W) *
        (Y p i - SY i / W)) =
          ∑ p : Fin ι,
            (w p * X p i * Y p i -
              (SX i / W) * (w p * Y p i) -
              (SY i / W) * (w p * X p i) +
              w p * (SX i / W) * (SY i / W)) := by
            apply Finset.sum_congr rfl
            intro p hp
            ring
      _ = (∑ p : Fin ι, w p * X p i * Y p i) -
            (SX i / W) * (∑ p : Fin ι, w p * Y p i) -
            (SY i / W) * (∑ p : Fin ι, w p * X p i) +
            (SX i / W) * (SY i / W) * W := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_mul]
            dsimp [W]
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            ring
      _ = (∑ p : Fin ι, w p * X p i * Y p i) -
            SX i * SY i / W := by
            dsimp [SX, SY]
            field_simp [hW']
            ring
  calc
    (∑ p : Fin ι, w p *
      (∑ i : Fin m, d i *
        (X p i - SX i / W) * (Y p i - SY i / W))) =
        ∑ i : Fin m, ∑ p : Fin ι,
          w p * (d i * (X p i - SX i / W) * (Y p i - SY i / W)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ i : Fin m, d i *
          ((∑ p : Fin ι, w p * X p i * Y p i) -
            SX i * SY i / W) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            (∑ p : Fin ι,
              w p * (d i * (X p i - SX i / W) *
                (Y p i - SY i / W))) =
                d i * (∑ p : Fin ι,
                  w p * (X p i - SX i / W) *
                    (Y p i - SY i / W)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p hp
                  ring
            _ = d i *
                ((∑ p : Fin ι, w p * X p i * Y p i) -
                  SX i * SY i / W) := by rw [hcoord i]
    _ = (∑ p : Fin ι, w p *
          (∑ i : Fin m, d i * X p i * Y p i)) -
        (∑ i : Fin m, d i * SX i * SY i) / W := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
          congr 1
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro i hi
            ring
          · congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = (∑ p : Fin ι, w p *
          (∑ i : Fin m, d i *
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i *
            finiteCoupledConnectionForcedTrajectory A lam (b p)
              (fun t => g p t) n i)) -
        (∑ i : Fin m, d i *
          (∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam (a p)
              (fun t => f p t) n i) *
          (∑ p : Fin ι, w p *
            finiteCoupledConnectionForcedTrajectory A lam (b p)
              (fun t => g p t) n i)) /
          (∑ p : Fin ι, w p) := by
          dsimp [W, X, Y, SX, SY]

end CRPCRD.Omnidirectional