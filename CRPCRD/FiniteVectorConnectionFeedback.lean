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
estimate then applies mode by mode. This proves coordinatewise
finite-time and uniform stability for a diagonal damping operator;
it does not yet prove the general non-diagonal positive-definite
matrix estimate or the trace-class ODE.
-/

namespace CRPCRD.Omnidirectional

/-- Finite vector connection trajectory with diagonal damping.
Each mode evolves as a scalar damped recurrence. -/
def finiteVectorConnectionTrajectory
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ :=
  fun n i =>
    finiteConnectionTrajectory (r i) λ (a₀ i)
      (fun k => j k i) n

/-- The vector trajectory starts at its prescribed connection. -/
theorem finiteVectorConnectionTrajectory_zero
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ) (i : Fin m) :
    finiteVectorConnectionTrajectory r λ a₀ j 0 i = a₀ i := by
  simp [finiteVectorConnectionTrajectory, finiteConnectionTrajectory]

/-- Each coordinate satisfies its own damped feedback recurrence. -/
theorem finiteVectorConnectionTrajectory_step
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (n : ℕ) (i : Fin m) :
    finiteVectorConnectionTrajectory r λ a₀ j (n + 1) i =
      r i * finiteVectorConnectionTrajectory r λ a₀ j n i +
        λ * j n i := by
  simp [finiteVectorConnectionTrajectory, finiteConnectionTrajectory]

/-- Coordinatewise finite-time stability for a vector connection
with diagonal damping and bounded modewise readout. -/
theorem finiteVectorConnectionTrajectory_coordinate_bound
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ C : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r λ a₀ j n i| ≤
        r i ^ n * |a₀ i| +
          |λ| * C i * finiteConnectionMemoryFactor (r i) n := by
  intro n i
  exact finiteConnectionTrajectory_bound
    (r i) λ (a₀ i) (C i) (fun k => j k i)
    (hr i) (fun k => hreadout k i) n

/-- If every diagonal damping factor lies in [0,1), every
connection coordinate has a time-uniform bound. -/
theorem finiteVectorConnectionTrajectory_coordinate_uniform_bound
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ C : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1)
    (hC : ∀ i, 0 ≤ C i)
    (hreadout : ∀ n i, |j n i| ≤ C i) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r λ a₀ j n i| ≤
        |a₀ i| + |λ| * C i / (1 - r i) := by
  intro n i
  exact finiteConnectionTrajectory_uniform_bound
    (r i) λ (a₀ i) (C i) (fun k => j k i)
    (hr0 i) (hr1 i) (hC i) (fun k => hreadout k i) n

/-- A single common source bound applies to all modes when each
mode has its own stable damping factor. -/
theorem finiteVectorConnectionTrajectory_common_source_bound
    {m : ℕ} (r : Fin m → ℝ) (λ C : ℝ)
    (a₀ : Fin m → ℝ) (j : ℕ → Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1)
    (hC : 0 ≤ C)
    (hreadout : ∀ n i, |j n i| ≤ C) :
    ∀ n i,
      |finiteVectorConnectionTrajectory r λ a₀ j n i| ≤
        |a₀ i| + |λ| * C / (1 - r i) := by
  apply finiteVectorConnectionTrajectory_coordinate_uniform_bound
    r λ a₀ (fun _ => C) j hr0 hr1
  · intro i
    exact hC
  · exact hreadout

end CRPCRD.Omnidirectional
