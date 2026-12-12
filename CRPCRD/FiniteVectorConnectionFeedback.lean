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
      field_simp [hr]
      ring

/-- Exact solution of a scalar damped feedback recurrence with a
constant state readout. -/
theorem finiteConnectionTrajectory_const_readout
    (r λ a₀ c : ℝ) :
    ∀ n,
      finiteConnectionTrajectory r λ a₀ (fun _ => c) n =
        r ^ n * a₀ +
          λ * c * finiteConnectionMemoryFactor r n := by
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
    (r λ a₀ c : ℝ) (hr : r ≠ 1) :
    ∀ n,
      finiteConnectionTrajectory r λ a₀ (fun _ => c) n -
        λ * c / (1 - r) =
      r ^ n * (a₀ - λ * c / (1 - r)) := by
  intro n
  rw [finiteConnectionTrajectory_const_readout,
    finiteConnectionMemoryFactor_eq_geom r hr]
  field_simp [hr]
  ring

/-- The exact constant-readout solution for each diagonal mode of
a finite vector connection. -/
theorem finiteVectorConnectionTrajectory_const_readout
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ c : Fin m → ℝ) (i : Fin m) :
    ∀ n,
      finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) n i =
      r i ^ n * a₀ i +
        λ * c i * finiteConnectionMemoryFactor (r i) n := by
  intro n
  exact finiteConnectionTrajectory_const_readout
    (r i) λ (a₀ i) (c i) n

/-- The equilibrium deviation of every constant-readout mode
decays by the exact factor rᵢⁿ. -/
theorem finiteVectorConnectionTrajectory_const_equilibrium_error
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ c : Fin m → ℝ) (hr : ∀ i, r i ≠ 1) :
    ∀ n i,
      finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) n i -
          λ * c i / (1 - r i) =
        r i ^ n * (a₀ i - λ * c i / (1 - r i)) := by
  intro n i
  exact finiteConnectionTrajectory_const_equilibrium_error
    (r i) λ (a₀ i) (c i) (hr i) n



/-- Exact finite-dimensional squared-error identity for constant
readout: every equilibrium-deviation coordinate is multiplied by
its own factor rᵢⁿ. -/
theorem finiteVectorConnectionTrajectory_const_equilibrium_error_sq_sum
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ c : Fin m → ℝ) (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) n i - λ * c i / (1 - r i)) ^ 2) =
    ∑ i : Fin m,
      (r i ^ n * (a₀ i - λ * c i / (1 - r i))) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r λ a₀ c hr n i]

/-- If all modes share one damping factor, the total squared
equilibrium error scales by its exact squared geometric factor. -/
theorem finiteVectorConnectionTrajectory_common_damping_error_sq_sum
    {m : ℕ} (r λ : ℝ) (a₀ c : Fin m → ℝ)
    (hr : r ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory (fun _ : Fin m => r) λ a₀
        (fun _ => c) n i - λ * c i / (1 - r)) ^ 2) =
      r ^ (2 * n) *
        (∑ i : Fin m, (a₀ i - λ * c i / (1 - r)) ^ 2) := by
  simp_rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    (fun _ : Fin m => r) λ a₀ c (fun _ => hr) n]
  calc
    (∑ i : Fin m,
        (r ^ n * (a₀ i - λ * c i / (1 - r))) ^ 2) =
      ∑ i : Fin m,
        (r ^ n) ^ 2 * (a₀ i - λ * c i / (1 - r)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_pow]
    _ = ∑ i : Fin m,
        r ^ (n * 2) * (a₀ i - λ * c i / (1 - r)) ^ 2 := by
          simp_rw [← pow_mul]
    _ = r ^ (2 * n) *
        (∑ i : Fin m, (a₀ i - λ * c i / (1 - r)) ^ 2) := by
          rw [Nat.mul_comm n 2, ← Finset.mul_sum]



/-- For a common damping factor in [0,1], the total squared
equilibrium error under constant readout never exceeds its initial
value. This is a discrete Lyapunov estimate; it is an inequality
rather than an assertion of a continuous-time limit. -/
theorem finiteVectorConnectionTrajectory_common_damping_error_sq_sum_le
    {m : ℕ} (r λ : ℝ) (a₀ c : Fin m → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory (fun _ : Fin m => r) λ a₀
        (fun _ => c) n i - λ * c i / (1 - r)) ^ 2) ≤
      ∑ i : Fin m, (a₀ i - λ * c i / (1 - r)) ^ 2 := by
  rw [finiteVectorConnectionTrajectory_common_damping_error_sq_sum
    r λ a₀ c hr n]
  apply Finset.sum_le_sum
  intro i hi
  have hpow : r ^ (2 * n) ≤ 1 := by
    induction 2 * n with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ]
        calc
          r ^ k * r ≤ 1 * 1 :=
            mul_le_mul ih hr1 hr0 (by norm_num)
          _ = 1 := by norm_num
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)


/-- With mode-dependent damping factors in [0,1], the total
squared equilibrium error is nonincreasing under constant readout.
No common damping factor is required. -/
theorem finiteVectorConnectionTrajectory_diagonal_damping_error_sq_sum_le
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ c : Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) n i - λ * c i / (1 - r i)) ^ 2) ≤
      ∑ i : Fin m, (a₀ i - λ * c i / (1 - r i)) ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r λ a₀ c hr n i]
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
    (r i ^ n * (a₀ i - λ * c i / (1 - r i))) ^ 2 =
        (r i) ^ (2 * n) *
          (a₀ i - λ * c i / (1 - r i)) ^ 2 := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
    _ ≤ 1 * (a₀ i - λ * c i / (1 - r i)) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = (a₀ i - λ * c i / (1 - r i)) ^ 2 := by ring


/-- The squared equilibrium-error energy is nonincreasing at each
individual update for diagonal damping factors in [0,1]. -/
theorem finiteVectorConnectionTrajectory_diagonal_damping_energy_step
    {m : ℕ} (r : Fin m → ℝ) (λ : ℝ)
    (a₀ c : Fin m → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr : ∀ i, r i ≠ 1) (n : ℕ) :
    (∑ i : Fin m,
      (finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) (n + 1) i - λ * c i / (1 - r i)) ^ 2) ≤
    ∑ i : Fin m,
      (finiteVectorConnectionTrajectory r λ a₀
        (fun _ => c) n i - λ * c i / (1 - r i)) ^ 2 := by
  rw [finiteVectorConnectionTrajectory_const_equilibrium_error
    r λ a₀ c hr (n + 1),
    finiteVectorConnectionTrajectory_const_equilibrium_error
    r λ a₀ c hr n]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_succ, mul_pow]
  have hr2 : (r i) ^ 2 ≤ 1 := by
    nlinarith [hr0 i, hr1 i]
  calc
    (r i ^ n * r i *
        (a₀ i - λ * c i / (1 - r i))) ^ 2 =
      (r i) ^ 2 * (r i ^ n *
        (a₀ i - λ * c i / (1 - r i))) ^ 2 := by ring
    _ ≤ 1 * (r i ^ n *
        (a₀ i - λ * c i / (1 - r i))) ^ 2 :=
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ = (r i ^ n *
        (a₀ i - λ * c i / (1 - r i))) ^ 2 := by ring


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

end CRPCRD.Omnidirectional
