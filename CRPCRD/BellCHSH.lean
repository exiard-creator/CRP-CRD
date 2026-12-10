import Mathlib

/-!
# Finite CHSH algebra

A finite scalar formalization of the deterministic and local-hidden-
variable parts of Theorem 16.7 in "Complementary Relational Dynamics
and Three-Dimensional Closure".

For predetermined binary outcomes, the CHSH expression has absolute
value exactly two. Finite probabilistic mixtures therefore obey the
classical bound. The quantum operator identity and Tsirelson bound
are not formalized in this module.
-/

namespace CRPCRD

/-- The scalar CHSH expression for four predetermined outcomes. -/
def chshScalar (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)

/--
For four predetermined binary values, the CHSH expression is
always either 2 or -2.
-/
theorem chsh_deterministic_abs_eq_two
    (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : a₀ ^ 2 = 1) (ha₁ : a₁ ^ 2 = 1)
    (hb₀ : b₀ ^ 2 = 1) (hb₁ : b₁ ^ 2 = 1) :
    |chshScalar a₀ a₁ b₀ b₁| = 2 := by
  have hprod : (b₀ + b₁) * (b₀ - b₁) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with hsum | hdiff
  · have hb₁' : b₁ = -b₀ := by linarith
    have hvalue :
        chshScalar a₀ a₁ b₀ b₁ = 2 * (a₁ * b₀) := by
      simp [chshScalar, hb₁']
      ring
    have hproduct : (a₁ * b₀) ^ 2 = 1 := by
      nlinarith
    have hsign : a₁ * b₀ = 1 ∨ a₁ * b₀ = -1 := by
      nlinarith
    rw [hvalue]
    rcases hsign with h | h <;> simp [h]
  · have hb₁' : b₁ = b₀ := by linarith
    have hvalue :
        chshScalar a₀ a₁ b₀ b₁ = 2 * (a₀ * b₀) := by
      simp [chshScalar, hb₁']
      ring
    have hproduct : (a₀ * b₀) ^ 2 = 1 := by
      nlinarith
    have hsign : a₀ * b₀ = 1 ∨ a₀ * b₀ = -1 := by
      nlinarith
    rw [hvalue]
    rcases hsign with h | h <;> simp [h]

/-- A local hidden-variable sample consists of predetermined binary outcomes. -/
def chshLocalAverage {n : ℕ}
    (w a₀ a₁ b₀ b₁ : Fin n → ℝ) : ℝ :=
  ∑ i, w i * chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i)

/--
Any finite probabilistic mixture of predetermined binary outcomes
obeys the classical CHSH bound |S| ≤ 2.
-/
theorem chsh_local_average_abs_le_two
    {n : ℕ} (w a₀ a₁ b₀ b₁ : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1)
    (ha₀ : ∀ i, a₀ i ^ 2 = 1)
    (ha₁ : ∀ i, a₁ i ^ 2 = 1)
    (hb₀ : ∀ i, b₀ i ^ 2 = 1)
    (hb₁ : ∀ i, b₁ i ^ 2 = 1) :
    |chshLocalAverage w a₀ a₁ b₀ b₁| ≤ 2 := by
  have hupper :
      chshLocalAverage w a₀ a₁ b₀ b₁ ≤ ∑ i, 2 * w i := by
    unfold chshLocalAverage
    apply Finset.sum_le_sum
    intro i hi
    have hbinary := chsh_deterministic_abs_eq_two
      (a₀ i) (a₁ i) (b₀ i) (b₁ i)
      (ha₀ i) (ha₁ i) (hb₀ i) (hb₁ i)
    have hle : chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) ≤ 2 :=
      (abs_le.mp hbinary).2
    have hmul := mul_le_mul_of_nonneg_left hle (hw i)
    nlinarith
  have hlower :
      -(∑ i, 2 * w i) ≤ chshLocalAverage w a₀ a₁ b₀ b₁ := by
    unfold chshLocalAverage
    have hterm :
        ∀ i, -(2 * w i) ≤
          w i * chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) := by
      intro i
      have hbinary := chsh_deterministic_abs_eq_two
        (a₀ i) (a₁ i) (b₀ i) (b₁ i)
        (ha₀ i) (ha₁ i) (hb₀ i) (hb₁ i)
      have hge : -2 ≤ chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) :=
        (abs_le.mp hbinary).1
      have hmul := mul_le_mul_of_nonneg_left hge (hw i)
      nlinarith
    have hsum := Finset.sum_le_sum (fun i hi => hterm i)
    simpa only [Finset.sum_neg_distrib] using hsum
  have hweight : (∑ i, 2 * w i) = 2 := by
    calc
      (∑ i, 2 * w i) = 2 * (∑ i, w i) := by
        rw [Finset.mul_sum]
      _ = 2 := by rw [hwsum]; ring
  rw [hweight] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

end CRPCRD
