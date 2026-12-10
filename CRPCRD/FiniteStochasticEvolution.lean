import Mathlib

/-!
# Finite stochastic evolution and state preservation

A finite discrete analogue of the positivity and trace-preservation
claims in Theorem 11.1 of
"Omnidirectional Complementary Relational Dynamics".

A column-stochastic kernel maps finite probability states to finite
probability states. This proves positivity and total-mass
preservation for a finite linear step; it does not establish
well-posedness or positivity for the continuum coupled
kernel–connection evolution.
-/

namespace CRPCRD.Omnidirectional

/-- A finite probability state with nonnegative populations summing to one. -/
structure FiniteProbabilityState (n : ℕ) where
  population : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ population i
  total_one : ∑ i, population i = 1

/-- A finite column-stochastic transition kernel. -/
structure FiniteStochasticKernel (n : ℕ) where
  weight : Fin n → Fin n → ℝ
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  column_sum_one : ∀ j, ∑ i, weight i j = 1

/-- One discrete evolution step by a column-stochastic kernel. -/
def finiteStochasticEvolution {n : ℕ}
    (K : FiniteStochasticKernel n) (ρ : FiniteProbabilityState n) :
    FiniteProbabilityState n where
  population i := ∑ j, K.weight i j * ρ.population j
  nonneg i := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (K.weight_nonneg i j) (ρ.nonneg j)
  total_one := by
    calc
      (∑ i, ∑ j, K.weight i j * ρ.population j) =
          ∑ j, ∑ i, K.weight i j * ρ.population j := by
            rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, K.weight i j) * ρ.population j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ∑ j, ρ.population j := by
            simp [K.column_sum_one]
      _ = 1 := ρ.total_one

/-- A finite stochastic evolution preserves every probability state. -/
theorem finiteStochasticEvolution_preserves_state
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) :
    (finiteStochasticEvolution K ρ).total_one = 1 :=
  (finiteStochasticEvolution K ρ).total_one

end CRPCRD.Omnidirectional
