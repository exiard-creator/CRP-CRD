import Mathlib

/-!
# Finite discrete continuity equation

A finite directed-graph specialization of the local conservation
structure appearing in Theorem 24.1 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

An antisymmetric edge current has zero total divergence. Defining
the density derivative as minus the divergence gives a local
continuity equation and exact conservation of total density.
This is a finite graph identity, not the continuum differential
continuity equation or the physical current-curl construction.
-/

namespace CRPCRD

/-- Divergence of a finite edge current at a vertex. -/
def finiteDivergence {n : ℕ}
    (J : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, J i j

/-- Local density derivative induced by the negative current divergence. -/
def finiteDensityDerivative {n : ℕ}
    (J : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  -finiteDivergence J i

/-- The finite local continuity equation holds by construction. -/
theorem finiteContinuityEquation
    {n : ℕ} (J : Fin n → Fin n → ℝ) (i : Fin n) :
    finiteDensityDerivative J i + finiteDivergence J i = 0 := by
  simp [finiteDensityDerivative]

/--
An antisymmetric current has zero total divergence: every directed
edge contribution cancels with its reverse.
-/
theorem finiteDivergence_total_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j) :
    ∑ i, finiteDivergence J i = 0 := by
  unfold finiteDivergence
  let S : ℝ := ∑ i, ∑ j, J i j
  have hswap : (∑ i, ∑ j, J i j) = ∑ i, ∑ j, J j i := by
    rw [Finset.sum_comm]
  have hneg : (∑ i, ∑ j, J j i) = -∑ i, ∑ j, J i j := by
    calc
      (∑ i, ∑ j, J j i) =
          ∑ i, ∑ j, -J i j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hanti i j
      _ = -∑ i, ∑ j, J i j := by
            simp [Finset.sum_neg_distrib]
  have hS : S = -S := by
    dsimp [S]
    exact hswap.trans hneg
  change S = 0
  linarith

/-- The total density derivative vanishes, so total density is conserved. -/
theorem finiteDensityDerivative_total_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j) :
    ∑ i, finiteDensityDerivative J i = 0 := by
  simp [finiteDensityDerivative, finiteDivergence_total_zero J hanti]

end CRPCRD
