import Mathlib

/-!
# Finite directional Dirichlet form

A finite weighted-graph specialization of Proposition 9.3 in
"Omnidirectional Complementary Relational Dynamics".

The directional energy is a weighted sum of squared differences.
It is nonnegative for nonnegative edge weights and equals its
expanded off-diagonal kernel expression term by term. This does
not formalize the continuum sphere-indexed Laplacian or its
functional-analytic domain.
-/

namespace CRPCRD.Omnidirectional

/-- Weighted finite directional Dirichlet energy. -/
def finiteDirectionalDirichletForm {n : ℕ}
    (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (f i - f j) ^ 2

/-- Expanded off-diagonal expression for the finite Dirichlet energy. -/
def finiteOffDiagonalKernelForm {n : ℕ}
    (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j,
    w i j * (f i ^ 2 + f j ^ 2 - 2 * f i * f j)

/-- The squared-difference and expanded kernel forms are identical. -/
theorem finiteDirectionalDirichletForm_eq_offDiagonal
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
    finiteDirectionalDirichletForm w f =
      finiteOffDiagonalKernelForm w f := by
  unfold finiteDirectionalDirichletForm finiteOffDiagonalKernelForm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/--
A constant profile has zero finite directional Dirichlet energy,
independently of the edge weights.
-/
theorem finiteDirectionalDirichletForm_eq_zero_of_constant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hconst : ∀ i j, f i = f j) :
    finiteDirectionalDirichletForm w f = 0 := by
  unfold finiteDirectionalDirichletForm
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp [hconst i j]

/-- Nonnegative edge weights give a nonnegative finite Dirichlet form. -/
theorem finiteDirectionalDirichletForm_nonneg
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (hw i j) (sq_nonneg (f i - f j))

end CRPCRD.Omnidirectional
