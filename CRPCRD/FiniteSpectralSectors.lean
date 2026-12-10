import Mathlib

/-!
# Finite spectral sectors and block-preserving coupling

A finite-dimensional algebraic analogue of Theorem 9.4 and
Corollary 9.5 in "Omnidirectional Complementary Relational Dynamics".

A diagonal mode operator assigns a spectral value to each finite
mode. Eigenvectors are supported only on modes with the matching
spectral value. A coupling matrix with no entries between distinct
spectral sectors preserves each such sector. This is a finite
coordinate model, not the continuum spherical-harmonic theorem.
-/

namespace CRPCRD.Omnidirectional

/-- A diagonal operator specified by a spectral value for each mode. -/
def finiteDiagonalModeOperator {n : ℕ}
    (λ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => λ i * x i

/--
An eigenvector of the diagonal mode operator has zero coordinates
outside the level set of its eigenvalue.
-/
theorem finiteModeEigenvector_support
    {n : ℕ} (λ x : Fin n → ℝ) (μ : ℝ)
    (heigen :
      finiteDiagonalModeOperator λ x = fun i => μ * x i) :
    ∀ i, λ i ≠ μ → x i = 0 := by
  intro i hi
  have hcoord := congrFun heigen i
  dsimp [finiteDiagonalModeOperator] at hcoord
  have hzero : (λ i - μ) * x i = 0 := by
    nlinarith [hcoord]
  have hne : λ i - μ ≠ 0 := sub_ne_zero.mpr hi
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- A finite mode-coupling operator represented by a real matrix. -/
def finiteModeCoupling {n : ℕ}
    (V : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, V i j * x j

/--
A coupling with no matrix entries between distinct spectral values
preserves every spectral sector. Any vector supported on λ = μ is
mapped to another vector supported on λ = μ.
-/
theorem finiteModeCoupling_preserves_spectral_sector
    {n : ℕ} (λ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : ℝ)
    (hsupport : ∀ j, λ j ≠ μ → x j = 0)
    (hblock : ∀ i j, λ i ≠ λ j → V i j = 0) :
    ∀ i, λ i ≠ μ → finiteModeCoupling V x i = 0 := by
  intro i hi
  unfold finiteModeCoupling
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hEq : λ i = λ j
  · have hjneq : λ j ≠ μ := by
      intro h
      exact hi (hEq.trans h)
    simp [hsupport j hjneq]
  · simp [hblock i j hEq]

end CRPCRD.Omnidirectional
