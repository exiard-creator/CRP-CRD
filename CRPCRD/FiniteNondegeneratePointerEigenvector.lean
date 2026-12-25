import Mathlib

/-!
# Nondegenerate finite diagonal eigenvectors

This module isolates the finite-coordinate spectral fact used in the
pointer-basis part of Proposition 8.23 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

For an injective real diagonal spectrum, every nonzero complex
eigenvector is supported at exactly one coordinate. This is a
finite-dimensional eigenvector statement; it does not by itself
classify all rank-one projectors or assert the general Hilbert-space
spectral theorem.
-/

namespace CRPCRD

/-- The complex-coordinate action of a real diagonal observable. -/
def finiteNondegenerateDiagonalAction
    {ι : Type*} (a : ι → ℝ) (x : ι → ℂ) : ι → ℂ :=
  fun i => (a i : ℂ) * x i

/-- For an injective finite diagonal spectrum, every nonzero
eigenvector is supported on one coordinate only. -/
theorem finiteNondegenerateDiagonal_eigenvector_support
    {ι : Type*} (a : ι → ℝ) (x : ι → ℂ) (μ : ℂ)
    (ha : Function.Injective a)
    (heigen :
      finiteNondegenerateDiagonalAction a x = fun i => μ * x i)
    (hne : ∃ i, x i ≠ 0) :
    ∃ k, x k ≠ 0 ∧ ∀ j, j ≠ k → x j = 0 := by
  rcases hne with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  have hμ : (a k : ℂ) = μ := by
    have hcoord := congrFun heigen k
    dsimp [finiteNondegenerateDiagonalAction] at hcoord
    exact (mul_right_cancel₀ hk) hcoord
  intro j hj
  have hcoord := congrFun heigen j
  dsimp [finiteNondegenerateDiagonalAction] at hcoord
  have hzero : ((a j : ℂ) - (a k : ℂ)) * x j = 0 := by
    calc
      ((a j : ℂ) - (a k : ℂ)) * x j =
          (a j : ℂ) * x j - (a k : ℂ) * x j := by ring
      _ = μ * x j - μ * x j := by rw [hcoord, hμ]
      _ = 0 := by ring
  have hcast : (a j : ℂ) ≠ (a k : ℂ) := by
    intro h
    apply hj
    exact ha (by exact_mod_cast h)
  have hfactor : (a j : ℂ) - (a k : ℂ) ≠ 0 :=
    sub_ne_zero.mpr hcast
  exact (mul_eq_zero.mp hzero).resolve_left hfactor

end CRPCRD
