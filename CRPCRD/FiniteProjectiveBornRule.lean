import Mathlib
import CRPCRD.FiniteOrthogonalVectorPythagoras

/-!
# Finite orthogonal-branch probability normalization

This module formalizes the finite orthogonal-branch normalization step
in the proof of Theorem 8.14, equation (50), of
"Complementary Relational Dynamics and Three-Dimensional Closure".

It treats the branch vectors themselves as explicit data. It does not
construct them from projectors, and therefore does not claim to
formalize the full projective-measurement representation.
-/

namespace CRPCRD

/-- The real squared-amplitude weight of a finite complex coordinate
branch. -/
noncomputable def finiteProjectiveBranchWeight
    {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ :=
  (finiteComplexCoordinateNormSq v).re

/-- Every finite complex coordinate branch has nonnegative weight. -/
theorem finiteProjectiveBranchWeight_nonneg
    {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    0 ≤ finiteProjectiveBranchWeight v := by
  classical
  unfold finiteProjectiveBranchWeight
    finiteComplexCoordinateNormSq finiteComplexCoordinateInner
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro k hk
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- For a finite pairwise-orthogonal decomposition of a normalized
complex coordinate state, the squared-amplitude branch weights sum
to one. This is the orthogonal-branch normalization step of the
finite projective Born-rule argument. -/
theorem finiteProjectiveBranchWeight_sum_eq_one
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℂ) (ψ : κ → ℂ)
    (horth : ∀ i j, i ≠ j →
      finiteComplexCoordinateInner (v i) (v j) = 0)
    (hsum : (∑ i, v i) = ψ)
    (hnorm : finiteComplexCoordinateNormSq ψ = 1) :
    (∑ i, finiteProjectiveBranchWeight (v i)) = 1 := by
  classical
  have hpyth :=
    finiteComplexCoordinateNormSq_sum_of_pairwise_orthogonal v horth
  rw [hsum] at hpyth
  have hreal := congrArg Complex.re hpyth
  simpa [finiteProjectiveBranchWeight, Complex.re_sum, hnorm] using
    hreal.symm

end CRPCRD
