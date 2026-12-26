import Mathlib
import CRPCRD.FiniteOrthogonalVectorPythagoras

/-!
# Finite orthogonal-branch probability normalization

This module formalizes the finite orthogonal-branch normalization step
in the proof of Theorem 8.14, equation (50), of
"Complementary Relational Dynamics and Three-Dimensional Closure".

It first proves normalization for explicit orthogonal branches, then
constructs those branches as Pᵢψ from a finite complete family of
pairwise orthogonal self-adjoint idempotent projectors. It remains a
finite-coordinate result, not the arbitrary-Hilbert-space theorem.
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


/-- A finite-coordinate orthogonal projector: a self-adjoint idempotent
complex-linear map. -/
structure FiniteCoordinateProjector (κ : Type*) [Fintype κ] where
  map : (κ → ℂ) →ₗ[ℂ] (κ → ℂ)
  idempotent : map.comp map = map
  selfAdjoint : ∀ x y,
    finiteComplexCoordinateInner (map x) y =
      finiteComplexCoordinateInner x (map y)

/-- For a finite complete family of pairwise orthogonal
self-adjoint projectors, the branch vectors obtained by applying the
projectors to a normalized state have total Born weight one.

The hypotheses are the finite-coordinate projective-measurement
conditions themselves: each map is self-adjoint and idempotent,
distinct projectors have zero product, and the projectors sum to the
identity. This is a finite-dimensional result, not the arbitrary
Hilbert-space statement. -/
theorem finiteProjectiveMeasurement_probability_sum_eq_one
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → FiniteCoordinateProjector κ)
    (ψ : κ → ℂ)
    (horthP : ∀ i j, i ≠ j →
      (P i).map.comp (P j).map = 0)
    (hcomplete : (∑ i, (P i).map) = LinearMap.id)
    (hnorm : finiteComplexCoordinateNormSq ψ = 1) :
    (∑ i, finiteProjectiveBranchWeight ((P i).map ψ)) = 1 := by
  classical
  have hsum : (∑ i, (P i).map ψ) = ψ := by
    have h := congrArg
      (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L ψ) hcomplete
    simpa using h
  have horth : ∀ i j, i ≠ j →
      finiteComplexCoordinateInner ((P i).map ψ) ((P j).map ψ) = 0 := by
    intro i j hij
    rw [(P i).selfAdjoint ψ ((P j).map ψ)]
    have hzero : (P i).map ((P j).map ψ) = 0 := by
      have h := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L ψ) (horthP i j hij)
      simpa using h
    simp [hzero, finiteComplexCoordinateInner]
  exact finiteProjectiveBranchWeight_sum_eq_one
    (fun i => (P i).map ψ) ψ horth hsum hnorm

end CRPCRD
