import Mathlib
import CRPCRD.FiniteDimensionalIsometryExtension

/-!
# Abstract radial reduction for branch weights

This module isolates the radial-reduction step used in the proof of
Theorem 8.14. If a weight is already known to be constant on vectors
with equal norm, then a fixed unit vector defines a one-variable
profile through which the weight factors.

The finite-dimensional complex inner-product-space case now
derives equal-norm invariance from unitary invariance by constructing
the required unitary transformations. The module still does not prove
the additive functional equation or the final quadratic form; those
steps are developed in the finite-dimensional quadratic branch-weight
module. The infinite-dimensional transitivity problem remains open.
-/

namespace CRPCRD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial profile of a weight relative to a chosen unit vector. -/
def radialBranchProfile (w : E → ℝ) (e : E) (r : NNReal) : ℝ :=
  w ((r : ℝ) • e)

/-- A nonnegative real scalar multiple of a unit vector has that norm. -/
theorem norm_nnnorm_smul_unit (e x : E) (he : ‖e‖ = 1) :
    ‖((‖x‖₊ : ℝ) • e)‖ = ‖x‖ := by
  rw [norm_smul, he]
  simp [Real.norm_eq_abs]

/--
If a weight is invariant under equality of norms, it factors through
the norm via the radial profile defined by any chosen unit vector.
-/
theorem radialBranchWeight_factorization
    (w : E → ℝ) (e : E) (he : ‖e‖ = 1)
    (hinv : ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y)
    (x : E) :
    w x = radialBranchProfile w e ‖x‖₊ := by
  apply hinv
  exact (norm_nnnorm_smul_unit e x he).symm

/--
The radial profile is independent of the chosen unit reference vector
whenever the weight depends only on the norm.
-/
theorem radialBranchProfile_independent
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hinv : ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y)
    (r : NNReal) :
    radialBranchProfile w e r = radialBranchProfile w f r := by
  unfold radialBranchProfile
  apply hinv
  rw [norm_smul, norm_smul, he, hf]
  simp [Real.norm_eq_abs]


/--
If the unitary group acts transitively on each norm sphere, invariance
under every complex-linear isometric equivalence implies invariance
under equality of norms.  This isolates the precise group-action
lemma needed to derive radiality in Theorem 8.14.
The transitivity premise is explicit here; this theorem does not yet
construct the required unitary equivalence for arbitrary Hilbert
spaces.
-/
theorem unitaryInvariant_implies_equalNormInvariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E → ℝ)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (htransitive : ∀ x y : E, ‖x‖ = ‖y‖ →
      ∃ U : E ≃ₗᵢ[ℂ] E, U x = y) :
    ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y := by
  intro x y hnorm
  obtain ⟨U, hU⟩ := htransitive x y hnorm
  calc
    w x = w (U x) := (hunitary U x).symm
    _ = w y := by rw [hU]

/--
Combines the unitary-to-radiality group-action bridge with the
existing radial factorization theorem.  The only additional premise
beyond unitary invariance is transitivity of the unitary action on
equal-norm vectors.
-/
theorem unitaryInvariant_radial_factorization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E → ℝ) (e : E) (he : ‖e‖ = 1)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (htransitive : ∀ x y : E, ‖x‖ = ‖y‖ →
      ∃ U : E ≃ₗᵢ[ℂ] E, U x = y)
    (x : E) :
    w x = radialBranchProfile w e ‖x‖₊ := by
  exact radialBranchWeight_factorization w e he
    (unitaryInvariant_implies_equalNormInvariant w hunitary htransitive) x


/-- In finite-dimensional complex inner-product spaces, unitary
invariance alone implies dependence only on the norm: the required
unitary transitivity is constructed from the one-dimensional spans
and extended to the whole space. -/
theorem finiteDimensional_unitaryInvariant_implies_equalNormInvariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (w : E → ℝ)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x) :
    ∀ x y : E, ‖x‖ = ‖y‖ → w x = w y :=
  unitaryInvariant_implies_equalNormInvariant w hunitary
    finiteDimensional_unitary_transitive_on_norm_spheres

/-- Finite-dimensional form of the radial factorization step in
Theorem 8.14, with no separate transitivity assumption. -/
theorem finiteDimensional_unitaryInvariant_radial_factorization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (w : E → ℝ) (e : E) (he : ‖e‖ = 1)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (x : E) :
    w x = radialBranchProfile w e ‖x‖₊ :=
  radialBranchWeight_factorization w e he
    (finiteDimensional_unitaryInvariant_implies_equalNormInvariant
      w hunitary) x

end CRPCRD
