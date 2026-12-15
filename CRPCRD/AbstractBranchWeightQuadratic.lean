import Mathlib
import CRPCRD.AbstractBranchWeightEquation
import CRPCRD.AbstractRadialBranchWeight
import CRPCRD.FiniteDimensionalIsometryExtension

/-!
# Abstract quadratic branch-weight theorem

This module isolates the functional-analytic core of Theorem 8.14
without assuming finite dimension. The two geometric inputs are
stated explicitly: unitary transitivity on norm spheres and the
existence of a unit vector orthogonal to the chosen unit reference
vector. Under these hypotheses, unitary invariance, orthogonal
additivity, normalization, and nonnegativity force the squared-norm
weight.

The finite-dimensional construction of these geometric inputs is
provided separately in the finite-dimensional branch-weight modules.
-/

open scoped InnerProductSpace

namespace CRPCRD

/-- Nonnegative radial profile, extended to all real radii by
clamping negative inputs to zero. -/
noncomputable def abstractNonnegativeRadialProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E → ℝ) (e : E) (r : ℝ) : ℝ :=
  w ((max 0 r : ℝ) • e)

/-- On nonnegative radii the clamped profile is evaluation at the
corresponding real scalar multiple. -/
theorem abstractNonnegativeRadialProfile_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E → ℝ) (e : E) (r : ℝ) (hr : 0 ≤ r) :
    abstractNonnegativeRadialProfile w e r = w (r • e) := by
  simp [abstractNonnegativeRadialProfile, max_eq_right hr]

/-- Orthogonal additivity yields the Pythagorean functional equation
for the radial profile whenever an orthogonal unit direction exists. -/
theorem abstractRadialProfile_orthogonal_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0)
    (htransitive : ∀ x y : E, ‖x‖ = ‖y‖ →
      ∃ U : E ≃ₗᵢ[ℂ] E, U x = y)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (horthAdd : ∀ x y : E, ⟪x, y⟫_ℂ = 0 →
      w (x + y) = w x + w y) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      abstractNonnegativeRadialProfile w e
          (Real.sqrt (r ^ 2 + s ^ 2)) =
        abstractNonnegativeRadialProfile w e r +
          abstractNonnegativeRadialProfile w e s := by
  intro r s hr hs
  let u : E := r • e
  let v : E := s • f
  have huv : ⟪u, v⟫_ℂ = 0 := by
    simp [u, v, hef, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul]
  have hpyth :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv
  have hnormu : ‖u‖ = r := by
    simp [u, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hnormv : ‖v‖ = s := by
    simp [v, norm_smul, hf, Real.norm_eq_abs, abs_of_nonneg hs]
  have hsumSq : ‖u + v‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [pow_two, hpyth, hnormu, hnormv]
    ring
  have hnormsum : ‖u + v‖ = Real.sqrt (r ^ 2 + s ^ 2) := by
    calc
      ‖u + v‖ = Real.sqrt (‖u + v‖ ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (u + v))]
      _ = Real.sqrt (r ^ 2 + s ^ 2) := by rw [hsumSq]
  have hinv := unitaryInvariant_implies_equalNormInvariant
    w hunitary htransitive
  have htargetNorm :
      ‖Real.sqrt (r ^ 2 + s ^ 2) • e‖ = ‖u + v‖ := by
    simp [norm_smul, he, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hnormsum]
  have hradial := hinv (u + v)
    (Real.sqrt (r ^ 2 + s ^ 2) • e) htargetNorm.symm
  have hnorms : ‖s • e‖ = s := by
    simp [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hs]
  have hvs : ‖v‖ = ‖s • e‖ := by
    rw [hnormv, hnorms]
  have hradialv := hinv v (s • e) hvs
  calc
    abstractNonnegativeRadialProfile w e
        (Real.sqrt (r ^ 2 + s ^ 2)) =
        w (Real.sqrt (r ^ 2 + s ^ 2) • e) := by
          exact abstractNonnegativeRadialProfile_of_nonneg
            w e _ (Real.sqrt_nonneg _)
    _ = w (u + v) := hradial.symm
    _ = w u + w v := horthAdd u v huv
    _ = abstractNonnegativeRadialProfile w e r +
          abstractNonnegativeRadialProfile w e s := by
          rw [abstractNonnegativeRadialProfile_of_nonneg w e r hr,
            abstractNonnegativeRadialProfile_of_nonneg w e s hs]
          change w u + w v = w (r • e) + w (s • e)
          rw [hradialv]
          rfl

/-- Abstract Theorem 8.14: if the unitary group is transitive on norm
spheres and an orthogonal unit direction is available, then every
nonnegative, normalized, unitary-invariant weight that is additive
on orthogonal branches is the squared Hilbert norm. -/
theorem abstract_unitaryInvariant_branchWeight_eq_normSq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0)
    (htransitive : ∀ x y : E, ‖x‖ = ‖y‖ →
      ∃ U : E ≃ₗᵢ[ℂ] E, U x = y)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (horthAdd : ∀ x y : E, ⟪x, y⟫_ℂ = 0 →
      w (x + y) = w x + w y)
    (hnormalized : w e = 1)
    (hnonneg : ∀ x, 0 ≤ w x) :
    ∀ x : E, w x = ‖x‖ ^ 2 := by
  let g := abstractNonnegativeRadialProfile w e
  have hadd := abstractRadialProfile_orthogonal_add
    w e f he hf hef htransitive hunitary horthAdd
  have hone : g 1 = 1 := by
    simp [g, abstractNonnegativeRadialProfile,
      max_eq_right (show 0 ≤ (1 : ℝ) by norm_num), hnormalized]
  have hprofile_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    exact hnonneg ((max 0 r : ℝ) • e)
  have hquadratic : ∀ r : ℝ, 0 ≤ r → g r = r ^ 2 := by
    intro r hr
    exact radialBranchProfile_eq_sq g hadd hone hprofile_nonneg r hr
  have hinv := unitaryInvariant_implies_equalNormInvariant
    w hunitary htransitive
  intro x
  calc
    w x = radialBranchProfile w e ‖x‖₊ :=
      radialBranchWeight_factorization w e he hinv x
    _ = g ‖x‖ := by
      simp [g, radialBranchProfile,
        abstractNonnegativeRadialProfile,
        max_eq_right (norm_nonneg x)]
    _ = ‖x‖ ^ 2 := hquadratic ‖x‖ (norm_nonneg x)


/-- Finite-dimensional Theorem 8.14 with unitary transitivity
discharged by the explicit finite-dimensional extension theorem.
The orthogonal unit direction is retained as a geometric witness;
the theorem does not assume the radial functional equation. -/
theorem finiteDimensional_unitaryInvariant_branchWeight_eq_normSq_with_orthogonal_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (horthAdd : ∀ x y : E, ⟪x, y⟫_ℂ = 0 →
      w (x + y) = w x + w y)
    (hnormalized : w e = 1)
    (hnonneg : ∀ x, 0 ≤ w x) :
    ∀ x : E, w x = ‖x‖ ^ 2 := by
  exact abstract_unitaryInvariant_branchWeight_eq_normSq
    w e f he hf hef
    finiteDimensional_unitary_transitive_on_norm_spheres
    hunitary horthAdd hnormalized hnonneg

end CRPCRD
