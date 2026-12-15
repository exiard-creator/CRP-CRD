import Mathlib
import CRPCRD.AbstractBranchWeightEquation
import CRPCRD.AbstractBranchWeightQuadratic
import CRPCRD.AbstractRadialBranchWeight
import CRPCRD.FiniteDimensionalOrthogonalUnit

/-!
# Finite-dimensional quadratic branch-weight theorem

This module combines finite-dimensional unitary transitivity,
radial factorization, and the squared-radius additive equation. It
proves the quadratic weight formula in a finite-dimensional complex
inner-product space. The final theorem derives the required
orthogonal unit direction from the dimension-at-least-two hypothesis,
so the theorem's input data do not include an auxiliary orthogonal
vector.
-/

open scoped InnerProductSpace

namespace CRPCRD

/-- Extend the radial profile to all real inputs by clamping negative
radii to zero. On nonnegative inputs this is the ordinary radial
profile. -/
noncomputable def finiteDimensionalNonnegativeRadialProfile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E → ℝ) (e : E) (r : ℝ) : ℝ :=
  w ((max 0 r : ℝ) • e)

/-- For nonnegative radii, the clamped profile is the ordinary
evaluation on the corresponding scalar multiple. -/
theorem finiteDimensionalNonnegativeRadialProfile_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E → ℝ) (e : E) (r : ℝ) (hr : 0 ≤ r) :
    finiteDimensionalNonnegativeRadialProfile w e r =
      w (r • e) := by
  simp [finiteDimensionalNonnegativeRadialProfile, max_eq_right hr]

/-- Orthogonal additivity and unitary invariance force the radial
profile to satisfy the Pythagorean functional equation, provided a
unit vector orthogonal to the reference direction is available. -/
theorem finiteDimensional_radialProfile_orthogonal_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (w : E → ℝ) (e f : E)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (horthAdd : ∀ x y : E, ⟪x, y⟫_ℂ = 0 →
      w (x + y) = w x + w y) :
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      finiteDimensionalNonnegativeRadialProfile w e
          (Real.sqrt (r ^ 2 + s ^ 2)) =
        finiteDimensionalNonnegativeRadialProfile w e r +
          finiteDimensionalNonnegativeRadialProfile w e s := by
  intro r s hr hs
  let u : E := r • e
  let v : E := s • f
  have huv : ⟪u, v⟫_ℂ = 0 := by
    simp [u, v, hef, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv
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
  have hinv := finiteDimensional_unitaryInvariant_implies_equalNormInvariant
    w hunitary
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
    finiteDimensionalNonnegativeRadialProfile w e
        (Real.sqrt (r ^ 2 + s ^ 2)) =
        w (Real.sqrt (r ^ 2 + s ^ 2) • e) := by
          exact finiteDimensionalNonnegativeRadialProfile_of_nonneg
            w e _ (Real.sqrt_nonneg _)
    _ = w (u + v) := hradial.symm
    _ = w u + w v := horthAdd u v huv
    _ = finiteDimensionalNonnegativeRadialProfile w e r +
          finiteDimensionalNonnegativeRadialProfile w e s := by
          rw [finiteDimensionalNonnegativeRadialProfile_of_nonneg
            w e r hr, finiteDimensionalNonnegativeRadialProfile_of_nonneg
            w e s hs]
          change w u + w v = w (r • e) + w (s • e)
          rw [hradialv]

/-- Finite-dimensional version of Theorem 8.14 with the orthogonal
unit direction stated as explicit data. A unitary-invariant,
nonnegative, normalized weight that is additive on orthogonal pairs
must equal the squared norm. -/
theorem finiteDimensional_unitaryInvariant_branchWeight_eq_normSq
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
    ∀ x : E, w x = ‖x‖ ^ 2 :=
  abstract_unitaryInvariant_branchWeight_eq_normSq
    w e f he hf hef
    finiteDimensional_unitary_transitive_on_norm_spheres
    hunitary horthAdd hnormalized hnonneg


/-- Finite-dimensional complex Hilbert-space form of Theorem 8.14.
The dimension bound itself supplies the required orthogonal unit
direction, so no auxiliary vector needs to be provided. -/
theorem finiteDimensional_unitaryInvariant_branchWeight_eq_normSq_of_dim_ge_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (w : E → ℝ) (e : E)
    (he : ‖e‖ = 1)
    (hdim : 2 ≤ Module.finrank ℂ E)
    (hunitary : ∀ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, w (U x) = w x)
    (horthAdd : ∀ x y : E, ⟪x, y⟫_ℂ = 0 →
      w (x + y) = w x + w y)
    (hnormalized : w e = 1)
    (hnonneg : ∀ x, 0 ≤ w x) :
    ∀ x : E, w x = ‖x‖ ^ 2 := by
  obtain ⟨f, hf, hef⟩ :=
    exists_unit_orthogonal_vector e he
      (show 2 ≤ Module.finrank ℂ E from hdim)
  exact finiteDimensional_unitaryInvariant_branchWeight_eq_normSq
    w e f he hf hef hunitary horthAdd hnormalized hnonneg

end CRPCRD
