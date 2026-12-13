import Mathlib

/-!
# Extension of local complex isometries in finite dimension

This module records the finite-dimensional extension theorem used in
the unitary-transitivity step of Theorem 8.14. Mathlib extends a
linear isometry defined on a subspace to a linear isometry of the
whole finite-dimensional inner-product space.

The module also constructs the one-dimensional span isometry for
nonzero equal-norm vectors and combines it with the extension theorem
to prove transitivity of the full finite-dimensional unitary group on
each norm sphere. The infinite-dimensional case remains outside this
module.
-/

namespace CRPCRD

/-- A local complex-linear isometry into a finite-dimensional complex
inner-product space extends to a linear isometry of the whole space. -/
theorem finiteDimensional_localIsometry_extends
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ s : S, U s = L s := by
  exact ⟨L.extend, fun s => LinearIsometry.extend_apply L s⟩

/-- If a local isometry sends a specified vector to y, its
finite-dimensional extension sends that vector to y as well. -/
theorem finiteDimensional_isometry_extension_maps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E)
    (x y : E) (hx : x ∈ S) (hxy : L ⟨x, hx⟩ = y) :
    ∃ U : E →ₗᵢ[ℂ] E, U x = y := by
  refine ⟨L.extend, ?_⟩
  change L.extend (⟨x, hx⟩ : S) = y
  rw [LinearIsometry.extend_apply]
  exact hxy


/-- In finite dimension, the extended linear isometry is automatically
surjective and therefore upgrades to a linear isometric equivalence. -/
noncomputable def finiteDimensional_extendIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℂ] E := by
  exact LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)

/-- The equivalence extension agrees with the original local isometry. -/
theorem finiteDimensional_extendIsometryEquiv_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) (s : S) :
    finiteDimensional_extendIsometryEquiv S L s = L s := by
  change L.extend s = L s
  exact LinearIsometry.extend_apply L s

/-- The finite-dimensional extension equivalence preserves the inner
product, in addition to preserving norms. -/
theorem finiteDimensional_extendIsometryEquiv_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) (x y : E) :
    (inner (finiteDimensional_extendIsometryEquiv S L x)
      (finiteDimensional_extendIsometryEquiv S L y) : ℂ) = (inner x y : ℂ) := by
  exact (finiteDimensional_extendIsometryEquiv S L).inner_map_map x y


/-- The finite-dimensional extension equivalence preserves every norm. -/
theorem finiteDimensional_extendIsometryEquiv_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) (x : E) :
    ‖finiteDimensional_extendIsometryEquiv S L x‖ = ‖x‖ :=
  (finiteDimensional_extendIsometryEquiv S L).norm_map x

/-- The finite-dimensional extension equivalence is surjective. -/
theorem finiteDimensional_extendIsometryEquiv_surjective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) :
    Function.Surjective (finiteDimensional_extendIsometryEquiv S L) :=
  (finiteDimensional_extendIsometryEquiv S L).surjective

/-- The finite-dimensional extension equivalence is injective. -/
theorem finiteDimensional_extendIsometryEquiv_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (L : S →ₗᵢ[ℂ] E) :
    Function.Injective (finiteDimensional_extendIsometryEquiv S L) :=
  (finiteDimensional_extendIsometryEquiv S L).injective

/-- A zero vector is always mapped to itself by the identity isometry;
this settles the zero-norm branch of equal-norm transitivity. -/
theorem zeroVector_equalNorm_isometry
    {E : Type*} [NormedAddCommGroup E] :
    ∀ x : E, ‖x‖ = ‖(0 : E)‖ → x = 0 := by
  intro x hx
  exact norm_eq_zero.mp (by simpa using hx)


/-- The unique scalar coefficient of a vector in the complex span
of a nonzero vector. -/
noncomputable def spanSingletonCoefficient
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : E) (z : ℂ ∙ x) : ℂ :=
  Classical.choose (Submodule.mem_span_singleton.mp z.property)

theorem spanSingletonCoefficient_spec
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : E) (z : ℂ ∙ x) :
    spanSingletonCoefficient x z • x = z.1 :=
  Classical.choose_spec (Submodule.mem_span_singleton.mp z.property)

/-- The map c·x ↦ c·y is a complex-linear isometry between the
one-dimensional span of x and the ambient space whenever x and y
have equal norm and x is nonzero. -/
noncomputable def spanSingletonLinearIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (hx : x ≠ 0) (hxy : ‖x‖ = ‖y‖) :
    (ℂ ∙ x) →ₗᵢ[ℂ] E where
  toFun z := spanSingletonCoefficient x z • y
  map_add' z w := by
    have hc : spanSingletonCoefficient x (z + w) =
        spanSingletonCoefficient x z + spanSingletonCoefficient x w := by
      apply (smul_left_injective ℂ hx)
      calc
        spanSingletonCoefficient x (z + w) • x = (z + w).1 :=
          spanSingletonCoefficient_spec x (z + w)
        _ = z.1 + w.1 := rfl
        _ = spanSingletonCoefficient x z • x +
              spanSingletonCoefficient x w • x := by
            rw [spanSingletonCoefficient_spec x z,
              spanSingletonCoefficient_spec x w]
        _ = (spanSingletonCoefficient x z +
              spanSingletonCoefficient x w) • x := by rw [add_smul]
    simp [hc, add_smul]
  map_smul' c z := by
    have hc : spanSingletonCoefficient x (c • z) =
        c * spanSingletonCoefficient x z := by
      apply (smul_left_injective ℂ hx)
      calc
        spanSingletonCoefficient x (c • z) • x = (c • z).1 :=
          spanSingletonCoefficient_spec x (c • z)
        _ = c • z.1 := rfl
        _ = c • (spanSingletonCoefficient x z • x) := by
          rw [spanSingletonCoefficient_spec x z]
        _ = (c * spanSingletonCoefficient x z) • x := by rw [mul_smul]
    simp [hc, mul_smul]
  norm_map' z := by
    change ‖spanSingletonCoefficient x z • y‖ = ‖(z : E)‖
    rw [← spanSingletonCoefficient_spec x z, norm_smul, norm_smul, ← hxy]

/-- A local isometry between one-dimensional spans extends to a
global complex-linear isometric equivalence in finite dimension. -/
noncomputable def finiteDimensional_equalNorm_unitary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (x y : E) (hx : x ≠ 0) (hxy : ‖x‖ = ‖y‖) :
    E ≃ₗᵢ[ℂ] E :=
  finiteDimensional_extendIsometryEquiv (ℂ ∙ x)
    (spanSingletonLinearIsometry x y hx hxy)

/-- The finite-dimensional unitary extension sends x to y. -/
theorem finiteDimensional_equalNorm_unitary_maps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (x y : E) (hx : x ≠ 0) (hxy : ‖x‖ = ‖y‖) :
    finiteDimensional_equalNorm_unitary x y hx hxy x = y := by
  have hxmem : x ∈ ℂ ∙ x := Submodule.mem_span_singleton_self x
  have hcoeff :
      spanSingletonCoefficient x ⟨x, hxmem⟩ = 1 := by
    apply (smul_left_injective ℂ hx)
    simpa using spanSingletonCoefficient_spec x ⟨x, hxmem⟩
  change (finiteDimensional_extendIsometryEquiv (ℂ ∙ x)
    (spanSingletonLinearIsometry x y hx hxy))
      (⟨x, hxmem⟩ : ℂ ∙ x) = y
  rw [finiteDimensional_extendIsometryEquiv_apply]
  simp [spanSingletonLinearIsometry, hcoeff]

/-- In a finite-dimensional complex inner-product space, the unitary
group acts transitively on every norm sphere, including the zero
sphere. This discharges the transitivity premise used in the
unitary-invariant radial reduction of Theorem 8.14. -/
theorem finiteDimensional_unitary_transitive_on_norm_spheres
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (x y : E) (hxy : ‖x‖ = ‖y‖) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U x = y := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := norm_eq_zero.mp (by simpa using hxy.symm)
    exact ⟨LinearIsometryEquiv.refl ℂ E, by simp [hy]⟩
  · exact ⟨finiteDimensional_equalNorm_unitary x y hx hxy,
      finiteDimensional_equalNorm_unitary_maps x y hx hxy⟩

end CRPCRD
