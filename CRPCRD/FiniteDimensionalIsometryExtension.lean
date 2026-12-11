import Mathlib

/-!
# Extension of local complex isometries in finite dimension

This module records the finite-dimensional extension theorem used in
the unitary-transitivity step of Theorem 8.14. Mathlib extends a
linear isometry defined on a subspace to a linear isometry of the
whole finite-dimensional inner-product space.

The result is an extension principle only: it does not construct the
initial isometry between the one-dimensional spans of arbitrary
equal-norm vectors, and it does not address infinite-dimensional
Hilbert spaces.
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
  let e : E ≃ₗ[ℂ] E :=
    LinearEquiv.ofBijective L.extend.toLinearMap
      ⟨L.extend.injective, LinearMap.surjective_of_injective L.extend.injective⟩
  exact e.isometryOfInner (fun x y => L.extend.inner_map_map x y)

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
    ⟪finiteDimensional_extendIsometryEquiv S L x,
      finiteDimensional_extendIsometryEquiv S L y⟫_ℂ = ⟪x, y⟫_ℂ := by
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

end CRPCRD
