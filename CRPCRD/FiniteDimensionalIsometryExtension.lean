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

end CRPCRD
