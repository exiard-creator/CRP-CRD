import Mathlib
import CRPCRD.FiniteGeneralQuantumMeasurement
import CRPCRD.FiniteDimensionalIsometryExtension

/-!
# Linear-isometric form of the finite Naimark lift

This module upgrades the outcome-labelled square-root Kraus amplitude
family to a bundled complex-linear isometry between finite-dimensional
Euclidean Hilbert spaces. The codomain is the direct sum indexed by
(outcome, system coordinate), represented by a EuclideanSpace.

The existing finite-dimensional local-isometry extension theorem is
imported for the finite-dimensional extension step. The fixed input
sector is now embedded explicitly, its image is a submodule, and the
Naimark lift is restricted to a local isometry on that image. The
global unitary extension and its compression statement remain future
steps. No infinite-dimensional result is included. This code has not
been verified by the pinned Lean build.
-/

namespace CRPCRD

open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The linear map whose (k,i)-coordinate is the i-coordinate of
the square-root Kraus amplitude Kₖψ. -/
def finiteGeneralNaimarkLinearMap
    (M : FiniteGeneralPOVM ι κ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toFun ψ :=
    (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).symm
      (fun ki =>
        (finiteGeneralPOVMKraus M ki.1 *ᵥ
          (WithLp.equiv 2 (fun _ : ι => ℂ) ψ)) ki.2)
  map_add' ψ φ := by
    apply (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).injective
    funext ki
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    apply (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).injective
    funext ki
    simp [Matrix.mulVec_smul]

/-- The finite general Naimark lift is a complex-linear isometry
into the outcome-labelled direct-sum Hilbert space. -/
def finiteGeneralNaimarkLinearIsometry
    (M : FiniteGeneralPOVM ι κ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toLinearMap := finiteGeneralNaimarkLinearMap M
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h := finiteGeneralNaimarkLift_normSq M
      (WithLp.equiv 2 (fun _ : ι => ℂ) ψ)
    simpa [finiteGeneralNaimarkLift, finiteGeneralPOVMKraus,
      Matrix.mulVec, dotProduct, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Finset.sum_prod_type'] using h


/-- The compression of the outcome-labelled Naimark isometry to
pointer sector k is the original POVM effect: Kₖ†Kₖ = Eₖ. -/
theorem finiteGeneralNaimarkKraus_compression
    (M : FiniteGeneralPOVM ι κ) (k : κ) :
    (finiteGeneralPOVMKraus M k)ᴴ *
      finiteGeneralPOVMKraus M k = M.effects k := by
  rw [(M.effects_positive k).sqrt.isHermitian,
    (M.effects_positive k).sqrt_mul_self]

/-- The Naimark map preserves inner products, not only norms. -/
theorem finiteGeneralNaimarkLinearIsometry_inner
    (M : FiniteGeneralPOVM ι κ)
    (ψ φ : EuclideanSpace ℂ ι) :
    inner (finiteGeneralNaimarkLinearIsometry M ψ)
      (finiteGeneralNaimarkLinearIsometry M φ) = inner ψ φ :=
  (finiteGeneralNaimarkLinearIsometry M).inner_map_map ψ φ

/-- Once the input sector has been embedded as a submodule of the
enlarged Hilbert space and its restricted Naimark map is packaged as
a local isometry, the existing finite-dimensional extension theorem
extends that local isometry to the whole enlarged space. -/
theorem finiteGeneralNaimark_local_extension_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    (S : Submodule ℂ H) (L : S →ₗᵢ[ℂ] H) :
    ∃ U : H →ₗᵢ[ℂ] H, ∀ s : S, U s = L s :=
  finiteDimensional_localIsometry_extends S L

end



/-!
## Fixed-sector input embedding and local Naimark isometry

The input is embedded into a chosen pointer sector of the enlarged
outcome-labelled space. Its range is treated as a submodule, and the
Naimark isometry is transported back along the resulting isometric
equivalence. This section is a formal construction only; it has not
been checked by the pinned Lean build.
-/

/-- The linear embedding of the input into the fixed pointer sector
labelled by k₀. -/
def finiteGeneralNaimarkFixedSectorMap
    (k₀ : κ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toFun ψ :=
    (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).symm
      (fun ki =>
        if ki.1 = k₀ then
          (WithLp.equiv 2 (fun _ : ι => ℂ) ψ) ki.2
        else 0)
  map_add' ψ φ := by
    apply (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).injective
    funext ki
    by_cases h : ki.1 = k₀ <;> simp [h, Pi.add_apply]
  map_smul' c ψ := by
    apply (WithLp.equiv 2 (fun _ : κ × ι => ℂ)).injective
    funext ki
    by_cases h : ki.1 = k₀ <;> simp [h]

/-- The fixed-sector embedding preserves norms. -/
theorem finiteGeneralNaimarkFixedSectorMap_norm
    (k₀ : κ) (ψ : EuclideanSpace ℂ ι) :
    ‖finiteGeneralNaimarkFixedSectorMap (ι := ι) (κ := κ) k₀ ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [finiteGeneralNaimarkFixedSectorMap, Finset.sum_prod_type',
    Finset.sum_ite_irrel]

/-- The fixed-sector input embedding as a bundled linear isometry. -/
def finiteGeneralNaimarkFixedSectorEmbedding
    (k₀ : κ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toLinearMap := finiteGeneralNaimarkFixedSectorMap k₀
  norm_map' ψ := finiteGeneralNaimarkFixedSectorMap_norm k₀ ψ

/-- The image of the fixed-sector embedding, as a subspace of the
enlarged apparatus Hilbert space. -/
def finiteGeneralNaimarkInputSector
    (k₀ : κ) : Submodule ℂ (EuclideanSpace ℂ (κ × ι)) :=
  LinearMap.range
    (finiteGeneralNaimarkFixedSectorEmbedding (ι := ι) (κ := κ) k₀).toLinearMap

/-- The fixed-sector embedding, with codomain restricted to its
image subspace. -/
def finiteGeneralNaimarkInputSectorMap
    (k₀ : κ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ]
      finiteGeneralNaimarkInputSector (ι := ι) (κ := κ) k₀ where
  toLinearMap :=
    (finiteGeneralNaimarkFixedSectorEmbedding
      (ι := ι) (κ := κ) k₀).toLinearMap.codRestrict
        (finiteGeneralNaimarkInputSector (ι := ι) (κ := κ) k₀)
        (by
          intro ψ
          exact ⟨ψ, rfl⟩)
  norm_map' ψ :=
    (finiteGeneralNaimarkFixedSectorEmbedding
      (ι := ι) (κ := κ) k₀).norm_map ψ

/-- The input space is linearly isometric to the fixed-sector image
subspace. -/
noncomputable def finiteGeneralNaimarkInputSectorEquiv
    (k₀ : κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ]
      finiteGeneralNaimarkInputSector (ι := ι) (κ := κ) k₀ :=
  LinearIsometryEquiv.ofSurjective
    (finiteGeneralNaimarkInputSectorMap (ι := ι) (κ := κ) k₀)
    (by
      rintro ⟨x, hx⟩
      rcases hx with ⟨ψ, rfl⟩
      exact ⟨ψ, rfl⟩)

/-- The local isometry from the embedded input sector to the full
Naimark lift. On an embedded vector it agrees exactly with the
outcome-labelled Naimark map. -/
def finiteGeneralNaimarkInputSectorLocalIsometry
    (M : FiniteGeneralPOVM ι κ) (k₀ : κ) :
    finiteGeneralNaimarkInputSector (ι := ι) (κ := κ) k₀ →ₗᵢ[ℂ]
      EuclideanSpace ℂ (κ × ι) :=
  (finiteGeneralNaimarkLinearIsometry M).comp
    (finiteGeneralNaimarkInputSectorEquiv
      (ι := ι) (κ := κ) k₀).symm.toLinearIsometry

/-- The local isometry sends the fixed-sector embedding of ψ to
its Naimark lift. -/
theorem finiteGeneralNaimarkInputSectorLocalIsometry_apply
    (M : FiniteGeneralPOVM ι κ) (k₀ : κ)
    (ψ : EuclideanSpace ℂ ι) :
    finiteGeneralNaimarkInputSectorLocalIsometry M k₀
      ⟨finiteGeneralNaimarkFixedSectorEmbedding
        (ι := ι) (κ := κ) k₀ ψ,
        ⟨ψ, rfl⟩⟩ =
      finiteGeneralNaimarkLinearIsometry M ψ := by
  simp [finiteGeneralNaimarkInputSectorLocalIsometry,
    finiteGeneralNaimarkInputSectorEquiv,
    finiteGeneralNaimarkInputSectorMap]

end CRPCRD
