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
imported and its applicability to a local isometry of an enlarged
space is recorded as the next construction step. The present module
does not yet construct the embedded input-sector subspace inside the
enlarged space, so it does not claim a completed unitary extension.
No infinite-dimensional result is included. This code has not been
verified by the pinned Lean build.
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

end CRPCRD
