import Mathlib
import CRPCRD.FiniteGeneralQuantumMeasurement
import CRPCRD.FiniteDimensionalIsometryExtension
import CRPCRD.FiniteGeneralKrausInstrument

/-!
# Linear-isometric form of the finite Naimark lift

This module upgrades the outcome-labelled square-root Kraus amplitude
family to a bundled complex-linear isometry between finite-dimensional
Euclidean Hilbert spaces. The codomain is the direct sum indexed by
(outcome, system coordinate), represented by a EuclideanSpace.

The existing finite-dimensional local-isometry extension theorem is
used for the finite-dimensional extension step. The fixed input
sector is embedded explicitly, its image is a submodule, and the
Naimark lift is restricted to a local isometry on that image. The
later sections construct global unitary extensions on the enlarged
finite apparatus spaces and record the corresponding compression
identities. No infinite-dimensional result is included. This code
has not been verified by the pinned Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem finiteGeneralNaimarkVector_normSq
    (v : ι → ℂ) :
    ∑ i, ‖v i‖ ^ 2 =
      Complex.re (dotProduct (star v) v) := by
  calc
    ∑ i, ‖v i‖ ^ 2 = ∑ i, Complex.normSq (v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_two, Complex.norm_mul_self_eq_normSq]
    _ = ∑ i, Complex.re (star (v i) * v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa using congrArg Complex.re
        (Complex.normSq_eq_conj_mul_self (z := v i))
    _ = Complex.re (dotProduct (star v) v) := by
      rw [dotProduct, Complex.re_sum]
      rfl

private theorem finiteGeneralNaimark_dotProduct_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (u : ι → ℂ) (f : α → ι → ℂ) :
    u ⬝ᵥ (∑ a, f a) = ∑ a, u ⬝ᵥ f a := by
  classical
  simp only [dotProduct, Finset.sum_apply]
  calc
    (∑ i, u i * (∑ a, f a i)) =
        ∑ i, ∑ a, u i * f a i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
    _ = ∑ a, ∑ i, u i * f a i := by
          rw [Finset.sum_comm]
    _ = ∑ a, u ⬝ᵥ f a := by rfl

private theorem finiteGeneralNaimark_sum_mulVec
    {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → Matrix ι ι ℂ) (v : ι → ℂ) :
    (∑ a, A a) *ᵥ v = ∑ a, A a *ᵥ v := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
  calc
    (∑ j, (∑ a, A a i j) * v j) =
        ∑ j, ∑ a, A a i j * v j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
    _ = ∑ a, ∑ j, A a i j * v j := by
          rw [Finset.sum_comm]

/-- The linear map whose (k,i)-coordinate is the i-coordinate of
the square-root Kraus amplitude Kₖψ. -/
def finiteGeneralNaimarkLinearMap
    (M : FiniteGeneralPOVM ι κ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (κ × ι) where
  toFun ψ :=
    (WithLp.equiv 2 (κ × ι → ℂ)).symm
      (fun ki =>
        (finiteGeneralPOVMKraus M ki.1 *ᵥ
          (WithLp.equiv 2 (ι → ℂ) ψ)) ki.2)
  map_add' ψ φ := by
    classical
    apply (WithLp.equiv 2 (κ × ι → ℂ)).injective
    funext ki
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    classical
    apply (WithLp.equiv 2 (κ × ι → ℂ)).injective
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
    let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) ψ
    have htotal :
        (∑ k, ∑ i, ‖finiteGeneralNaimarkLift M v k i‖ ^ 2) =
          ∑ i, ‖v i‖ ^ 2 := by
      calc
        (∑ k, ∑ i, ‖finiteGeneralNaimarkLift M v k i‖ ^ 2) =
            ∑ k, Complex.re
              (dotProduct (star (finiteGeneralNaimarkLift M v k))
                (finiteGeneralNaimarkLift M v k)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  exact finiteGeneralNaimarkVector_normSq
                    (finiteGeneralNaimarkLift M v k)
        _ = Complex.re (dotProduct (star v) v) :=
          finiteGeneralNaimarkLift_normSq M v
        _ = ∑ i, ‖v i‖ ^ 2 :=
          (finiteGeneralNaimarkVector_normSq v).symm
    simpa [v, finiteGeneralNaimarkLinearMap,
      finiteGeneralNaimarkLift, Fintype.sum_prod_type] using htotal


/-- The compression of the outcome-labelled Naimark isometry to
pointer sector k is the original POVM effect: Kₖ†Kₖ = Eₖ. -/
theorem finiteGeneralNaimarkKraus_compression
    (M : FiniteGeneralPOVM ι κ) (k : κ) :
    (finiteGeneralPOVMKraus M k)ᴴ *
      finiteGeneralPOVMKraus M k = M.effects k := by
  change (M.effects_positive k).sqrtᴴ *
      (M.effects_positive k).sqrt = M.effects k
  rw [(M.effects_positive k).posSemidef_sqrt.isHermitian.eq,
    (M.effects_positive k).sqrt_mul_self]

/-- The Naimark map preserves inner products, not only norms. -/
theorem finiteGeneralNaimarkLinearIsometry_inner
    (M : FiniteGeneralPOVM ι κ)
    (ψ φ : EuclideanSpace ℂ ι) :
    inner (𝕜 := ℂ)
      (finiteGeneralNaimarkLinearIsometry M ψ :
        EuclideanSpace ℂ (κ × ι))
      (finiteGeneralNaimarkLinearIsometry M φ :
        EuclideanSpace ℂ (κ × ι)) =
      inner (𝕜 := ℂ) (ψ : EuclideanSpace ℂ ι)
        (φ : EuclideanSpace ℂ ι) := by
  exact (finiteGeneralNaimarkLinearIsometry M).inner_map_map ψ φ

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

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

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
    (WithLp.equiv 2 (κ × ι → ℂ)).symm
      (fun ki =>
        if ki.1 = k₀ then
          (WithLp.equiv 2 (ι → ℂ) ψ) ki.2
        else 0)
  map_add' ψ φ := by
    apply (WithLp.equiv 2 (κ × ι → ℂ)).injective
    funext ki
    by_cases h : ki.1 = k₀ <;> simp [h, Pi.add_apply]
  map_smul' c ψ := by
    apply (WithLp.equiv 2 (κ × ι → ℂ)).injective
    funext ki
    by_cases h : ki.1 = k₀ <;> simp [h]

/-- The fixed-sector embedding preserves norms. -/
theorem finiteGeneralNaimarkFixedSectorMap_norm
    (k₀ : κ) (ψ : EuclideanSpace ℂ ι) :
    ‖finiteGeneralNaimarkFixedSectorMap (ι := ι) (κ := κ) k₀ ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ k : κ, ∑ i : ι,
      ‖if k = k₀ then (WithLp.equiv 2 (ι → ℂ) ψ) i else 0‖ ^ 2) =
    ∑ i : ι, ‖(WithLp.equiv 2 (ι → ℂ) ψ) i‖ ^ 2
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k hk hne
    simp [hne]
  · simp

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
  change finiteGeneralNaimarkLinearIsometry M
    ((finiteGeneralNaimarkInputSectorEquiv
      (ι := ι) (κ := κ) k₀).symm
      (finiteGeneralNaimarkInputSectorMap
        (ι := ι) (κ := κ) k₀ ψ)) =
    finiteGeneralNaimarkLinearIsometry M ψ
  congr 1
  exact (finiteGeneralNaimarkInputSectorEquiv
    (ι := ι) (κ := κ) k₀).symm_apply_apply ψ

end

end CRPCRD



/-!
## Global unitary extension and compression

The finite-dimensional local Naimark isometries are extended to
linear isometric equivalences of the complete apparatus spaces.
These equivalences are the finite-dimensional unitary dilations.
The multi-Kraus construction retains both the outcome and Kraus
labels in the apparatus coordinate.
-/

namespace CRPCRD

open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Apply the local-isometry extension theorem and upgrade its
finite-dimensional isometry to a unitary equivalence. -/
noncomputable def finiteGeneralNaimarkUnitaryExtension
    (M : FiniteGeneralPOVM ι κ) (k₀ : κ) :
    {U : EuclideanSpace ℂ (κ × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ι) //
      ∀ s : finiteGeneralNaimarkInputSector
        (ι := ι) (κ := κ) k₀,
        U s = finiteGeneralNaimarkInputSectorLocalIsometry M k₀ s} := by
  let S := finiteGeneralNaimarkInputSector (ι := ι) (κ := κ) k₀
  let L := finiteGeneralNaimarkInputSectorLocalIsometry M k₀
  let hExt := finiteDimensional_localIsometry_extends S L
  let U := Classical.choose hExt
  exact ⟨LinearIsometryEquiv.ofSurjective U
    (LinearMap.surjective_of_injective U.injective),
    fun s => by
      change U s = L s
      exact Classical.choose_spec hExt s⟩

/-- The global unitary extension of the POVM Naimark local isometry. -/
noncomputable def finiteGeneralNaimarkUnitary
    (M : FiniteGeneralPOVM ι κ) (k₀ : κ) :
    EuclideanSpace ℂ (κ × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ι) :=
  (finiteGeneralNaimarkUnitaryExtension M k₀).1

/-- On the embedded input subspace, the global unitary agrees with
the outcome-labelled Naimark lift. -/
theorem finiteGeneralNaimarkUnitary_agrees_on_input
    (M : FiniteGeneralPOVM ι κ) (k₀ : κ)
    (ψ : EuclideanSpace ℂ ι) :
    finiteGeneralNaimarkUnitary M k₀
      (finiteGeneralNaimarkFixedSectorEmbedding
        (ι := ι) (κ := κ) k₀ ψ) =
      finiteGeneralNaimarkLinearIsometry M ψ := by
  calc
    finiteGeneralNaimarkUnitary M k₀
        (finiteGeneralNaimarkFixedSectorEmbedding
          (ι := ι) (κ := κ) k₀ ψ) =
        finiteGeneralNaimarkInputSectorLocalIsometry M k₀
          ⟨finiteGeneralNaimarkFixedSectorEmbedding
            (ι := ι) (κ := κ) k₀ ψ, ⟨ψ, rfl⟩⟩ :=
      (finiteGeneralNaimarkUnitaryExtension M k₀).2
        ⟨finiteGeneralNaimarkFixedSectorEmbedding
          (ι := ι) (κ := κ) k₀ ψ, ⟨ψ, rfl⟩⟩
    _ = finiteGeneralNaimarkLinearIsometry M ψ :=
      finiteGeneralNaimarkInputSectorLocalIsometry_apply M k₀ ψ

/-- Every coordinate of the POVM unitary output in pointer sector k
is the corresponding square-root Kraus amplitude. -/
theorem finiteGeneralNaimarkUnitary_coordinate
    (M : FiniteGeneralPOVM ι κ) (k₀ k : κ)
    (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (WithLp.equiv 2 (κ × ι → ℂ)
      (finiteGeneralNaimarkUnitary M k₀
        (finiteGeneralNaimarkFixedSectorEmbedding
          (ι := ι) (κ := κ) k₀ ψ))) (k, i) =
      (finiteGeneralPOVMKraus M k *ᵥ
        (WithLp.equiv 2 (ι → ℂ) ψ)) i := by
  rw [finiteGeneralNaimarkUnitary_agrees_on_input]
  rfl

/-- Compression of the POVM unitary dilation to pointer sector k
recovers the original effect matrix. -/
theorem finiteGeneralNaimarkUnitary_compression
    (M : FiniteGeneralPOVM ι κ) (k₀ k : κ) :
    (finiteGeneralPOVMKraus M k)ᴴ *
      finiteGeneralPOVMKraus M k = M.effects k :=
  finiteGeneralNaimarkKraus_compression M k

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The linear multi-Kraus Naimark amplitude map. The apparatus
coordinates are labelled by outcome, Kraus branch, and system index. -/
def finiteGeneralKrausInstrumentNaimarkLinearMap
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α)) :
    EuclideanSpace ℂ ι →ₗ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) where
  toFun ψ :=
    (WithLp.equiv 2 ((κ × α) × ι → ℂ)).symm
      (fun kai =>
        (M.operators kai.1.1 kai.1.2 *ᵥ
          (WithLp.equiv 2 (ι → ℂ) ψ)) kai.2)
  map_add' ψ φ := by
    classical
    apply (WithLp.equiv 2 ((κ × α) × ι → ℂ)).injective
    funext kai
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    classical
    apply (WithLp.equiv 2 ((κ × α) × ι → ℂ)).injective
    funext kai
    simp [Matrix.mulVec_smul]

/-- Completeness of all Kraus branches makes the multi-Kraus
amplitude map an isometry. -/
def finiteGeneralKrausInstrumentNaimarkLinearIsometry
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α)) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) where
  toLinearMap := finiteGeneralKrausInstrumentNaimarkLinearMap M
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) ψ
    have hbranch (k : κ) (a : α) :
        ∑ i, ‖(M.operators k a *ᵥ v) i‖ ^ 2 =
          Complex.re (dotProduct (star v)
            (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
      calc
        ∑ i, ‖(M.operators k a *ᵥ v) i‖ ^ 2 =
            Complex.re (dotProduct
              (star (M.operators k a *ᵥ v))
              (M.operators k a *ᵥ v)) :=
          finiteGeneralNaimarkVector_normSq _
        _ = Complex.re (dotProduct (star v)
            (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
                Matrix.mulVec_mulVec]
    have hsumVec :
        (∑ k, ∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v =
          ∑ k, ∑ a, (((M.operators k a)ᴴ * M.operators k a) *ᵥ v) := by
      calc
        (∑ k, ∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v =
            ∑ k, (∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v := by
              exact finiteGeneralNaimark_sum_mulVec
                (fun k => ∑ a, (M.operators k a)ᴴ * M.operators k a) v
        _ = ∑ k, ∑ a, ((M.operators k a)ᴴ * M.operators k a) *ᵥ v := by
              apply Finset.sum_congr rfl
              intro k hk
              exact finiteGeneralNaimark_sum_mulVec
                (fun a => (M.operators k a)ᴴ * M.operators k a) v
    have hquadSum :
        (∑ k, ∑ a, Complex.re (dotProduct (star v)
          (((M.operators k a)ᴴ * M.operators k a) *ᵥ v))) =
          Complex.re (dotProduct (star v)
            ((∑ k, ∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
      calc
        (∑ k, ∑ a, Complex.re (dotProduct (star v)
            (((M.operators k a)ᴴ * M.operators k a) *ᵥ v))) =
          ∑ k, Complex.re (∑ a, dotProduct (star v)
            (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [← Complex.re_sum]
        _ = Complex.re (∑ k, ∑ a, dotProduct (star v)
            (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
              rw [← Complex.re_sum]
        _ = Complex.re (dotProduct (star v)
            ((∑ k, ∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
              congr 1
              rw [hsumVec, finiteGeneralNaimark_dotProduct_sum]
              apply Finset.sum_congr rfl
              intro k hk
              exact (finiteGeneralNaimark_dotProduct_sum
                (star v) (fun a => ((M.operators k a)ᴴ *
                  M.operators k a) *ᵥ v)).symm
    have htotal :
        (∑ k, ∑ a, ∑ i, ‖(M.operators k a *ᵥ v) i‖ ^ 2) =
          ∑ i, ‖v i‖ ^ 2 := by
      calc
        (∑ k, ∑ a, ∑ i, ‖(M.operators k a *ᵥ v) i‖ ^ 2) =
            ∑ k, ∑ a, Complex.re (dotProduct (star v)
              (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
                apply Finset.sum_congr rfl
                intro k hk
                apply Finset.sum_congr rfl
                intro a ha
                exact hbranch k a
        _ = Complex.re (dotProduct (star v)
            ((∑ k, ∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) :=
          hquadSum
        _ = ∑ i, ‖v i‖ ^ 2 := by
          rw [M.completeness, Matrix.one_mulVec]
          exact (finiteGeneralNaimarkVector_normSq v).symm
    simp only [Fintype.sum_prod_type]
    change (∑ k : κ, ∑ a : α, ∑ i : ι,
        ‖(M.operators k a *ᵥ v) i‖ ^ 2) =
      ∑ i : ι, ‖v i‖ ^ 2
    exact htotal

/-- Fixed-label embedding of the input into one outcome and one
Kraus pointer sector of the multi-Kraus apparatus space. -/
def finiteGeneralKrausInstrumentFixedSectorMap
    (k₀ : κ) (a₀ : α) :
    EuclideanSpace ℂ ι →ₗ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) where
  toFun ψ :=
    (WithLp.equiv 2 ((κ × α) × ι → ℂ)).symm
      (fun kai =>
        if kai.1.1 = k₀ ∧ kai.1.2 = a₀ then
          (WithLp.equiv 2 (ι → ℂ) ψ) kai.2
        else 0)
  map_add' ψ φ := by
    classical
    apply (WithLp.equiv 2 ((κ × α) × ι → ℂ)).injective
    funext kai
    by_cases h : kai.1.1 = k₀ ∧ kai.1.2 = a₀ <;> simp [h]
  map_smul' c ψ := by
    classical
    apply (WithLp.equiv 2 ((κ × α) × ι → ℂ)).injective
    funext kai
    by_cases h : kai.1.1 = k₀ ∧ kai.1.2 = a₀ <;> simp [h]

/-- The multi-Kraus fixed-sector embedding preserves norms. -/
theorem finiteGeneralKrausInstrumentFixedSectorMap_norm
    (k₀ : κ) (a₀ : α) (ψ : EuclideanSpace ℂ ι) :
    ‖finiteGeneralKrausInstrumentFixedSectorMap
      (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fintype.sum_prod_type,
    finiteGeneralKrausInstrumentFixedSectorMap]
  change (∑ k : κ, ∑ a : α, ∑ i : ι,
      ‖if k = k₀ ∧ a = a₀ then
        (WithLp.equiv 2 (ι → ℂ) ψ) i else 0‖ ^ 2) =
    ∑ i : ι, ‖(WithLp.equiv 2 (ι → ℂ) ψ) i‖ ^ 2
  rw [Finset.sum_eq_single k₀]
  · rw [Finset.sum_eq_single a₀]
    · simp
    · intro a ha hne
      simp [hne]
    · simp
  · intro k hk hne
    simp [hne]
  · simp

/-- The fixed outcome/Kraus-sector embedding as a linear isometry. -/
def finiteGeneralKrausInstrumentFixedSectorEmbedding
    (k₀ : κ) (a₀ : α) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) where
  toLinearMap := finiteGeneralKrausInstrumentFixedSectorMap k₀ a₀
  norm_map' ψ :=
    finiteGeneralKrausInstrumentFixedSectorMap_norm k₀ a₀ ψ

/-- The image of the fixed outcome/Kraus sector as a submodule. -/
def finiteGeneralKrausInstrumentInputSector
    (k₀ : κ) (a₀ : α) :
    Submodule ℂ (EuclideanSpace ℂ ((κ × α) × ι)) :=
  LinearMap.range
    (finiteGeneralKrausInstrumentFixedSectorEmbedding
      (ι := ι) (κ := κ) (α := α) k₀ a₀).toLinearMap

/-- The fixed-sector embedding with codomain restricted to its image. -/
def finiteGeneralKrausInstrumentInputSectorMap
    (k₀ : κ) (a₀ : α) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ]
      finiteGeneralKrausInstrumentInputSector
        (ι := ι) (κ := κ) (α := α) k₀ a₀ where
  toLinearMap :=
    (finiteGeneralKrausInstrumentFixedSectorEmbedding
      (ι := ι) (κ := κ) (α := α) k₀ a₀).toLinearMap.codRestrict
        (finiteGeneralKrausInstrumentInputSector
          (ι := ι) (κ := κ) (α := α) k₀ a₀)
        (by
          intro ψ
          exact ⟨ψ, rfl⟩)
  norm_map' ψ :=
    (finiteGeneralKrausInstrumentFixedSectorEmbedding
      (ι := ι) (κ := κ) (α := α) k₀ a₀).norm_map ψ

/-- Isometric equivalence between the input and its fixed-sector image. -/
noncomputable def finiteGeneralKrausInstrumentInputSectorEquiv
    (k₀ : κ) (a₀ : α) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ]
      finiteGeneralKrausInstrumentInputSector
        (ι := ι) (κ := κ) (α := α) k₀ a₀ :=
  LinearIsometryEquiv.ofSurjective
    (finiteGeneralKrausInstrumentInputSectorMap
      (ι := ι) (κ := κ) (α := α) k₀ a₀)
    (by
      rintro ⟨x, hx⟩
      rcases hx with ⟨ψ, rfl⟩
      exact ⟨ψ, rfl⟩)

/-- Local multi-Kraus Naimark isometry on the embedded input sector. -/
def finiteGeneralKrausInstrumentInputSectorLocalIsometry
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) :
    finiteGeneralKrausInstrumentInputSector
      (ι := ι) (κ := κ) (α := α) k₀ a₀ →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) :=
  (finiteGeneralKrausInstrumentNaimarkLinearIsometry M).comp
    (finiteGeneralKrausInstrumentInputSectorEquiv
      (ι := ι) (κ := κ) (α := α) k₀ a₀).symm.toLinearIsometry

/-- The local multi-Kraus isometry agrees with the amplitude map on
the embedded input. -/
theorem finiteGeneralKrausInstrumentInputSectorLocalIsometry_apply
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) (ψ : EuclideanSpace ℂ ι) :
    finiteGeneralKrausInstrumentInputSectorLocalIsometry M k₀ a₀
      ⟨finiteGeneralKrausInstrumentFixedSectorEmbedding
        (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ,
        ⟨ψ, rfl⟩⟩ =
      finiteGeneralKrausInstrumentNaimarkLinearIsometry M ψ := by
  change finiteGeneralKrausInstrumentNaimarkLinearIsometry M
    ((finiteGeneralKrausInstrumentInputSectorEquiv
      (ι := ι) (κ := κ) (α := α) k₀ a₀).symm
      (finiteGeneralKrausInstrumentInputSectorMap
        (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ)) =
    finiteGeneralKrausInstrumentNaimarkLinearIsometry M ψ
  congr 1
  exact (finiteGeneralKrausInstrumentInputSectorEquiv
    (ι := ι) (κ := κ) (α := α) k₀ a₀).symm_apply_apply ψ

/-- Apply the local-isometry extension theorem and upgrade the
multi-Kraus apparatus isometry to a unitary equivalence. -/
noncomputable def finiteGeneralKrausInstrumentNaimarkUnitaryExtension
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) :
    {U : EuclideanSpace ℂ ((κ × α) × ι) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((κ × α) × ι) //
      ∀ s : finiteGeneralKrausInstrumentInputSector
        (ι := ι) (κ := κ) (α := α) k₀ a₀,
        U s = finiteGeneralKrausInstrumentInputSectorLocalIsometry
          M k₀ a₀ s} := by
  let S := finiteGeneralKrausInstrumentInputSector
    (ι := ι) (κ := κ) (α := α) k₀ a₀
  let L := finiteGeneralKrausInstrumentInputSectorLocalIsometry M k₀ a₀
  let hExt := finiteDimensional_localIsometry_extends S L
  let U := Classical.choose hExt
  exact ⟨LinearIsometryEquiv.ofSurjective U
    (LinearMap.surjective_of_injective U.injective),
    fun s => by
      change U s = L s
      exact Classical.choose_spec hExt s⟩

/-- The global unitary extension for a general finite multi-Kraus
instrument, acting on the full outcome × Kraus × system apparatus. -/
noncomputable def finiteGeneralKrausInstrumentNaimarkUnitary
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) :
    EuclideanSpace ℂ ((κ × α) × ι) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((κ × α) × ι) :=
  (finiteGeneralKrausInstrumentNaimarkUnitaryExtension M k₀ a₀).1

/-- The multi-Kraus unitary agrees with the Naimark amplitude map on
the fixed embedded input sector. -/
theorem finiteGeneralKrausInstrumentNaimarkUnitary_agrees_on_input
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) (ψ : EuclideanSpace ℂ ι) :
    finiteGeneralKrausInstrumentNaimarkUnitary M k₀ a₀
      (finiteGeneralKrausInstrumentFixedSectorEmbedding
        (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ) =
      finiteGeneralKrausInstrumentNaimarkLinearIsometry M ψ := by
  calc
    finiteGeneralKrausInstrumentNaimarkUnitary M k₀ a₀
        (finiteGeneralKrausInstrumentFixedSectorEmbedding
          (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ) =
        finiteGeneralKrausInstrumentInputSectorLocalIsometry M k₀ a₀
          ⟨finiteGeneralKrausInstrumentFixedSectorEmbedding
            (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ, ⟨ψ, rfl⟩⟩ :=
      (finiteGeneralKrausInstrumentNaimarkUnitaryExtension
        M k₀ a₀).2
        ⟨finiteGeneralKrausInstrumentFixedSectorEmbedding
          (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ, ⟨ψ, rfl⟩⟩
    _ = finiteGeneralKrausInstrumentNaimarkLinearIsometry M ψ :=
      finiteGeneralKrausInstrumentInputSectorLocalIsometry_apply
        M k₀ a₀ ψ

/-- The multi-Kraus apparatus amplitudes in every (outcome, branch,
system) coordinate are exactly the corresponding Kraus outputs. -/
theorem finiteGeneralKrausInstrumentNaimarkUnitary_coordinate
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ : κ) (a₀ : α) (ψ : EuclideanSpace ℂ ι)
    (k : κ) (a : α) (i : ι) :
    (WithLp.equiv 2 ((κ × α) × ι → ℂ)
      (finiteGeneralKrausInstrumentNaimarkUnitary M k₀ a₀
        (finiteGeneralKrausInstrumentFixedSectorEmbedding
          (ι := ι) (κ := κ) (α := α) k₀ a₀ ψ))) ((k, a), i) =
      (M.operators k a *ᵥ
        (WithLp.equiv 2 (ι → ℂ) ψ)) i := by
  rw [finiteGeneralKrausInstrumentNaimarkUnitary_agrees_on_input]
  rfl

/-- Summing the compressed branch effects of the multi-Kraus
unitary apparatus gives the instrument effect matrix. -/
theorem finiteGeneralKrausInstrumentNaimarkUnitary_compression
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ k : κ) (a₀ : α) :
    ∑ a, (M.operators k a)ᴴ * M.operators k a =
      finiteGeneralKrausInstrumentEffect M k := by
  rfl

/-- The total squared amplitude in outcome k after the
multi-Kraus unitary compression is the quadratic form of the
instrument effect matrix. -/
theorem finiteGeneralKrausInstrumentNaimarkUnitary_compression_readout
    (M : FiniteGeneralKrausInstrument (ι := ι) (κ := κ) (α := α))
    (k₀ k : κ) (a₀ : α) (ψ : EuclideanSpace ℂ ι) :
    ∑ a, Complex.re (dotProduct
      (star (M.operators k a *ᵥ
        (WithLp.equiv 2 (ι → ℂ) ψ)))
      (M.operators k a *ᵥ
        (WithLp.equiv 2 (ι → ℂ) ψ))) =
      Complex.re (dotProduct
        (star (WithLp.equiv 2 (ι → ℂ) ψ))
        (finiteGeneralKrausInstrumentEffect M k *ᵥ
          (WithLp.equiv 2 (ι → ℂ) ψ))) := by
  let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) ψ
  have hbranch (a : α) :
      dotProduct (star (M.operators k a *ᵥ v))
        (M.operators k a *ᵥ v) =
      dotProduct (star v)
        (((M.operators k a)ᴴ * M.operators k a) *ᵥ v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  have hsumVec :
      (∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v =
        ∑ a, (((M.operators k a)ᴴ * M.operators k a) *ᵥ v) := by
    exact finiteGeneralNaimark_sum_mulVec
      (fun a => (M.operators k a)ᴴ * M.operators k a) v
  have hquadSum :
      (∑ a, Complex.re (dotProduct (star v)
        (((M.operators k a)ᴴ * M.operators k a) *ᵥ v))) =
        Complex.re (dotProduct (star v)
          ((∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
    calc
      (∑ a, Complex.re (dotProduct (star v)
          (((M.operators k a)ᴴ * M.operators k a) *ᵥ v))) =
        Complex.re (∑ a, dotProduct (star v)
          (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
            rw [← Complex.re_sum]
      _ = Complex.re (dotProduct (star v)
          ((∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
            congr 1
            rw [hsumVec, finiteGeneralNaimark_dotProduct_sum]
  calc
    ∑ a, Complex.re (dotProduct
        (star (M.operators k a *ᵥ v))
        (M.operators k a *ᵥ v)) =
      ∑ a, Complex.re (dotProduct (star v)
        (((M.operators k a)ᴴ * M.operators k a) *ᵥ v)) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hbranch a]
    _ = Complex.re (dotProduct (star v)
        ((∑ a, (M.operators k a)ᴴ * M.operators k a) *ᵥ v)) :=
          hquadSum
    _ = Complex.re (dotProduct (star v)
        (finiteGeneralKrausInstrumentEffect M k *ᵥ v)) := by
          rw [finiteGeneralKrausInstrumentNaimarkUnitary_compression
            M k₀ k a₀]


end

end CRPCRD
