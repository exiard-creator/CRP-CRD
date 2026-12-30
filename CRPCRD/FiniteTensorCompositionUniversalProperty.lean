import Mathlib
import CRPCRD.FiniteTensorCoordinates

/-!
# Universal property for finite tensor-coordinate composition

Under the explicit premise that independent amplitudes compose
bilinearly, the pair-coordinate linear extension agrees with the
original composition on every pure tensor and is the unique linear
map with that property. This is the finite-dimensional algebraic
universal property. The finite-dimensional algebraic part of Theorem 16.1 is formalized here.
The additional range theorem below replaces the paper's dense-span premise
by its exact finite-dimensional algebraic counterpart: the span of product
amplitudes is the whole codomain. No infinite-dimensional completion or
unitary extension is claimed.
-/

namespace CRPCRD

/-- The standard coordinate vector in a finite amplitude space. -/
def finiteAmplitudeBasis {m : ℕ} (i : Fin m) : FiniteAmplitude m :=
  fun k => if k = i then 1 else 0

/-- Every finite amplitude is its coordinate expansion. -/
theorem finiteAmplitudeBasis_expansion {m : ℕ}
    (u : FiniteAmplitude m) :
    u = ∑ i : Fin m, u i • finiteAmplitudeBasis i := by
  funext k
  simp [finiteAmplitudeBasis]

/-- The tensor-coordinate basis is the pure tensor of the two
corresponding one-factor basis vectors. -/
theorem finiteTensorBasis_eq_pure
    {m n : ℕ} (i : Fin m) (j : Fin n) :
    finiteTensorBasis i j =
      finitePureTensorAmplitude
        (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
  funext p
  rcases p with ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [finiteTensorBasis, finitePureTensorAmplitude,
      finiteAmplitudeBasis, ha, hb]

/-- The finite linear extension reproduces the original bilinear
composition on every pure tensor. -/
theorem finiteTensorCompositionExtension_pure
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K)
    (u : FiniteAmplitude m) (v : FiniteAmplitude n) :
    finiteTensorCompositionExtension f
      (finitePureTensorAmplitude u v) = f u v := by
  classical
  have hu := finiteAmplitudeBasis_expansion u
  have hv := finiteAmplitudeBasis_expansion v
  have hfirst :
      f u = ∑ i : Fin m, u i • f (finiteAmplitudeBasis i) := by
    calc
      f u = f (∑ i : Fin m, u i • finiteAmplitudeBasis i) :=
        congrArg f hu
      _ = ∑ i : Fin m, u i • f (finiteAmplitudeBasis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact map_smul f (u i) (finiteAmplitudeBasis i)
  have hsecond (i : Fin m) :
      f (finiteAmplitudeBasis i) v =
        ∑ j : Fin n, v j •
          f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
    calc
      f (finiteAmplitudeBasis i) v =
          f (finiteAmplitudeBasis i)
            (∑ j : Fin n, v j • finiteAmplitudeBasis j) :=
        congrArg (f (finiteAmplitudeBasis i)) hv
      _ = ∑ j : Fin n, v j •
          f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        exact map_smul (f (finiteAmplitudeBasis i))
          (v j) (finiteAmplitudeBasis j)
  have hcomp :
      f u v =
        ∑ i : Fin m, ∑ j : Fin n,
          (u i * v j) •
            f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
    calc
      f u v = (∑ i : Fin m, u i • f (finiteAmplitudeBasis i)) v := by
        exact congrArg (fun F : FiniteAmplitude n →ₗ[ℂ] K => F v) hfirst
      _ = ∑ i : Fin m, u i • f (finiteAmplitudeBasis i) v := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ i : Fin m, ∑ j : Fin n,
            (u i * v j) •
              f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsecond i, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [smul_smul]
  change (∑ i : Fin m, ∑ j : Fin n,
      (u i * v j) •
        f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j)) = f u v
  exact hcomp.symm

/-- Uniqueness in the finite tensor universal property: a linear map
that agrees with the bilinear composition on every pure tensor is
the coordinate extension. -/
theorem finiteTensorCompositionExtension_unique
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K)
    (g : FiniteTensorAmplitude m n →ₗ[ℂ] K)
    (hg : ∀ u v,
      g (finitePureTensorAmplitude u v) = f u v) :
    g = finiteTensorCompositionExtension f := by
  classical
  apply LinearMap.ext
  intro ψ
  have hexp := finiteTensorBasis_expansion ψ
  calc
    g ψ = g (∑ i : Fin m, ∑ j : Fin n,
        ψ (i, j) • finiteTensorBasis i j) := by
          exact congrArg g hexp
    _ = ∑ i : Fin m, ∑ j : Fin n,
        ψ (i, j) • g (finiteTensorBasis i j) := by
          simp only [map_sum, map_smul]
    _ = finiteTensorCompositionExtension f ψ := by
          simp only [finiteTensorCompositionExtension]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          have hbasis :
              g (finiteTensorBasis i j) =
                f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
            rw [finiteTensorBasis_eq_pure]
            exact hg _ _
          have hbasis' :
              g (finiteTensorBasis i j) =
                f (fun k => if k = i then 1 else 0)
                  (fun k => if k = j then 1 else 0) := by
            simpa [finiteAmplitudeBasis] using hbasis
          rw [hbasis']


/-- In the finite-dimensional setting, the paper's dense-span premise
is replaced by the algebraic statement that the bilinear product
amplitudes span the codomain. Since the linear extension agrees with
the composition on every pure tensor, its range contains that span
and is therefore surjective. This is the finite-dimensional
surjectivity half of the unitary-extension argument in Theorem 16.1;
it does not assert inner-product preservation. -/
theorem finiteTensorCompositionExtension_surjective_of_pure_span
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K)
    (hspan :
      Submodule.span ℂ
        (Set.range (fun p : FiniteAmplitude m × FiniteAmplitude n =>
          f p.1 p.2)) = ⊤) :
    Function.Surjective (finiteTensorCompositionExtension f) := by
  have hrange :
      Submodule.span ℂ
          (Set.range (fun p : FiniteAmplitude m × FiniteAmplitude n =>
            f p.1 p.2)) ≤
        LinearMap.range (finiteTensorCompositionExtension f) := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨⟨u, v⟩, rfl⟩
    exact ⟨finitePureTensorAmplitude u v,
      finiteTensorCompositionExtension_pure f u v⟩
  have htop :
      (⊤ : Submodule ℂ K) ≤
        LinearMap.range (finiteTensorCompositionExtension f) := by
    simpa [hspan] using hrange
  intro y
  have hy : y ∈ LinearMap.range (finiteTensorCompositionExtension f) :=
    htop (by simp)
  rcases hy with ⟨ψ, hψ⟩
  exact ⟨ψ, hψ⟩




/-- The finite tensor-coordinate extension is surjective exactly when
the values of the original bilinear composition on pure inputs span the
entire codomain. This gives a necessary-and-sufficient finite
surjectivity criterion, complementing the sufficient span condition.

**Assumptions:** finite coordinate dimensions; a complex-bilinear
composition into an additive commutative group equipped with a complex
module structure; and no injectivity, inner-product preservation,
normalization, or nonzero-dimension assumption.
-/
theorem finiteTensorCompositionExtension_surjective_iff_pure_span
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K) :
    Function.Surjective (finiteTensorCompositionExtension f) ↔
      Submodule.span ℂ
        (Set.range (fun p : FiniteAmplitude m × FiniteAmplitude n =>
          f p.1 p.2)) = ⊤ := by
  constructor
  · intro hsurj
    rw [eq_top_iff]
    intro y hy
    obtain ⟨ψ, hψ⟩ := hsurj y
    rw [← hψ, finiteTensorBasis_expansion ψ]
    simp only [map_sum, map_smul]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(finiteAmplitudeBasis i, finiteAmplitudeBasis j), ?_⟩
    rw [finiteTensorCompositionExtension_basis]
    rfl
  · intro hspan
    exact finiteTensorCompositionExtension_surjective_of_pure_span f hspan

end CRPCRD
