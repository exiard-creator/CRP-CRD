import Mathlib
import CRPCRD.FiniteTensorCoordinates

/-!
# Universal property for finite tensor-coordinate composition

Under the explicit premise that independent amplitudes compose
bilinearly, the pair-coordinate linear extension agrees with the
original composition on every pure tensor and is the unique linear
map with that property. This is the finite-dimensional algebraic
universal property. No Hilbert completion or unitary extension is
claimed here.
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
  have hcomp :
      f u v =
        ∑ i : Fin m, ∑ j : Fin n,
          (u i * v j) •
            f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
    calc
      f u v =
          f (∑ i : Fin m, u i • finiteAmplitudeBasis i)
            (∑ j : Fin n, v j • finiteAmplitudeBasis j) := by
              rw [hu, hv]
      _ = ∑ i : Fin m, ∑ j : Fin n,
            f (u i • finiteAmplitudeBasis i)
              (v j • finiteAmplitudeBasis j) := by
              simp only [map_sum, map_smul]
              rw [Finset.sum_comm]
      _ = ∑ i : Fin m, ∑ j : Fin n,
            (u i * v j) •
              f (finiteAmplitudeBasis i) (finiteAmplitudeBasis j) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              simp only [map_smul, smul_smul]
  simpa [finiteTensorCompositionExtension,
    finitePureTensorAmplitude] using hcomp.symm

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
  calc
    g ψ = g (∑ i : Fin m, ∑ j : Fin n,
        ψ (i, j) • finiteTensorBasis i j) := by
          rw [finiteTensorBasis_expansion ψ]
    _ = ∑ i : Fin m, ∑ j : Fin n,
        ψ (i, j) • g (finiteTensorBasis i j) := by
          simp only [map_sum, map_smul]
    _ = finiteTensorCompositionExtension f ψ := by
          simp only [finiteTensorCompositionExtension]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [finiteTensorBasis_eq_pure, hg]

end CRPCRD
