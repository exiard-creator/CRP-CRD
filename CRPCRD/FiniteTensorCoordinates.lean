import Mathlib

/-!
# Finite tensor coordinates and product-amplitude inner products

This is a finite-dimensional coordinate formalization of the
algebraic part of Theorem 16.1. A tensor of two finite coordinate
amplitudes is represented by its pair-indexed coefficient array.
The standard pair basis spans this space, and product amplitudes
have factorized inner products.

This file does not claim the Hilbert-completion/unitary-extension
part of Theorem 16.1 for arbitrary infinite-dimensional Hilbert
spaces. It also does not derive tensor composition from CRP alone:
bilinear composition and factorized overlaps remain explicit premises.
-/

namespace CRPCRD

/-- Finite complex amplitude coordinates. -/
abbrev FiniteAmplitude (m : ℕ) := Fin m → ℂ

/-- Pair-indexed coordinates for a finite tensor product. -/
abbrev FiniteTensorAmplitude (m n : ℕ) := Fin m × Fin n → ℂ

/-- The coordinate tensor of two pure amplitudes. -/
def finitePureTensorAmplitude {m n : ℕ}
    (u : FiniteAmplitude m) (v : FiniteAmplitude n) :
    FiniteTensorAmplitude m n :=
  fun p => u p.1 * v p.2

/-- The canonical pair-coordinate basis vector. -/
def finiteTensorBasis {m n : ℕ} (i : Fin m) (j : Fin n) :
    FiniteTensorAmplitude m n :=
  fun p => if p = (i, j) then 1 else 0

/-- Every finite tensor-coordinate array is a linear combination
of the pair-coordinate basis. -/
theorem finiteTensorBasis_expansion {m n : ℕ}
    (ψ : FiniteTensorAmplitude m n) :
    ψ = ∑ i : Fin m, ∑ j : Fin n,
      ψ (i, j) • finiteTensorBasis i j := by
  classical
  funext p
  rcases p with ⟨i, j⟩
  simp only [finiteTensorBasis, smul_eq_mul]
  rw [← Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', eq_comm, Prod.mk.injEq]

/-- The coordinate inner product on a finite tensor product. -/
noncomputable def finiteTensorInner {m n : ℕ}
    (ψ φ : FiniteTensorAmplitude m n) : ℂ :=
  ∑ p : Fin m × Fin n, star (ψ p) * φ p

/-- The usual coordinate inner product on one finite factor. -/
noncomputable def finiteAmplitudeInner {m : ℕ}
    (u v : FiniteAmplitude m) : ℂ :=
  ∑ i : Fin m, star (u i) * v i

/-- Product amplitudes have factorized inner products, the finite
coordinate identity underlying equation (166) of Theorem 16.1. -/
theorem finitePureTensorInner_factorizes {m n : ℕ}
    (u u' : FiniteAmplitude m) (v v' : FiniteAmplitude n) :
    finiteTensorInner
      (finitePureTensorAmplitude u v)
      (finitePureTensorAmplitude u' v') =
      finiteAmplitudeInner u u' * finiteAmplitudeInner v v' := by
  classical
  simp only [finiteTensorInner, finiteAmplitudeInner,
    finitePureTensorAmplitude, Fintype.sum_prod_type]
  calc
    (∑ i : Fin m, ∑ j : Fin n,
        star (u i * v j) * (u' i * v' j)) =
      ∑ i : Fin m,
        (u' i * star (u i)) *
          (∑ j : Fin n, v' j * star (v j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [star_mul]
      ring
    _ = (∑ i : Fin m, u' i * star (u i)) *
        (∑ j : Fin n, v' j * star (v j)) := by
      rw [← Finset.sum_mul]
    _ = (∑ i : Fin m, star (u i) * u' i) *
        (∑ j : Fin n, star (v j) * v' j) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        ring

/-- A bilinear finite-coordinate composition, with its two arguments
linear over the complex scalars. -/
abbrev FiniteBilinearComposition
    (m n : ℕ) (K : Type*) [AddCommGroup K] [Module ℂ K] :=
  FiniteAmplitude m →ₗ[ℂ] FiniteAmplitude n →ₗ[ℂ] K

/-- The finite-coordinate extension candidate associated with a
bilinear composition, evaluated on pair-indexed coefficients. -/
noncomputable def finiteTensorCompositionExtension
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K) :
    FiniteTensorAmplitude m n →ₗ[ℂ] K where
  toFun ψ :=
    ∑ i : Fin m, ∑ j : Fin n,
      ψ (i, j) • f (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)
  map_add' ψ φ := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp [Pi.smul_apply, Finset.smul_sum, smul_smul]

/-- The finite tensor extension sends each pair-coordinate basis
vector to the corresponding bilinear composition of basis inputs. -/
theorem finiteTensorCompositionExtension_basis
    {m n : ℕ} {K : Type*} [AddCommGroup K] [Module ℂ K]
    (f : FiniteBilinearComposition m n K)
    (i : Fin m) (j : Fin n) :
    finiteTensorCompositionExtension f (finiteTensorBasis i j) =
      f (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0) := by
  classical
  change
    (∑ a : Fin m, ∑ b : Fin n,
      (if (a, b) = (i, j) then 1 else 0) •
        f (fun k => if k = a then 1 else 0)
          (fun k => if k = b then 1 else 0)) =
      f (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)
  rw [← Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', eq_comm, Prod.mk.injEq]

end CRPCRD
