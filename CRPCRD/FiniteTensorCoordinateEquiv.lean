import Mathlib

/-!
# Algebraic tensor-product coordinates (UNVERIFIED)

For finite index types, this file constructs the canonical linear equivalence
between the algebraic tensor product of two function spaces and the
pair-indexed function space.  It proves the pure-tensor coordinate formula
and the factorization of the coordinate inner product.

No inner-product or norm structure is transported to the algebraic tensor
product in this file.
-/

open scoped TensorProduct

namespace CRPCRD

/-- The standard basis of a finite complex-valued function space. -/
noncomputable def finiteFunctionBasis (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Basis ι ℂ (ι → ℂ) :=
  Pi.basisFun ℂ ι

/-- The canonical basis-coordinate equivalence from the algebraic tensor
product to the pair-indexed coordinate space. -/
noncomputable def finiteTensorCoordinateEquiv
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :
    (ι → ℂ) ⊗[ℂ] (κ → ℂ) ≃ₗ[ℂ] (ι × κ → ℂ) :=
  (Basis.tensorProduct (finiteFunctionBasis ι) (finiteFunctionBasis κ)).equivFun

/-- A pure tensor is sent to the pointwise product of its factor
coordinates. -/
theorem finiteTensorCoordinateEquiv_tmul
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (x : ι → ℂ) (y : κ → ℂ) :
    finiteTensorCoordinateEquiv ι κ (x ⊗ₜ[ℂ] y) =
      fun p => x p.1 * y p.2 := by
  classical
  funext p
  change (Basis.tensorProduct (finiteFunctionBasis ι) (finiteFunctionBasis κ)).repr
    (x ⊗ₜ[ℂ] y) p = x p.1 * y p.2
  rw [Basis.tensorProduct_repr_tmul_apply]
  simp [finiteFunctionBasis, Pi.basisFun_repr]
  exact mul_comm _ _

/-- Coordinate inner product on a finite function space. -/
noncomputable def finiteFunctionInner
    (ι : Type*) [Fintype ι] (x y : ι → ℂ) : ℂ :=
  ∑ i : ι, star (x i) * y i

/-- Coordinate inner product on the pair-indexed function space. -/
noncomputable def finitePairFunctionInner
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x y : ι × κ → ℂ) : ℂ :=
  ∑ p : ι × κ, star (x p) * y p

/-- The inner product of pure tensor coordinate images factors into
the inner products of the two factors. -/
theorem finiteTensorCoordinateInner_factorizes
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x x' : ι → ℂ) (y y' : κ → ℂ) :
    finitePairFunctionInner ι κ
      (fun p => x p.1 * y p.2)
      (fun p => x' p.1 * y' p.2) =
      finiteFunctionInner ι x x' * finiteFunctionInner κ y y' := by
  classical
  simp only [finitePairFunctionInner, finiteFunctionInner, Fintype.sum_prod_type]
  calc
    (∑ i : ι, ∑ j : κ,
        star (x i * y j) * (x' i * y' j)) =
      ∑ i : ι,
        (x' i * star (x i)) *
          (∑ j : κ, y' j * star (y j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [star_mul]
      ring
    _ = (∑ i : ι, x' i * star (x i)) *
        (∑ j : κ, y' j * star (y j)) := by
      rw [← Finset.sum_mul]
    _ = (∑ i : ι, star (x i) * x' i) *
        (∑ j : κ, star (y j) * y' j) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        ring

/-- The squared coordinate norm of a pure tensor image is the product
of the squared coordinate norms of its factors. -/
theorem finiteTensorCoordinateSquaredNorm_factorizes
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) :
    finitePairFunctionInner ι κ
      (fun p => x p.1 * y p.2)
      (fun p => x p.1 * y p.2) =
      finiteFunctionInner ι x x * finiteFunctionInner κ y y := by
  exact finiteTensorCoordinateInner_factorizes ι κ x x y y

end CRPCRD
