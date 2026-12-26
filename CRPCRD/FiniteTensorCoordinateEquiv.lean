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


/-- Inner product on the algebraic tensor product, pulled back from
the pair-indexed coordinate space.  This definition does not install
an `InnerProductSpace` instance. -/
noncomputable def finiteTensorCoordinateInner
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (t s : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) : ℂ :=
  finitePairFunctionInner ι κ
    (finiteTensorCoordinateEquiv ι κ t)
    (finiteTensorCoordinateEquiv ι κ s)

/-- On pure tensors, the pulled-back inner product is the product
of the inner products of the two factors. -/
theorem finiteTensorCoordinateInner_tmul
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (x x' : ι → ℂ) (y y' : κ → ℂ) :
    finiteTensorCoordinateInner (x ⊗ₜ[ℂ] y) (x' ⊗ₜ[ℂ] y') =
      finiteFunctionInner ι x x' * finiteFunctionInner κ y y' := by
  rw [finiteTensorCoordinateInner, finiteTensorCoordinateEquiv_tmul,
    finiteTensorCoordinateEquiv_tmul]
  exact finiteTensorCoordinateInner_factorizes ι κ x x' y y'

/-- Conjugate symmetry of the pulled-back tensor inner product. -/
theorem finiteTensorCoordinateInner_conj_symm
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (t s : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) :
    finiteTensorCoordinateInner s t = star (finiteTensorCoordinateInner t s) := by
  classical
  rw [finiteTensorCoordinateInner, finiteTensorCoordinateInner]
  unfold finitePairFunctionInner
  rw [star_sum]
  simp only [star_mul, star_star]

/-- Additivity in the first (conjugate-linear) argument. -/
theorem finiteTensorCoordinateInner_add_left
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (t₁ t₂ s : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) :
    finiteTensorCoordinateInner (t₁ + t₂) s =
      finiteTensorCoordinateInner t₁ s + finiteTensorCoordinateInner t₂ s := by
  simp [finiteTensorCoordinateInner, finitePairFunctionInner, map_add,
    Finset.sum_add_distrib, add_mul]

/-- Conjugate scalar-linearity in the first argument. -/
theorem finiteTensorCoordinateInner_smul_left
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a : ℂ) (t s : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) :
    finiteTensorCoordinateInner (a • t) s =
      star a * finiteTensorCoordinateInner t s := by
  simp only [finiteTensorCoordinateInner, finitePairFunctionInner, map_smul,
    Pi.smul_apply, star_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_eq_mul, star_mul]
  ring

/-- The self-inner-product is a nonnegative real number. -/
theorem finiteTensorCoordinateInner_self_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (t : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) :
    (finiteTensorCoordinateInner t t).im = 0 ∧
      0 ≤ (finiteTensorCoordinateInner t t).re := by
  classical
  let f := finiteTensorCoordinateEquiv ι κ t
  have hself :
      finiteTensorCoordinateInner t t =
        (∑ p : ι × κ, Complex.normSq (f p) : ℝ) := by
    simp [finiteTensorCoordinateInner, finitePairFunctionInner, f,
      Complex.normSq_eq_conj_mul_self]
  rw [hself]
  constructor
  · simp
  · exact Finset.sum_nonneg fun p hp => Complex.normSq_nonneg (f p)

/-- Definiteness: the self-inner-product vanishes exactly at the
zero tensor. -/
theorem finiteTensorCoordinateInner_self_eq_zero_iff
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (t : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) :
    finiteTensorCoordinateInner t t = 0 ↔ t = 0 := by
  classical
  let f := finiteTensorCoordinateEquiv ι κ t
  have hself :
      finiteTensorCoordinateInner t t =
        (∑ p : ι × κ, Complex.normSq (f p) : ℝ) := by
    simp [finiteTensorCoordinateInner, finitePairFunctionInner, f,
      Complex.normSq_eq_conj_mul_self]
  constructor
  · intro h
    have hsum : (∑ p : ι × κ, Complex.normSq (f p)) = 0 := by
      have := congrArg Complex.re h
      simpa [hself] using this
    have hzero : ∀ p : ι × κ, Complex.normSq (f p) = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p hp => Complex.normSq_nonneg (f p))).mp hsum
      intro p
      exact hz p (Finset.mem_univ p)
    have hf : f = 0 := by
      funext p
      exact Complex.normSq_eq_zero.mp (hzero p)
    apply (finiteTensorCoordinateEquiv ι κ).injective
    change finiteTensorCoordinateEquiv ι κ t = 0
    exact hf
  · intro ht
    rw [ht, finiteTensorCoordinateInner]
    change finitePairFunctionInner ι κ
      (finiteTensorCoordinateEquiv ι κ (0 : (ι → ℂ) ⊗[ℂ] (κ → ℂ)))
      (finiteTensorCoordinateEquiv ι κ (0 : (ι → ℂ) ⊗[ℂ] (κ → ℂ))) = 0
    rw [(finiteTensorCoordinateEquiv ι κ).map_zero]
    simp [finitePairFunctionInner]

end CRPCRD
