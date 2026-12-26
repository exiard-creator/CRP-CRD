import Mathlib

/-!
# Finite repeatable-record orthogonality

A finite two-component specialization of Theorem 8.26 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

An inner-product-preserving interaction that leaves two system
states unchanged while writing apparatus records must satisfy the
product-overlap identity. If the apparatus records have overlap
magnitude strictly below one, the system-state overlap is zero.
This is the finite product-state argument; it does not formalize
general tensor-product Hilbert spaces or infinite-dimensional
unitary dynamics.
-/

namespace CRPCRD

/-- A finite two-component pure state. -/
abbrev FinitePureState2 := ℂ × ℂ

/-- Standard complex inner product on the two-component state space. -/
def finitePureInner2
    (ψ φ : FinitePureState2) : ℂ :=
  star ψ.1 * φ.1 + star ψ.2 * φ.2

/-- Product inner product on a system–apparatus pair. -/
def finiteSystemApparatusInner2
    (x y : FinitePureState2 × FinitePureState2) : ℂ :=
  finitePureInner2 x.1 y.1 * finitePureInner2 x.2 y.2

/-- An inner-product-preserving finite system–apparatus interaction. -/
structure FiniteUnitaryInteraction2 where
  toFun : (FinitePureState2 × FinitePureState2) →
    (FinitePureState2 × FinitePureState2)
  inner_preserving : ∀ x y,
    finiteSystemApparatusInner2 (toFun x) (toFun y) =
      finiteSystemApparatusInner2 x y

/-- Unitarity and repeatability imply the system/apparatus overlap
identity for two unchanged system states and their written records. -/
theorem finiteRepeatableRecord_inner_relation
    (U : FiniteUnitaryInteraction2)
    (ψ ϕ A₀ Aψ Aϕ : FinitePureState2)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : finitePureInner2 A₀ A₀ = 1) :
    finitePureInner2 ψ ϕ =
      finitePureInner2 ψ ϕ * finitePureInner2 Aψ Aϕ := by
  have h := U.inner_preserving (ψ, A₀) (ϕ, A₀)
  rw [hψ, hϕ] at h
  simpa [finiteSystemApparatusInner2, hA₀] using h.symm

/-- If two apparatus records have overlap magnitude below one, the
system overlap satisfying the repeatability identity must vanish. -/
theorem finiteRepeatableRecord_orthogonal_of_record_overlap
    (sOverlap aOverlap : ℂ)
    (hrelation : sOverlap = sOverlap * aOverlap)
    (hrecord : Complex.abs aOverlap < 1) :
    sOverlap = 0 := by
  have hprod : sOverlap * (1 - aOverlap) = 0 := by
    calc
      sOverlap * (1 - aOverlap) =
          sOverlap - sOverlap * aOverlap := by ring
      _ = 0 := by rw [← hrelation]; ring
  rcases mul_eq_zero.mp hprod with hs | ha
  · exact hs
  · have haone : aOverlap = 1 := (sub_eq_zero.mp ha).symm
    have habs : Complex.abs aOverlap = 1 := by simp [haone]
    linarith

/-- Two unchanged system states that write distinguishable apparatus
records must be orthogonal. -/
theorem finiteRepeatableRecord_orthogonal
    (U : FiniteUnitaryInteraction2)
    (ψ ϕ A₀ Aψ Aϕ : FinitePureState2)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : finitePureInner2 A₀ A₀ = 1)
    (hrecord : Complex.abs (finitePureInner2 Aψ Aϕ) < 1) :
    finitePureInner2 ψ ϕ = 0 := by
  apply finiteRepeatableRecord_orthogonal_of_record_overlap
    (finitePureInner2 ψ ϕ) (finitePureInner2 Aψ Aϕ)
    (finiteRepeatableRecord_inner_relation U ψ ϕ A₀ Aψ Aϕ
      hψ hϕ hA₀)
    hrecord


/-! ## Arbitrary finite-dimensional system and apparatus spaces

The two-coordinate example above is a special case.  This version uses
arbitrary finite coordinate spaces for the system and apparatus, with
their standard complex inner products.  The only dynamical premise is
preservation of the product inner product, the finite-dimensional
unitary condition relevant to the argument.
-/

/-- Standard inner product on an arbitrary finite complex coordinate
space. -/
noncomputable def finitePureInner
    {E : Type*} [Fintype E]
    (ψ φ : E → ℂ) : ℂ :=
  dotProduct (star ψ) φ

/-- Product inner product on a finite system–apparatus pair. -/
noncomputable def finiteSystemApparatusInner
    {S A : Type*} [Fintype S] [Fintype A]
    (x y : (S → ℂ) × (A → ℂ)) : ℂ :=
  finitePureInner x.1 y.1 * finitePureInner x.2 y.2

/-- An inner-product-preserving interaction between arbitrary finite
system and apparatus coordinate spaces. -/
structure FiniteUnitaryInteraction
    (S A : Type*) [Fintype S] [Fintype A] where
  toFun : ((S → ℂ) × (A → ℂ)) → ((S → ℂ) × (A → ℂ))
  inner_preserving : ∀ x y,
    finiteSystemApparatusInner (toFun x) (toFun y) =
      finiteSystemApparatusInner x y

/-- Finite-dimensional repeatability gives the same overlap identity
without restricting either Hilbert-space dimension to two. -/
theorem finiteRepeatableRecord_inner_relation_general
    {S A : Type*} [Fintype S] [Fintype A]
    (U : FiniteUnitaryInteraction S A)
    (ψ ϕ : S → ℂ) (A₀ Aψ Aϕ : A → ℂ)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : finitePureInner A₀ A₀ = 1) :
    finitePureInner ψ ϕ =
      finitePureInner ψ ϕ * finitePureInner Aψ Aϕ := by
  have h := U.inner_preserving (ψ, A₀) (ϕ, A₀)
  rw [hψ, hϕ] at h
  simpa [finiteSystemApparatusInner, hA₀] using h.symm

/-- A distinguishable pair of finite apparatus records forces
orthogonality of the unchanged finite system states. -/
theorem finiteRepeatableRecord_orthogonal_of_record_overlap_general
    (sOverlap aOverlap : ℂ)
    (hrelation : sOverlap = sOverlap * aOverlap)
    (hrecord : Complex.abs aOverlap < 1) :
    sOverlap = 0 := by
  exact finiteRepeatableRecord_orthogonal_of_record_overlap
    sOverlap aOverlap hrelation hrecord

/-- Arbitrary finite-dimensional form of Theorem 8.26: an
inner-product-preserving interaction cannot leave two nonorthogonal
system states unchanged while writing distinguishable apparatus
records. -/
theorem finiteRepeatableRecord_orthogonal_general
    {S A : Type*} [Fintype S] [Fintype A]
    (U : FiniteUnitaryInteraction S A)
    (ψ ϕ : S → ℂ) (A₀ Aψ Aϕ : A → ℂ)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : finitePureInner A₀ A₀ = 1)
    (hrecord : Complex.abs (finitePureInner Aψ Aϕ) < 1) :
    finitePureInner ψ ϕ = 0 := by
  apply finiteRepeatableRecord_orthogonal_of_record_overlap_general
    (finitePureInner ψ ϕ) (finitePureInner Aψ Aϕ)
    (finiteRepeatableRecord_inner_relation_general
      U ψ ϕ A₀ Aψ Aϕ hψ hϕ hA₀)
    hrecord

end CRPCRD
