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
  Complex.conj ψ.1 * φ.1 + Complex.conj ψ.2 * φ.2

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

end CRPCRD
