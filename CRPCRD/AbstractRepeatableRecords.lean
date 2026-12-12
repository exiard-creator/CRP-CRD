import Mathlib

/-!
# Abstract factorized-overlap repeatable records

An algebraic overlap-kernel formulation of the repeatable-record
argument associated with Theorem 8.26 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The interaction is assumed to preserve a product of system and
apparatus overlap kernels. Under the repeatability equations, this
gives the exact overlap identity and the orthogonality conclusion
for distinguishable records. The module abstracts the finite
coordinate calculation, but it does not construct tensor-product
Hilbert spaces or derive the overlap-preservation axiom from a
unitary operator on such a tensor product.
-/

namespace CRPCRD

/--
An interaction on system–apparatus pairs preserving a factorized
complex overlap kernel.
-/
structure AbstractFactorizedOverlapInteraction
    (S A : Type*) where
  systemOverlap : S → S → ℂ
  apparatusOverlap : A → A → ℂ
  toFun : S × A → S × A
  overlap_preserving : ∀ x y,
    systemOverlap (toFun x).1 (toFun y).1 *
        apparatusOverlap (toFun x).2 (toFun y).2 =
      systemOverlap x.1 y.1 * apparatusOverlap x.2 y.2

/--
Repeatability and preservation of the factorized overlap imply that
the system overlap is multiplied by the overlap of the written
apparatus records.
-/
theorem abstractRepeatableRecord_overlap_relation
    {S A : Type*}
    (U : AbstractFactorizedOverlapInteraction S A)
    (ψ ϕ : S) (A₀ Aψ Aϕ : A)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : U.apparatusOverlap A₀ A₀ = 1) :
    U.systemOverlap ψ ϕ =
      U.systemOverlap ψ ϕ * U.apparatusOverlap Aψ Aϕ := by
  have h := U.overlap_preserving (ψ, A₀) (ϕ, A₀)
  rw [hψ, hϕ] at h
  simpa [hA₀] using h.symm

/--
A complex overlap satisfying s = s*a must vanish when |a| < 1.
-/
theorem abstractOverlap_eq_zero_of_abs_right_lt_one
    (s a : ℂ) (h : s = s * a) (ha : Complex.norm a < 1) :
    s = 0 := by
  have hprod : s * (1 - a) = 0 := by
    calc
      s * (1 - a) = s - s * a := by ring
      _ = 0 := by rw [← h]; ring
  rcases mul_eq_zero.mp hprod with hs | haone
  · exact hs
  · have hone : a = 1 := by linarith [haone]
    have habs : Complex.norm a = 1 := by simp [hone]
    have : (1 : ℝ) < 1 := by simpa [habs] using ha
    exact (lt_irrefl 1) this

/--
If two unchanged system states write records whose overlap magnitude
is strictly below one, their system overlap is zero.
-/
theorem abstractRepeatableRecord_orthogonal
    {S A : Type*}
    (U : AbstractFactorizedOverlapInteraction S A)
    (ψ ϕ : S) (A₀ Aψ Aϕ : A)
    (hψ : U.toFun (ψ, A₀) = (ψ, Aψ))
    (hϕ : U.toFun (ϕ, A₀) = (ϕ, Aϕ))
    (hA₀ : U.apparatusOverlap A₀ A₀ = 1)
    (hrecord : Complex.norm (U.apparatusOverlap Aψ Aϕ) < 1) :
    U.systemOverlap ψ ϕ = 0 := by
  exact abstractOverlap_eq_zero_of_abs_right_lt_one
    (U.systemOverlap ψ ϕ) (U.apparatusOverlap Aψ Aϕ)
    (abstractRepeatableRecord_overlap_relation
      U ψ ϕ A₀ Aψ Aϕ hψ hϕ hA₀) hrecord

end CRPCRD
