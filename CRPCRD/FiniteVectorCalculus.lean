import Mathlib

/-!
# Finite vector-calculus identity for commuting differences

An algebraic discrete analogue of the current-curl identity in
Theorem 24.1 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

For three commuting linear operators representing abstract
differences, the divergence of the associated curl is identically zero. This captures the
operator cancellation behind div(curl F) = 0; it does not define
continuum derivatives or formalize the paper's physical current.
-/

namespace CRPCRD

/-- Three abstract linear difference operators that commute pairwise. -/
structure CommutingLinearDifferences (V : Type*)
    [AddCommGroup V] [Module ℝ V] where
  dx : V →ₗ[ℝ] V
  dy : V →ₗ[ℝ] V
  dz : V →ₗ[ℝ] V
  commute_xy : ∀ v, dx (dy v) = dy (dx v)
  commute_xz : ∀ v, dx (dz v) = dz (dx v)
  commute_yz : ∀ v, dy (dz v) = dz (dy v)

/-- Discrete curl built from three commuting difference operators. -/
def finiteCurl {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : CommutingLinearDifferences V) (F : V × V × V) :
    V × V × V :=
  (D.dy F.2.2 - D.dz F.2.1,
    D.dz F.1 - D.dx F.2.2,
    D.dx F.2.1 - D.dy F.1)

/-- Discrete divergence of a three-component field. -/
def finiteDivergence {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : CommutingLinearDifferences V) (F : V × V × V) : V :=
  D.dx F.1 + D.dy F.2.1 + D.dz F.2.2

/-- For commuting differences, the divergence of a curl is zero. -/
theorem finiteDivergence_finiteCurl_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : CommutingLinearDifferences V) (F : V × V × V) :
    finiteDivergence D (finiteCurl D F) = 0 := by
  simp [finiteDivergence, finiteCurl]
  rw [D.commute_xy F.2.2, D.commute_xz F.2.1, D.commute_yz F.1]
  abel

end CRPCRD
