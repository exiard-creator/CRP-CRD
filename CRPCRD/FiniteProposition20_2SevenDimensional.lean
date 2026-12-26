import Mathlib
import CRPCRD.FiniteGeneralDimensionalBivectorNoReturn
import CRPCRD.FiniteHodgeDegree

/-!
# Finite algebraic part of Proposition 20.2

In the seven-dimensional coordinate model, an alternating bilinear
return map from two vectors to a vector that is equivariant under every
coordinate-plane quarter-turn must vanish. These quarter-turns are
orientation-preserving orthogonal maps, so their equivariance identities
are consequences of the paper's full orientation-preserving-isometry
naturality condition, not additional physical assumptions.

The Hodge degree calculation is recorded separately: a two-form in
dimension seven has Hodge-complement degree five, not one. This file
does not construct or classify the exceptional stable three-form or
seven-dimensional cross-product structures. It formalizes only the
finite coordinate-algebraic obstruction available from the minimal
metric/orientation/wedge/Hodge data.
-/

namespace CRPCRD.SpatialClosure

/-- Finite seven-dimensional algebraic component of Proposition 20.2.

If an alternating bilinear map from two seven-dimensional coordinate
vectors to a seven-dimensional vector is equivariant under every
coordinate-plane quarter-turn, then it is zero. In the same dimension,
the Hodge complement of a two-form has degree five, not one.

The equivariance premise is the restriction of the paper's naturality
condition to a finite generating family of orientation-preserving
isometries. No independent exceptional multiplication tensor is
introduced. -/
theorem finiteProposition20_2_seven_dimensional_conditional_exclusion
    (T : VecN 7 →ₗ[ℝ] VecN 7 →ₗ[ℝ] VecN 7)
    (halt : ∀ u v, T u v = -T v u)
    (hequiv : ∀ i j : Fin 7, i ≠ j → ∀ u v,
      T (coordinatePlaneQuarterTurn i j u)
        (coordinatePlaneQuarterTurn i j v) =
          coordinatePlaneQuarterTurn i j (T u v)) :
    T = 0 ∧
      hodgeComplementDegree 7 2 = 5 ∧
      hodgeComplementDegree 7 2 ≠ 1 := by
  exact ⟨
    finiteDimensional_alternating_equivariant_return_eq_zero
      (n := 7) (by omega) T halt hequiv,
    hodge_two_form_degree_seven,
    hodge_two_form_degree_seven_ne_one⟩

end CRPCRD.SpatialClosure
