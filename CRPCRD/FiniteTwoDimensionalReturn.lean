import Mathlib
import CRPCRD.PairExchange

/-!
# The two-dimensional stabilizer obstruction for same-type return

This module formalizes the n = 2 part of the stabilizer argument in
Theorem 13.4 of "Complementary Relational Dynamics and Three-Dimensional
Closure". In two dimensions, an oriented area element is unchanged by
the quarter-turn. Equivariance would therefore force every output
vector to be fixed by the quarter-turn, and the only such vector is 0.

This is a coordinate model of the planar obstruction. It does not
formalize the full all-dimensional theorem or the n = 3 classification.
-/

namespace CRPCRD.SpatialClosure

/-- The oriented area coordinate of two planar vectors. -/
def planarWedge (x y : CRPCRD.RealPair) : ℝ :=
  x.1 * y.2 - x.2 * y.1

/-- The oriented area coordinate is invariant under the proper
quarter-turn acting on both inputs. -/
theorem planarWedge_pairExchange_invariant
    (x y : CRPCRD.RealPair) :
    planarWedge (CRPCRD.pairExchange x) (CRPCRD.pairExchange y) =
      planarWedge x y := by
  simp [planarWedge, CRPCRD.pairExchange]
  ring

/-- A planar vector fixed by the quarter-turn must vanish. -/
theorem pairExchange_fixed_iff_zero (x : CRPCRD.RealPair) :
    CRPCRD.pairExchange x = x ↔ x = (0, 0) := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> simp [CRPCRD.pairExchange] at h₁ h₂ ⊢
    · linarith
    · linarith
  · rintro rfl
    simp [CRPCRD.pairExchange]

/--
Planar form of the n = 2 obstruction in Theorem 13.4.

If a map from the oriented two-form coordinate to planar vectors is
equivariant under the quarter-turn, then it is identically zero. The
proof uses the fact that the two-form coordinate is fixed while the
only fixed vector in the output representation is zero.
-/
theorem equivariantPlanarReturn_eq_zero
    (T : ℝ → CRPCRD.RealPair)
    (hEquiv : ∀ x y : CRPCRD.RealPair,
      T (planarWedge (CRPCRD.pairExchange x) (CRPCRD.pairExchange y)) =
        CRPCRD.pairExchange (T (planarWedge x y))) :
    ∀ t, T t = (0, 0) := by
  intro t
  have h := hEquiv (1, 0) (0, t)
  have hleft : planarWedge (CRPCRD.pairExchange (1, 0))
      (CRPCRD.pairExchange (0, t)) = t := by
    simp [planarWedge, CRPCRD.pairExchange]
  have hright : planarWedge (1, 0) (0, t) = t := by
    simp [planarWedge]
  rw [hleft, hright] at h
  exact (pairExchange_fixed_iff_zero (T t)).mp h.symm

end CRPCRD.SpatialClosure
