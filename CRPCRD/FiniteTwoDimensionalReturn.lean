import Mathlib
import CRPCRD.PairExchange
import CRPCRD.FiniteGeneralDimensionalStabilizer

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


/-- In dimension two, every alternating bilinear return map
equivariant under the proper coordinate quarter-turn is zero.
The oriented two-form input is fixed by the quarter-turn, while the
only fixed output vector is zero. -/
theorem finiteDimensional_alternating_equivariant_return_eq_zero_2
    (T : VecN 2 →ₗ[ℝ] VecN 2 →ₗ[ℝ] VecN 2)
    (halt : ∀ u v, T u v = -T v u)
    (hequiv : ∀ u v,
      T
        (coordinatePlaneQuarterTurn
          (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ u)
        (coordinatePlaneQuarterTurn
          (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ v) =
        coordinatePlaneQuarterTurn
          (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩
          (T u v)) :
    T = 0 := by
  let e0 : VecN 2 := coordinateBasisN ⟨0, by norm_num⟩
  let e1 : VecN 2 := coordinateBasisN ⟨1, by norm_num⟩
  have h01 : (⟨0, by norm_num⟩ : Fin 2) ≠ ⟨1, by norm_num⟩ := by decide
  have hR0 := coordinatePlaneQuarterTurn_basis_left
    (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ h01
  have hR1 := coordinatePlaneQuarterTurn_basis_right
    (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ h01
  have hleft : T
      (coordinatePlaneQuarterTurn
        (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ e0)
      (coordinatePlaneQuarterTurn
        (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ e1) =
      T e0 e1 := by
    rw [hR0, hR1]
    calc
      T e1 (-e0) = -T e1 e0 := by simp
      _ = -(-T e0 e1) := by rw [halt]
      _ = T e0 e1 := by ext k; simp
  have hfix : coordinatePlaneQuarterTurn
      (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩
      (T e0 e1) = T e0 e1 := by
    have h := hequiv e0 e1
    rw [hleft] at h
    exact h.symm
  have hcoords := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by norm_num⟩ : Fin 2) ⟨1, by norm_num⟩ h01
    (T e0 e1) hfix
  have hzero : T e0 e1 = 0 := by
    ext k
    fin_cases k
    · exact hcoords.1
    · exact hcoords.2
  have hdiag0 : T e0 e0 = 0 := by
    ext k
    have hk := congrFun (halt e0 e0) k
    change (T e0 e0) k = -(T e0 e0) k at hk
    change (T e0 e0) k = (0 : ℝ)
    nlinarith [hk]
  have hdiag1 : T e1 e1 = 0 := by
    ext k
    have hk := congrFun (halt e1 e1) k
    change (T e1 e1) k = -(T e1 e1) k at hk
    change (T e1 e1) k = (0 : ℝ)
    nlinarith [hk]
  have hbasis : ∀ i j : Fin 2,
      T (coordinateBasisN i) (coordinateBasisN j) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [e0] using hdiag0
    · simpa [e0, e1] using hzero
    · rw [halt e1 e0, hzero]
      simp
    · simpa [e1] using hdiag1
  have hdecomp (v : VecN 2) :
      v = ∑ i : Fin 2, v i • coordinateBasisN i := by
    funext k
    simp [coordinateBasisN]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [hdecomp u, hdecomp v]
  simp only [map_sum, map_smul]
  simp [hbasis]

end CRPCRD.SpatialClosure
