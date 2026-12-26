import Mathlib
import CRPCRD.FiniteGeneralDimensionalStabilizer

/-!
# Two-dimensional alternating equivariant return obstruction

The n = 2 stabilizer case in the proof of Theorem 13.4. In two
dimensions the oriented quarter-turn fixes the input area bivector,
while its vector representation has no nonzero fixed vector.
Consequently an alternating bilinear return equivariant under this
rotation must vanish.

This is the explicit two-coordinate case, not a coordinate-free
classification for arbitrary oriented Euclidean spaces.
-/

namespace CRPCRD.SpatialClosure

/-- The oriented quarter-turn on the two-dimensional coordinate
space. -/
def coordinateQuarterTurnTwo (v : VecN 2) : VecN 2 :=
  coordinatePlaneQuarterTurn (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ v

/-- No nonzero vector is fixed by the two-dimensional quarter-turn. -/
theorem coordinateQuarterTurnTwo_fixed_eq_zero
    (v : VecN 2)
    (h : coordinateQuarterTurnTwo v = v) :
    v = 0 := by
  have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    norm_num at hv
  have hc := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ h01 v h
  funext i
  fin_cases i
  · exact hc.1
  · exact hc.2

/-- In dimension two, an alternating bilinear return equivariant
under the oriented quarter-turn is identically zero. This proves the
n = 2 coordinate case of the nonexistence direction in Theorem 13.4. -/
theorem twoDimensional_alternating_equivariant_return_eq_zero
    (T : VecN 2 →ₗ[ℝ] VecN 2 →ₗ[ℝ] VecN 2)
    (hzero : ∀ u, T u u = 0)
    (hskew : ∀ u v, T u v = -T v u)
    (hequiv : ∀ u v,
      T (coordinateQuarterTurnTwo u)
        (coordinateQuarterTurnTwo v) =
          coordinateQuarterTurnTwo (T u v)) :
    T = 0 := by
  let e0 : VecN 2 := coordinateBasisN ⟨0, by omega⟩
  let e1 : VecN 2 := coordinateBasisN ⟨1, by omega⟩
  have hR0 : coordinateQuarterTurnTwo e0 = e1 := by
    simpa [coordinateQuarterTurnTwo] using
      coordinatePlaneQuarterTurn_basis_left
        (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ (by
          intro heq
          have hv := congrArg Fin.val heq
          norm_num at hv)
  have hR1 : coordinateQuarterTurnTwo e1 = -e0 := by
    simpa [coordinateQuarterTurnTwo] using
      coordinatePlaneQuarterTurn_basis_right
        (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ (by
          intro heq
          have hv := congrArg Fin.val heq
          norm_num at hv)
  have hfixed : coordinateQuarterTurnTwo (T e0 e1) = T e0 e1 := by
    have h := hequiv e0 e1
    rw [hR0, hR1] at h
    have hswap : T e1 (-e0) = T e0 e1 := by
      rw [map_neg, hskew]
      simp
    rw [hswap] at h
    exact h.symm
  have h01 : T e0 e1 = 0 :=
    coordinateQuarterTurnTwo_fixed_eq_zero (T e0 e1) hfixed
  have hu (u : VecN 2) : u = u 0 • e0 + u 1 • e1 := by
    funext i
    fin_cases i <;> simp [e0, e1, coordinateBasisN]
  have hv (v : VecN 2) : v = v 0 • e0 + v 1 • e1 := by
    funext i
    fin_cases i <;> simp [e0, e1, coordinateBasisN]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [hu u, hv v]
  simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  have h10 : T e1 e0 = 0 := by
    rw [hskew, h01]
    simp
  rw [hzero e0, hzero e1, h01, h10]
  simp


/-! UNVERIFIED: the exact alternating-bilinear formulation below is
pending Muse validation. -/

/-- The n = 2 obstruction from the alternating condition alone.
The skew relation used in the coordinate proof is derived by
polarizing T u u = 0; it is not an additional hypothesis. -/
theorem twoDimensional_alternating_bilinear_equivariant_return_eq_zero
    (T : VecN 2 →ₗ[ℝ] VecN 2 →ₗ[ℝ] VecN 2)
    (halt : ∀ u, T u u = 0)
    (hequiv : ∀ u v,
      T (coordinateQuarterTurnTwo u)
        (coordinateQuarterTurnTwo v) =
          coordinateQuarterTurnTwo (T u v)) :
    T = 0 := by
  have hskew : ∀ u v, T u v = -T v u := by
    intro u v
    have h := halt (u + v)
    have hsum : T u v + T v u = 0 := by
      simpa [map_add, LinearMap.add_apply, halt u, halt v] using h
    have hsum' : T u v + T v u = 0 := by
      simpa only [add_comm] using hsum
    exact eq_neg_of_add_eq_zero_left hsum'
  exact twoDimensional_alternating_equivariant_return_eq_zero
    T halt hskew hequiv

end CRPCRD.SpatialClosure
