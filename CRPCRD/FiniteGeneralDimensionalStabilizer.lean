import Mathlib

/-!
# General coordinate stabilizer obstruction for n ≥ 4

For the coordinate bivector e₁∧e₂, rotations in its own oriented
plane and in every coordinate plane inside the orthogonal complement
fix the bivector. A vector fixed by this family of rotations must
vanish. This gives the coordinate n-dimensional fixed-vector core of
the n ≥ 4 argument in Theorem 13.4.
-/

namespace CRPCRD.SpatialClosure

abbrev VecN (n : ℕ) := Fin n → ℝ

/-- Positive quarter-turn in the coordinate plane spanned by two
distinct coordinate axes: eᵢ maps to eⱼ and eⱼ maps to -eᵢ. -/
def coordinatePlaneQuarterTurn {n : ℕ}
    (i j : Fin n) (v : VecN n) : VecN n :=
  fun k => if k = i then -v j else if k = j then v i else v k

/-- A vector fixed by a proper quarter-turn in a coordinate plane
has zero components along both axes of that plane. -/
theorem coordinatePlaneQuarterTurn_fixed_coordinates
    {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v : VecN n)
    (h : coordinatePlaneQuarterTurn i j v = v) :
    v i = 0 ∧ v j = 0 := by
  have hi := congrFun h i
  have hj := congrFun h j
  simp [coordinatePlaneQuarterTurn, hij] at hi hj
  constructor <;> linarith

/-- The common fixed-vector space of the coordinate stabilizer
rotations of e₁∧e₂ is zero in every dimension n ≥ 4.

The first rotation is in the 12-plane. The remaining family rotates
the second axis of the orthogonal complement against each coordinate
axis numbered 4 or higher. -/
theorem coordinate_stabilizer_fixed_vector_eq_zero
    {n : ℕ} (hn : 4 ≤ n) (v : VecN n)
    (h01 : coordinatePlaneQuarterTurn
      (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ v = v)
    (h2k : ∀ k : Fin n, 3 ≤ k.val →
      coordinatePlaneQuarterTurn (⟨2, by omega⟩ : Fin n) k v = v) :
    v = 0 := by
  have h01c := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by decide) v h01
  have h23c := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ (by decide) v
    (h2k ⟨3, by omega⟩ (by norm_num))
  funext k
  by_cases hk0 : k.val = 0
  · have hk : k = (⟨0, by omega⟩ : Fin n) := Fin.ext hk0
    subst k
    exact h01c.1
  · by_cases hk1 : k.val = 1
    · have hk : k = (⟨1, by omega⟩ : Fin n) := Fin.ext hk1
      subst k
      exact h01c.2
    · by_cases hk2 : k.val = 2
      · have hk : k = (⟨2, by omega⟩ : Fin n) := Fin.ext hk2
        subst k
        exact h23c.1
      · have hkge : 3 ≤ k.val := by omega
        have hkc := coordinatePlaneQuarterTurn_fixed_coordinates
          (⟨2, by omega⟩ : Fin n) k (by
            intro hEq
            have hv := congrArg Fin.val hEq
            simp at hv
            omega) v (h2k k hkge)
        exact hkc.2

/-- Any linear map from the one-dimensional oriented-area coordinate
to the n-dimensional vector representation vanishes when its output
is fixed by the full coordinate stabilizer family. -/
theorem coordinate_stabilizer_area_map_eq_zero
    {n : ℕ} (hn : 4 ≤ n)
    (T : ℝ →ₗ[ℝ] VecN n)
    (h01 : ∀ x, coordinatePlaneQuarterTurn
      (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (T x) = T x)
    (h2k : ∀ k : Fin n, 3 ≤ k.val → ∀ x,
      coordinatePlaneQuarterTurn (⟨2, by omega⟩ : Fin n) k (T x) = T x) :
    T = 0 := by
  apply LinearMap.ext
  intro x
  exact coordinate_stabilizer_fixed_vector_eq_zero hn (T x)
    (h01 x) (fun k hk => h2k k hk x)

end CRPCRD.SpatialClosure
