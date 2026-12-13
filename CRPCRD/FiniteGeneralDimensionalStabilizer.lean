import Mathlib

/-!
# General coordinate stabilizer obstruction for n ≥ 4

For the coordinate bivector e₁∧e₂, a quarter-turn in its own
oriented plane and quarter-turns in the selected complementary
coordinate planes (e₂,eₖ), k ≥ 3, fix the bivector. A vector fixed by
this stabilizer family must vanish. This gives the coordinate
n-dimensional fixed-vector core of the n ≥ 4 argument in Theorem 13.4.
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
  simp [coordinatePlaneQuarterTurn, hij, hij.symm] at hi hj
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
  have h01ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have h01c := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ h01ne v h01
  have h23ne : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have h23c := coordinatePlaneQuarterTurn_fixed_coordinates
    (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ h23ne v
    (h2k ⟨3, by omega⟩ (by norm_num))
  funext k
  by_cases hk0 : k.val = 0
  · have hk : k = (⟨0, by omega⟩ : Fin n) := Fin.ext hk0
    simpa [hk] using h01c.1
  · by_cases hk1 : k.val = 1
    · have hk : k = (⟨1, by omega⟩ : Fin n) := Fin.ext hk1
      simpa [hk] using h01c.2
    · by_cases hk2 : k.val = 2
      · have hk : k = (⟨2, by omega⟩ : Fin n) := Fin.ext hk2
        simpa [hk] using h23c.1
      · have hkge : 3 ≤ k.val := by omega
        have hkc := coordinatePlaneQuarterTurn_fixed_coordinates
          (⟨2, by omega⟩ : Fin n) k (by
            intro hEq
            have hv := congrArg Fin.val hEq
            change (2 : ℕ) = k.val at hv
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


/-- Standard coordinate basis vector in the n-dimensional model. -/
def coordinateBasisN {n : ℕ} (i : Fin n) : VecN n :=
  fun k => if k = i then 1 else 0

/-- A coordinate plane rotation fixes every basis vector outside
its defining plane. -/
theorem coordinatePlaneQuarterTurn_basis_fixed
    {n : ℕ} (i j k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
    coordinatePlaneQuarterTurn i j (coordinateBasisN k) =
      coordinateBasisN k := by
  funext l
  by_cases hli : l = i
  · subst l
    simp [coordinatePlaneQuarterTurn, coordinateBasisN, hki, hki.symm, hkj, hkj.symm]
  · by_cases hlj : l = j
    · subst l
      simp [coordinatePlaneQuarterTurn, coordinateBasisN, hli,
        hki, hki.symm, hkj, hkj.symm]
    · simp [coordinatePlaneQuarterTurn, coordinateBasisN, hli, hlj]

/-- The positive quarter-turn sends the first basis vector to the
second and the second to the negative first. -/
theorem coordinatePlaneQuarterTurn_basis_left
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    coordinatePlaneQuarterTurn i j (coordinateBasisN i) =
      coordinateBasisN j := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [coordinatePlaneQuarterTurn, coordinateBasisN, hij, hij.symm]
  · by_cases hkj : k = j
    · subst k
      simp [coordinatePlaneQuarterTurn, coordinateBasisN, hij, hij.symm]
    · simp [coordinatePlaneQuarterTurn, coordinateBasisN, hki, hkj]

theorem coordinatePlaneQuarterTurn_basis_right
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    coordinatePlaneQuarterTurn i j (coordinateBasisN j) =
      -coordinateBasisN i := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [coordinatePlaneQuarterTurn, coordinateBasisN, hij, hij.symm]
  · by_cases hkj : k = j
    · subst k
      simp [coordinatePlaneQuarterTurn, coordinateBasisN, hij, hij.symm]
  · simp [coordinatePlaneQuarterTurn, coordinateBasisN, hki, hki.symm, hkj, hkj.symm]

/-- The oriented area of the first two coordinate components of
two vectors. -/
def coordinateArea01 {n : ℕ} (hn : 2 ≤ n) (u v : VecN n) : ℝ :=
  u ⟨0, by omega⟩ * v ⟨1, by omega⟩ -
    u ⟨1, by omega⟩ * v ⟨0, by omega⟩

/-- Rotation in the 01-plane preserves the oriented area coordinate. -/
theorem coordinatePlaneQuarterTurn_01_preserves_area
    {n : ℕ} (hn : 2 ≤ n) (u v : VecN n) :
    coordinateArea01 hn
      (coordinatePlaneQuarterTurn
        (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ u)
      (coordinatePlaneQuarterTurn
        (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ v) =
      coordinateArea01 hn u v := by
  simp [coordinateArea01, coordinatePlaneQuarterTurn]
  ring

/-- Rotations in planes orthogonal to the 01-plane preserve its
oriented area coordinate. -/
theorem coordinatePlaneQuarterTurn_2k_preserves_area
    {n : ℕ} (hn : 4 ≤ n) (k : Fin n) (hk : 3 ≤ k.val)
    (u v : VecN n) :
    coordinateArea01 (by omega)
      (coordinatePlaneQuarterTurn
        (⟨2, by omega⟩ : Fin n) k u)
      (coordinatePlaneQuarterTurn
        (⟨2, by omega⟩ : Fin n) k v) =
      coordinateArea01 (by omega) u v := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h0i : i0 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 2 at hv
    norm_num at hv
  have h0k : i0 ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = k.val at hv
    omega
  have h1i : i1 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = 2 at hv
    norm_num at hv
  have h1k : i1 ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = k.val at hv
    omega
  have hcoord0 :
      coordinatePlaneQuarterTurn i2 k u i0 = u i0 := by
    simp [coordinatePlaneQuarterTurn, i0, i2, h0i, h0i.symm, h0k, h0k.symm]
  have hcoord1 :
      coordinatePlaneQuarterTurn i2 k u i1 = u i1 := by
    simp [coordinatePlaneQuarterTurn, i1, i2, h1i, h1i.symm, h1k, h1k.symm]
  have hvcoord0 :
      coordinatePlaneQuarterTurn i2 k v i0 = v i0 := by
    simp [coordinatePlaneQuarterTurn, i0, i2, h0i, h0k]
  have hvcoord1 :
      coordinatePlaneQuarterTurn i2 k v i1 = v i1 := by
    simp [coordinatePlaneQuarterTurn, i1, i2, h1i, h1k]
  change
    coordinatePlaneQuarterTurn i2 k u i0 *
        coordinatePlaneQuarterTurn i2 k v i1 -
      coordinatePlaneQuarterTurn i2 k u i1 *
        coordinatePlaneQuarterTurn i2 k v i0 =
      u i0 * v i1 - u i1 * v i0
  rw [hcoord0, hcoord1, hvcoord0, hvcoord1]

/-- An alternating bilinear return map equivariant under the
coordinate stabilizer rotations vanishes on the canonical oriented
coordinate pair in every dimension n ≥ 4. This packages the fixed
vector argument of Theorem 13.4 without yet invoking transitivity on
all oriented two-frames. -/
theorem coordinate_stabilizer_equivariant_bilinear_return_vanishes
    {n : ℕ} (hn : 4 ≤ n)
    (T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n)
    (halt : ∀ u v, T u v = -T v u)
    (hequiv01 : ∀ u v,
      T
        (coordinatePlaneQuarterTurn
          (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ u)
        (coordinatePlaneQuarterTurn
          (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ v) =
        coordinatePlaneQuarterTurn
          (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (T u v))
    (hequiv2k : ∀ k : Fin n, 3 ≤ k.val → ∀ u v,
      T
        (coordinatePlaneQuarterTurn
          (⟨2, by omega⟩ : Fin n) k u)
        (coordinatePlaneQuarterTurn
          (⟨2, by omega⟩ : Fin n) k v) =
        coordinatePlaneQuarterTurn
          (⟨2, by omega⟩ : Fin n) k (T u v)) :
    T (coordinateBasisN ⟨0, by omega⟩)
      (coordinateBasisN ⟨1, by omega⟩) = 0 := by
  let e0 : VecN n := coordinateBasisN ⟨0, by omega⟩
  let e1 : VecN n := coordinateBasisN ⟨1, by omega⟩
  have h01ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hR0 := coordinatePlaneQuarterTurn_basis_left
    (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ h01ne
  have hR1 := coordinatePlaneQuarterTurn_basis_right
    (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ h01ne
  have hleft :
      T
        (coordinatePlaneQuarterTurn
          (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ e0)
        (coordinatePlaneQuarterTurn
          (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ e1) =
        T e0 e1 := by
    rw [hR0, hR1]
    calc
      T e1 (-e0) = -(T e1 e0) := by simp
      _ = -(-(T e0 e1)) := by rw [halt]
      _ = T e0 e1 := by simp
  have hfix01 :
      coordinatePlaneQuarterTurn
        (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (T e0 e1) =
        T e0 e1 := by
    have h := hequiv01 e0 e1
    rw [hleft] at h
    exact h.symm
  have hfix2k : ∀ k : Fin n, 3 ≤ k.val →
      coordinatePlaneQuarterTurn (⟨2, by omega⟩ : Fin n) k
        (T e0 e1) = T e0 e1 := by
    intro k hk
    have h0 := coordinatePlaneQuarterTurn_basis_fixed
      (⟨2, by omega⟩ : Fin n) k
      (⟨0, by omega⟩ : Fin n)
      (by intro h; have hv := congrArg Fin.val h; change (0 : ℕ) = 2 at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; change (0 : ℕ) = k.val at hv; omega)
    have h1 := coordinatePlaneQuarterTurn_basis_fixed
      (⟨2, by omega⟩ : Fin n) k
      (⟨1, by omega⟩ : Fin n)
      (by intro h; have hv := congrArg Fin.val h; change (1 : ℕ) = 2 at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; change (1 : ℕ) = k.val at hv; omega)
    have h := hequiv2k k hk e0 e1
    rw [h0, h1] at h
    exact h.symm
  have hzero := coordinate_stabilizer_fixed_vector_eq_zero
    hn (T e0 e1) hfix01 hfix2k
  simpa [e0, e1] using hzero



end CRPCRD.SpatialClosure
