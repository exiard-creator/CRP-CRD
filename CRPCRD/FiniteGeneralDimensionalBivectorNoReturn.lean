import Mathlib
import CRPCRD.FiniteGeneralDimensionalStabilizer

/-!
# General-dimensional alternating bivector-to-vector obstruction

This module extends the coordinate stabilizer argument to every
finite dimension n ≥ 4. It works with an explicit alternating
bilinear pair map on coordinate vectors. Equivariance under all
coordinate-plane quarter-turns forces the image of every pair of
coordinate basis vectors to vanish; bilinearity then forces the
entire return map to be zero.

The result is a finite-dimensional coordinate formalization of the
n ≥ 4 obstruction in Theorem 13.4. It does not yet package the
argument as an abstract exterior-power representation on arbitrary
oriented Euclidean spaces.
-/

namespace CRPCRD.SpatialClosure

/-- A coordinate basis vector is fixed by a coordinate-plane
quarter-turn whenever its axis is outside the plane. -/
theorem coordinatePlaneQuarterTurn_basis_fixed_general
    {n : ℕ} (i j k : Fin n) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    coordinatePlaneQuarterTurn i j (coordinateBasisN k) =
      coordinateBasisN k := by
  funext l
  by_cases hli : l = i
  · subst l
    simp [coordinatePlaneQuarterTurn, coordinateBasisN,
      hij, hij.symm, hki, hki.symm, hkj, hkj.symm]
  · by_cases hlj : l = j
    · subst l
      simp [coordinatePlaneQuarterTurn, coordinateBasisN,
        hij, hij.symm, hki, hki.symm, hkj, hkj.symm]
    · simp [coordinatePlaneQuarterTurn, coordinateBasisN, hli, hlj]

/-- In dimension at least four, any two distinct coordinate axes
have two further distinct axes. -/
theorem exists_two_axes_complementary
    {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ k l : Fin n,
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra h
    push_neg at h
    have hsubset : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
      intro x hx
      by_cases hxi : x = i
      · simp [hxi]
      · have hxj := h x hxi
        simp [hxj]
    have hcard := Finset.card_le_card hsubset
    have hbound : Fintype.card (Fin n) ≤ 2 := by
      simpa [hij] using hcard
    simp at hbound
    omega
  obtain ⟨l, hli, hlj, hlk⟩ :
      ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    by_contra h
    push_neg at h
    have hsubset : (Finset.univ : Finset (Fin n)) ⊆ {i, j, k} := by
      intro x hx
      by_cases hxi : x = i
      · simp [hxi]
      · by_cases hxj : x = j
        · simp [hxj]
        · have hxk := h x hxi hxj
          simp [hxk]
    have hcard := Finset.card_le_card hsubset
    have hbound : Fintype.card (Fin n) ≤ 3 := by
      have hji : j ∉ ({i} : Finset (Fin n)) := by
        simp [hij.symm]
      have hki' : k ∉ insert j ({i} : Finset (Fin n)) := by
        simp [hki, hkj]
      have hik : i ≠ k := Ne.symm hki
      have hjk : j ≠ k := Ne.symm hkj
      have hthree : ({i, j, k} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_not_mem, hij, hik, hjk]
      exact hcard.trans (by simp [hthree])
    simp at hbound
    omega
  exact ⟨k, l, hki, hkj, hli, hlj, hlk⟩

/-- A vector fixed by the quarter-turn in the i,j plane and by
quarter-turns between one complementary axis k and every other
complementary axis must be zero. -/
theorem coordinate_stabilizer_fixed_vector_eq_zero_general
    {n : ℕ} (i j k l : Fin n)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (v : VecN n)
    (hijfix : coordinatePlaneQuarterTurn i j v = v)
    (hklfix : ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ k →
      coordinatePlaneQuarterTurn k m v = v) :
    v = 0 := by
  have hpair := coordinatePlaneQuarterTurn_fixed_coordinates
    i j hij v hijfix
  have hkl := coordinatePlaneQuarterTurn_fixed_coordinates
    k l (Ne.symm hlk) v (hklfix l hli hlj hlk)
  funext m
  by_cases hmi : m = i
  · subst m
    exact hpair.1
  · by_cases hmj : m = j
    · subst m
      exact hpair.2
    · by_cases hmk : m = k
      · subst m
        exact hkl.1
      · have hm := coordinatePlaneQuarterTurn_fixed_coordinates
          k m (Ne.symm hmk) v (hklfix m hmi hmj hmk)
        exact hm.2

/-- Every alternating bilinear return map that is equivariant under
all coordinate-plane quarter-turns is zero in finite dimension n≥4.
The hypotheses are precisely the coordinate form of SO(n)
equivariance needed for the stabilizer proof. -/
theorem finiteDimensional_alternating_equivariant_return_eq_zero
    {n : ℕ} (hn : 4 ≤ n)
    (T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n)
    (halt : ∀ u v, T u v = -T v u)
    (hequiv : ∀ i j : Fin n, i ≠ j → ∀ u v,
      T (coordinatePlaneQuarterTurn i j u)
        (coordinatePlaneQuarterTurn i j v) =
          coordinatePlaneQuarterTurn i j (T u v)) :
    T = 0 := by
  have hbasis : ∀ i j : Fin n,
      T (coordinateBasisN i) (coordinateBasisN j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      have h := halt (coordinateBasisN i) (coordinateBasisN i)
      ext m
      have hm := congrFun h m
      change (T (coordinateBasisN i) (coordinateBasisN i)) m =
        -(T (coordinateBasisN i) (coordinateBasisN i)) m at hm
      change (T (coordinateBasisN i) (coordinateBasisN i)) m = (0 : ℝ)
      nlinarith [hm]
    · obtain ⟨k, l, hki, hkj, hli, hlj, hlk⟩ :=
        exists_two_axes_complementary hn i j hij
      let ei := coordinateBasisN i
      let ej := coordinateBasisN j
      have hleft : T
          (coordinatePlaneQuarterTurn i j ei)
          (coordinatePlaneQuarterTurn i j ej) = T ei ej := by
        rw [coordinatePlaneQuarterTurn_basis_left i j hij,
          coordinatePlaneQuarterTurn_basis_right i j hij]
        calc
          T (coordinateBasisN j) (-coordinateBasisN i) =
              -T (coordinateBasisN j) (coordinateBasisN i) := by simp
          _ = -(-T (coordinateBasisN i) (coordinateBasisN j)) := by
                rw [halt]
          _ = T (coordinateBasisN i) (coordinateBasisN j) := by
                ext m
                simp
      have hfixij :
          coordinatePlaneQuarterTurn i j (T ei ej) = T ei ej := by
        have h := hequiv i j hij ei ej
        rw [hleft] at h
        exact h.symm
      have hfixkl : ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ k →
          coordinatePlaneQuarterTurn k m (T ei ej) = T ei ej := by
        intro m hmi hmj hmk
        have hei := coordinatePlaneQuarterTurn_basis_fixed_general
          k m i (Ne.symm hmk) (Ne.symm hki) (Ne.symm hmi)
        have hej := coordinatePlaneQuarterTurn_basis_fixed_general
          k m j (Ne.symm hmk) (Ne.symm hkj) (Ne.symm hmj)
        have h := hequiv k m (Ne.symm hmk) ei ej
        rw [hei, hej] at h
        exact h.symm
      exact coordinate_stabilizer_fixed_vector_eq_zero_general
        i j k l hij hki hkj hli hlj hlk (T ei ej) hfixij
        (fun m hmi hmj hmk => hfixkl m hmi hmj hmk)
  have hdecomp (v : VecN n) :
      v = ∑ i : Fin n, v i • coordinateBasisN i := by
    funext k
    simp [coordinateBasisN]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [hdecomp u, hdecomp v]
  simp only [map_sum, map_smul]
  simp [hbasis]

/-- For every finite dimension n ≥ 5, an alternating bilinear return
map that is equivariant under each coordinate-plane quarter-turn is
zero. The hypothesis names only this finite family of coordinate
rotations; it does not assert equivariance under arbitrary rotations. -/
theorem finiteDimensional_alternating_equivariant_return_eq_zero_of_five_le
    {n : ℕ} (hn : 5 ≤ n)
    (T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n)
    (halt : ∀ u v, T u v = -T v u)
    (hequiv : ∀ i j : Fin n, i ≠ j → ∀ u v,
      T (coordinatePlaneQuarterTurn i j u)
        (coordinatePlaneQuarterTurn i j v) =
          coordinatePlaneQuarterTurn i j (T u v)) :
    T = 0 := by
  exact finiteDimensional_alternating_equivariant_return_eq_zero
    (n := n) (by omega) T halt hequiv


end CRPCRD.SpatialClosure
