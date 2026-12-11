import Mathlib

/-!
# A four-dimensional stabilizer obstruction

This module isolates the coordinate fixed-vector argument used by the
n ≥ 4 nonexistence part of Theorem 13.4. Two independent proper
quarter-turns stabilize the oriented 12-plane area coordinate. Their
common fixed subspace in the vector representation is zero.

This is a coordinate stabilizer lemma only. It does not yet define the
full exterior-square representation or formalize the equivariant-map
classification in Theorem 13.4.
-/

namespace CRPCRD.SpatialClosure

/-- A four-dimensional real coordinate vector. -/
abbrev Vec4 := Fin 4 → ℝ

/-- Proper quarter-turn in the first coordinate plane. -/
def quarterTurn12 (v : Vec4) : Vec4 :=
  ![-v 1, v 0, v 2, v 3]

/-- Proper quarter-turn in the complementary coordinate plane. -/
def quarterTurn34 (v : Vec4) : Vec4 :=
  ![v 0, v 1, -v 3, v 2]

/-- The two stabilizer rotations are both of order four. -/
theorem quarterTurn12_fourth_power (v : Vec4) :
    quarterTurn12 (quarterTurn12 (quarterTurn12 (quarterTurn12 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn12]

theorem quarterTurn34_fourth_power (v : Vec4) :
    quarterTurn34 (quarterTurn34 (quarterTurn34 (quarterTurn34 v))) = v := by
  ext i
  fin_cases i <;> simp [quarterTurn34]


/-- Both stabilizer transformations preserve the Euclidean inner
product. -/
def dot4 (u v : Vec4) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def normSq4 (v : Vec4) : ℝ := dot4 v v

theorem quarterTurn12_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn12 u) (quarterTurn12 v) = dot4 u v := by
  simp [dot4, quarterTurn12]
  ring

theorem quarterTurn34_preserves_dot (u v : Vec4) :
    dot4 (quarterTurn34 u) (quarterTurn34 v) = dot4 u v := by
  simp [dot4, quarterTurn34]
  ring

theorem quarterTurn12_preserves_normSq (v : Vec4) :
    normSq4 (quarterTurn12 v) = normSq4 v :=
  quarterTurn12_preserves_dot v v

theorem quarterTurn34_preserves_normSq (v : Vec4) :
    normSq4 (quarterTurn34 v) = normSq4 v :=
  quarterTurn34_preserves_dot v v

/-- The two independent plane rotations commute. -/
theorem quarterTurn12_commute_quarterTurn34 (v : Vec4) :
    quarterTurn12 (quarterTurn34 v) =
      quarterTurn34 (quarterTurn12 v) := by
  ext i
  fin_cases i <;> simp [quarterTurn12, quarterTurn34]

/-- The oriented area coordinate of the 12-plane is invariant under
the quarter-turn in that plane. -/
def area12 (u v : Vec4) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem quarterTurn12_preserves_area12 (u v : Vec4) :
    area12 (quarterTurn12 u) (quarterTurn12 v) = area12 u v := by
  simp [area12, quarterTurn12]
  ring

/-- The complementary-plane quarter-turn leaves the 12-plane area
coordinate unchanged. -/
theorem quarterTurn34_preserves_area12 (u v : Vec4) :
    area12 (quarterTurn34 u) (quarterTurn34 v) = area12 u v := by
  rfl

/-- A vector fixed by the first-plane quarter-turn has zero first
two coordinates. -/
theorem quarterTurn12_fixed_first_coordinates (v : Vec4)
    (h : quarterTurn12 v = v) :
    v 0 = 0 ∧ v 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [quarterTurn12] at h0 h1
  constructor <;> linarith

/-- A vector fixed by the complementary-plane quarter-turn has zero
last two coordinates. -/
theorem quarterTurn34_fixed_last_coordinates (v : Vec4)
    (h : quarterTurn34 v = v) :
    v 2 = 0 ∧ v 3 = 0 := by
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [quarterTurn34] at h2 h3
  constructor <;> linarith

/-- The common fixed subspace of the two stabilizer rotations is
trivial. -/
theorem common_stabilizer_fixed_vector_eq_zero (v : Vec4)
    (h12 : quarterTurn12 v = v)
    (h34 : quarterTurn34 v = v) :
    v = 0 := by
  obtain ⟨h0, h1⟩ := quarterTurn12_fixed_first_coordinates v h12
  obtain ⟨h2, h3⟩ := quarterTurn34_fixed_last_coordinates v h34
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- Any output invariant under both stabilizer rotations must vanish.
This is the fixed-vector obstruction in the coordinate n = 4 model. -/
theorem stabilizer_invariant_output_eq_zero
    (F : ℝ → Vec4) (x : ℝ)
    (h12 : quarterTurn12 (F x) = F x)
    (h34 : quarterTurn34 (F x) = F x) :
    F x = 0 :=
  common_stabilizer_fixed_vector_eq_zero (F x) h12 h34


/-- A linear map from the stabilized 12-plane area coordinate into
the four-dimensional vector representation must vanish if it is
equivariant under the two stabilizer rotations. This is the
one-coordinate linear-map form of the n = 4 obstruction. -/
theorem equivariant_area_coordinate_map_eq_zero
    (T : ℝ →ₗ[ℝ] Vec4)
    (h12 : ∀ x, quarterTurn12 (T x) = T x)
    (h34 : ∀ x, quarterTurn34 (T x) = T x) :
    T = 0 := by
  apply LinearMap.ext
  intro x
  exact stabilizer_invariant_output_eq_zero T x (h12 x) (h34 x)


/-- Six real coordinates for the bivector basis
(e₁∧e₂, e₁∧e₃, e₁∧e₄, e₂∧e₃, e₂∧e₄, e₃∧e₄). -/
abbrev Bivector4 := Fin 6 → ℝ

/-- The induced action of the 12-plane quarter-turn on bivector
coordinates. -/
def quarterTurn12Bivector (b : Bivector4) : Bivector4 :=
  ![b 0, -b 3, -b 4, b 1, b 2, b 5]

/-- The induced action of the complementary 34-plane quarter-turn
on bivector coordinates. -/
def quarterTurn34Bivector (b : Bivector4) : Bivector4 :=
  ![b 0, -b 2, b 1, -b 4, b 3, b 5]

/-- The oriented 12-plane bivector is fixed by both stabilizer
rotations. -/
def plane12Bivector : Bivector4 := ![1, 0, 0, 0, 0, 0]

theorem quarterTurn12Bivector_fixes_plane12 :
    quarterTurn12Bivector plane12Bivector = plane12Bivector := by
  ext i
  fin_cases i <;> simp [quarterTurn12Bivector, plane12Bivector]

theorem quarterTurn34Bivector_fixes_plane12 :
    quarterTurn34Bivector plane12Bivector = plane12Bivector := by
  ext i
  fin_cases i <;> simp [quarterTurn34Bivector, plane12Bivector]

/-- An equivariant linear map from the six-dimensional bivector
coordinate representation to the vector representation must send
the 12-plane bivector to zero. -/
theorem equivariant_bivector_map_vanishes_on_plane12
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h12 : ∀ b, T (quarterTurn12Bivector b) =
      quarterTurn12 (T b))
    (h34 : ∀ b, T (quarterTurn34Bivector b) =
      quarterTurn34 (T b)) :
    T plane12Bivector = 0 := by
  apply common_stabilizer_fixed_vector_eq_zero
  · rw [← h12 plane12Bivector, quarterTurn12Bivector_fixes_plane12]
  · rw [← h34 plane12Bivector, quarterTurn34Bivector_fixes_plane12]

/-- If an equivariant linear map is additionally known to be
determined by the 12-plane bivector coordinate, the stabilizer
argument forces that map to vanish. The additional determination
hypothesis is stated explicitly rather than inferred. -/
theorem equivariant_bivector_map_eq_zero_of_plane12_spanning
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h12 : ∀ b, T (quarterTurn12Bivector b) =
      quarterTurn12 (T b))
    (h34 : ∀ b, T (quarterTurn34Bivector b) =
      quarterTurn34 (T b))
    (hspan : ∀ b, ∃ c : ℝ, b = c • plane12Bivector) :
    T = 0 := by
  apply LinearMap.ext
  intro b
  obtain ⟨c, rfl⟩ := hspan b
  rw [map_smul, equivariant_bivector_map_vanishes_on_plane12 T h12 h34]
  simp


/-- Euclidean inner product on the six bivector coordinates. -/
def dotBivector4 (b c : Bivector4) : ℝ :=
  b 0 * c 0 + b 1 * c 1 + b 2 * c 2 +
    b 3 * c 3 + b 4 * c 4 + b 5 * c 5

def normSqBivector4 (b : Bivector4) : ℝ :=
  dotBivector4 b b

theorem quarterTurn12Bivector_preserves_dot (b c : Bivector4) :
    dotBivector4 (quarterTurn12Bivector b)
      (quarterTurn12Bivector c) = dotBivector4 b c := by
  simp [dotBivector4, quarterTurn12Bivector]
  ring

theorem quarterTurn34Bivector_preserves_dot (b c : Bivector4) :
    dotBivector4 (quarterTurn34Bivector b)
      (quarterTurn34Bivector c) = dotBivector4 b c := by
  simp [dotBivector4, quarterTurn34Bivector]
  ring

theorem quarterTurn12Bivector_preserves_normSq (b : Bivector4) :
    normSqBivector4 (quarterTurn12Bivector b) =
      normSqBivector4 b :=
  quarterTurn12Bivector_preserves_dot b b

theorem quarterTurn34Bivector_preserves_normSq (b : Bivector4) :
    normSqBivector4 (quarterTurn34Bivector b) =
      normSqBivector4 b :=
  quarterTurn34Bivector_preserves_dot b b

/-- The two induced bivector actions commute, as do the underlying
rotations in orthogonal coordinate planes. -/
theorem quarterTurn12Bivector_commute_quarterTurn34Bivector
    (b : Bivector4) :
    quarterTurn12Bivector (quarterTurn34Bivector b) =
      quarterTurn34Bivector (quarterTurn12Bivector b) := by
  ext i
  fin_cases i <;> simp [quarterTurn12Bivector, quarterTurn34Bivector]

/-- Any bivector fixed by both stabilizer actions has zero image
under an equivariant map into the four-dimensional vector
representation. -/
theorem equivariant_bivector_map_vanishes_on_common_fixed
    (T : Bivector4 →ₗ[ℝ] Vec4)
    (h12 : ∀ b, T (quarterTurn12Bivector b) =
      quarterTurn12 (T b))
    (h34 : ∀ b, T (quarterTurn34Bivector b) =
      quarterTurn34 (T b))
    (b : Bivector4)
    (hb12 : quarterTurn12Bivector b = b)
    (hb34 : quarterTurn34Bivector b = b) :
    T b = 0 := by
  apply common_stabilizer_fixed_vector_eq_zero
  · rw [← h12 b, hb12]
  · rw [← h34 b, hb34]

end CRPCRD.SpatialClosure
