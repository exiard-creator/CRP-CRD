import Mathlib

/-!
# Cross-product identities in three dimensions

This file formalizes the coordinate cross product on ℝ³ and the
identities used in Proposition 13.9 and Theorem 13.11 of
"CRP/CRD Three-Dimensional Closure".

The formalization is deliberately explicit: vectors are functions
Fin 3 → ℝ, and the cross product is defined by its three coordinates.
-/

namespace CRPCRD.SpatialClosure

/-- A three-dimensional real vector represented by its coordinates. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Euclidean inner product in coordinates. -/
def dot3 (a b : Vec3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Squared Euclidean norm. -/
def normSq3 (a : Vec3) : ℝ := dot3 a a

/-- Scalar multiplication, written explicitly for coordinate vectors. -/
def smul3 (r : ℝ) (a : Vec3) : Vec3 := r • a

/-- The standard oriented cross product on ℝ³. -/
def cross3 (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- The cross product is orthogonal to its first input. -/
theorem dot3_left_cross_eq_zero (a b : Vec3) :
    dot3 a (cross3 a b) = 0 := by
  simp [dot3, cross3]
  ring

/-- The cross product is orthogonal to its second input. -/
theorem dot3_right_cross_eq_zero (a b : Vec3) :
    dot3 b (cross3 a b) = 0 := by
  simp [dot3, cross3]
  ring

/--
First vector triple-product identity:
a × (a × b) = a (a · b) - b |a|².
-/
theorem cross3_left_triple_product (a b : Vec3) :
    cross3 a (cross3 a b) =
      smul3 (dot3 a b) a - smul3 (normSq3 a) b := by
  ext i
  fin_cases i <;> simp [cross3, dot3, normSq3, smul3] <;> ring

/--
Second vector triple-product identity:
b × (a × b) = a |b|² - b (a · b).
-/
theorem cross3_right_triple_product (a b : Vec3) :
    cross3 b (cross3 a b) =
      smul3 (normSq3 b) a - smul3 (dot3 a b) b := by
  ext i
  fin_cases i <;> simp [cross3, dot3, normSq3, smul3] <;> ring

/--
Theorem 13.11's algebraic content: both repeated cross products are
explicit linear combinations of the original two vectors. Consequently
they lie in the linear span of those vectors.
-/
theorem repeated_cross_products_are_linear_combinations
    (a b : Vec3) :
    (cross3 a (cross3 a b) =
        smul3 (dot3 a b) a - smul3 (normSq3 a) b) ∧
    (cross3 b (cross3 a b) =
        smul3 (normSq3 b) a - smul3 (dot3 a b) b) :=
  ⟨cross3_left_triple_product a b, cross3_right_triple_product a b⟩

/-- The first repeated cross product belongs to the span of the inputs. -/
theorem cross3_left_mem_span (a b : Vec3) :
    cross3 a (cross3 a b) ∈
      Submodule.span ℝ ({a, b} : Set Vec3) := by
  rw [cross3_left_triple_product]
  have ha : a ∈ Submodule.span ℝ ({a, b} : Set Vec3) :=
    Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℝ ({a, b} : Set Vec3) :=
    Submodule.subset_span (by simp)
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ hb)

/-- The second repeated cross product belongs to the span of the inputs. -/
theorem cross3_right_mem_span (a b : Vec3) :
    cross3 b (cross3 a b) ∈
      Submodule.span ℝ ({a, b} : Set Vec3) := by
  rw [cross3_right_triple_product]
  have ha : a ∈ Submodule.span ℝ ({a, b} : Set Vec3) :=
    Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℝ ({a, b} : Set Vec3) :=
    Submodule.subset_span (by simp)
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ hb)

/-- Both repeated cross products stay in the original two-vector span. -/
theorem repeated_cross_products_stay_in_span (a b : Vec3) :
    cross3 a (cross3 a b) ∈ Submodule.span ℝ ({a, b} : Set Vec3) ∧
    cross3 b (cross3 a b) ∈ Submodule.span ℝ ({a, b} : Set Vec3) :=
  ⟨cross3_left_mem_span a b, cross3_right_mem_span a b⟩

/-- Reversing the two inputs reverses the cross-product orientation. -/
theorem cross3_swap (a b : Vec3) :
    cross3 a b = -cross3 b a := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- The cross product of a vector with itself vanishes. -/
theorem cross3_self (a : Vec3) :
    cross3 a a = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- The cross product is additive in its first argument. -/
theorem cross3_add_left (a b c : Vec3) :
    cross3 (a + b) c = cross3 a c + cross3 b c := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- The cross product is additive in its second argument. -/
theorem cross3_add_right (a b c : Vec3) :
    cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Scalar linearity of the cross product in its first argument. -/
theorem cross3_smul_left (r : ℝ) (a b : Vec3) :
    cross3 (r • a) b = r • cross3 a b := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Scalar linearity of the cross product in its second argument. -/
theorem cross3_smul_right (r : ℝ) (a b : Vec3) :
    cross3 a (r • b) = r • cross3 a b := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/--
Lagrange's identity for the coordinate cross product:
|a × b|² = |a|² |b|² - (a · b)².
-/
theorem normSq3_cross3 (a b : Vec3) :
    normSq3 (cross3 a b) =
      normSq3 a * normSq3 b - (dot3 a b) ^ 2 := by
  simp [normSq3, dot3, cross3]
  ring

/--
Cyclic invariance of the scalar triple product:
a · (b × c) = b · (c × a).
-/
theorem dot3_cross3_cyclic (a b c : Vec3) :
    dot3 a (cross3 b c) = dot3 b (cross3 c a) := by
  simp [dot3, cross3]
  ring

/--
Swapping two arguments of the scalar triple product reverses its sign.
-/
theorem dot3_cross3_swap_first_two (a b c : Vec3) :
    dot3 a (cross3 b c) = -dot3 b (cross3 a c) := by
  simp [dot3, cross3]
  ring

/--
The general vector triple-product identity (BAC-CAB):
(a × b) × c = b (a · c) - a (b · c).
-/
theorem cross3_cross3_right_triple_product (a b c : Vec3) :
    cross3 (cross3 a b) c =
      smul3 (dot3 a c) b - smul3 (dot3 b c) a := by
  ext i
  fin_cases i <;> simp [cross3, dot3, smul3] <;> ring

/--
If c is orthogonal to both a and b, then c is annihilated by
crossing it with the generated normal a × b.
-/
theorem cross3_normal_cross_orthogonal_eq_zero
    (a b c : Vec3)
    (hac : dot3 a c = 0)
    (hbc : dot3 b c = 0) :
    cross3 (cross3 a b) c = 0 := by
  rw [cross3_cross3_right_triple_product, hac, hbc]
  simp [smul3]

/-- The squared coordinate norm is always nonnegative. -/
theorem normSq3_nonneg (a : Vec3) : 0 ≤ normSq3 a := by
  unfold normSq3 dot3
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)

/--
Cauchy–Schwarz in the coordinate inner product, derived from
Lagrange's cross-product identity.
-/
theorem dot3_cauchy_schwarz_sq (a b : Vec3) :
    (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
  have h := normSq3_cross3 a b
  have hp := normSq3_nonneg (cross3 a b)
  nlinarith

/-- A coordinate vector has zero squared norm exactly when it is zero. -/
theorem normSq3_eq_zero_iff (a : Vec3) :
    normSq3 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 at h
    have h0 : a 0 = 0 := by
      nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
    have h1 : a 1 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)]
    have h2 : a 2 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    funext i
    fin_cases i <;> assumption
  · intro h
    rw [h]
    simp [normSq3, dot3]

/--
Equality in the coordinate Cauchy–Schwarz inequality holds exactly
when the cross product vanishes.
-/
theorem dot3_cauchy_schwarz_eq_iff_cross3_eq_zero
    (a b : Vec3) :
    (dot3 a b) ^ 2 = normSq3 a * normSq3 b ↔
      cross3 a b = 0 := by
  constructor
  · intro h
    have hnorm : normSq3 (cross3 a b) = 0 := by
      rw [normSq3_cross3]
      linarith
    exact (normSq3_eq_zero_iff (cross3 a b)).mp hnorm
  · intro hcross
    have hnorm : normSq3 (cross3 a b) = 0 := by
      rw [hcross]
      simp [normSq3, dot3]
    rw [normSq3_cross3] at hnorm
    linarith

/--
The three-dimensional cross product vanishes exactly when the
two input vectors are linearly dependent: either the first vector is
zero, or the second is a scalar multiple of the first.
-/
theorem cross3_eq_zero_iff_parallel (a b : Vec3) :
    cross3 a b = 0 ↔ a = 0 ∨ ∃ c : ℝ, b = c • a := by
  constructor
  · intro hcross
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have hnorm : normSq3 a ≠ 0 := by
        intro hz
        exact ha ((normSq3_eq_zero_iff a).mp hz)
      have htriple := cross3_left_triple_product a b
      rw [hcross] at htriple
      simp [cross3] at htriple
      have hcoord : ∀ i, normSq3 a * b i = dot3 a b * a i := by
        intro i
        have hi := congrFun htriple i
        have hi' : 0 = dot3 a b * a i - normSq3 a * b i := by
          fin_cases i <;> simpa [smul3] using hi
        nlinarith [hi']
      refine ⟨dot3 a b / normSq3 a, ?_⟩
      ext i
      have hi := hcoord i
      simp
      field_simp [hnorm]
      nlinarith
  · rintro (ha | ⟨c, hb⟩)
    · simp [ha, cross3]
    · rw [hb, cross3_smul_right, cross3_self]
      simp

/--
If the first vector is nonzero and the second is not its scalar
multiple, the generated third direction is nonzero. This is the
nondegeneracy clause in Proposition 13.9.
-/
theorem cross3_ne_zero_of_independent_pair
    (a b : Vec3) (ha : a ≠ 0)
    (hparallel : ¬ ∃ c : ℝ, b = c • a) :
    cross3 a b ≠ 0 := by
  intro hzero
  have hdep := (cross3_eq_zero_iff_parallel a b).mp hzero
  rcases hdep with h | ⟨c, hc⟩
  · exact ha h
  · exact hparallel ⟨c, hc⟩

/-- Under the same nondegeneracy condition, the generated third
direction has strictly positive squared length. -/
theorem cross3_normSq_pos_of_independent_pair
    (a b : Vec3) (ha : a ≠ 0)
    (hparallel : ¬ ∃ c : ℝ, b = c • a) :
    0 < normSq3 (cross3 a b) := by
  have hne : normSq3 (cross3 a b) ≠ 0 := by
    intro hz
    exact cross3_ne_zero_of_independent_pair a b ha hparallel
      ((normSq3_eq_zero_iff (cross3 a b)).mp hz)
  have hnonneg := normSq3_nonneg (cross3 a b)
  by_contra hnot
  have hz : normSq3 (cross3 a b) = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  exact hne hz

/-- The generated third direction is nonzero and orthogonal to
both inputs whenever the input pair is linearly independent. -/
theorem cross3_is_nonzero_and_orthogonal
    (a b : Vec3) (ha : a ≠ 0)
    (hparallel : ¬ ∃ c : ℝ, b = c • a) :
    cross3 a b ≠ 0 ∧
      dot3 a (cross3 a b) = 0 ∧
      dot3 b (cross3 a b) = 0 :=
  ⟨cross3_ne_zero_of_independent_pair a b ha hparallel,
    dot3_left_cross_eq_zero a b,
    dot3_right_cross_eq_zero a b⟩

/-- The scalar triple product is alternating in its three inputs. -/

theorem dot3_cross3_swap_last_two (a b c : Vec3) :
    dot3 a (cross3 b c) = -dot3 a (cross3 c b) := by
  rw [cross3_swap c b]
  simp [dot3]
  ring

/-- The scalar triple product vanishes when two of its inputs agree. -/
theorem dot3_cross3_repeated_left (a c : Vec3) :
    dot3 a (cross3 a c) = 0 :=
  dot3_left_cross_eq_zero a c

theorem dot3_cross3_repeated_right (a b : Vec3) :
    dot3 b (cross3 a b) = 0 :=
  dot3_right_cross_eq_zero a b

/-- The scalar triple product is invariant under cyclic permutation. -/
theorem dot3_cross3_cyclic_right (a b c : Vec3) :
    dot3 a (cross3 b c) = dot3 c (cross3 a b) := by
  calc
    dot3 a (cross3 b c) = dot3 b (cross3 c a) :=
      dot3_cross3_cyclic a b c
    _ = dot3 c (cross3 a b) :=
      dot3_cross3_cyclic b c a

/-- The scalar triple product changes sign under an adjacent swap
of its first two arguments. -/
theorem dot3_cross3_swap_first_two_alt (a b c : Vec3) :
    dot3 a (cross3 b c) = -dot3 b (cross3 a c) :=
  dot3_cross3_swap_first_two a b c

/-- The determinant-like scalar triple product is zero precisely
when the third vector is orthogonal to the normal generated by
the first two vectors. -/
theorem dot3_cross3_eq_zero_iff
    (a b c : Vec3) :
    dot3 a (cross3 b c) = 0 ↔
      dot3 b (cross3 c a) = 0 := by
  rw [dot3_cross3_cyclic]

end CRPCRD.SpatialClosure
