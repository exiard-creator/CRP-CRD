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

end CRPCRD.SpatialClosure
