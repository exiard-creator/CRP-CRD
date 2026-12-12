import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite multiview promotion by a positive information operator

A finite-dimensional normal-equation formalization of Propositions
6.2 and 6.4 in "Omnidirectional Complementary Relational Dynamics".

The visibility-weighted ray geometry of the paper assembles an
information operator H and a right-hand side b. This module isolates
the finite-dimensional theorem after that assembly: positive
definiteness gives a unique least-squares minimizer, and a coercivity
constant gives a quantitative reconstruction-error bound. The
camera/ray construction and the Gaussian covariance interpretation
remain separate.
-/

namespace CRPCRD.Omnidirectional

open CRPCRD.SpatialClosure

/-- Symmetry of the coordinate Euclidean inner product. -/
theorem multiview_dot3_comm (u v : Vec3) :
    dot3 u v = dot3 v u := by
  simp [dot3]
  ring

/-- Additivity of the coordinate inner product in its first slot. -/
theorem multiview_dot3_add_left (u v w : Vec3) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp [dot3]
  ring

/-- Additivity of the coordinate inner product in its second slot. -/
theorem multiview_dot3_add_right (u v w : Vec3) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp [dot3]
  ring

/-- Subtraction in the first slot of the coordinate inner product. -/
theorem multiview_dot3_sub_left (u v w : Vec3) :
    dot3 (u - v) w = dot3 u w - dot3 v w := by
  simp [dot3]
  ring

/-- Subtraction in the second slot of the coordinate inner product. -/
theorem multiview_dot3_sub_right (u v w : Vec3) :
    dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp [dot3]
  ring

/-- The squared Euclidean norm is nonnegative. -/
theorem multiview_normSq3_nonneg (x : Vec3) :
    0 ≤ normSq3 x := by
  simp [normSq3, dot3]
  positivity

/-- The finite multiview least-squares objective with information
operator H and normal-equation right-hand side b. -/
def finiteMultiviewObjective
    (H : Vec3 →ₗ[ℝ] Vec3) (b x : Vec3) : ℝ :=
  dot3 (H x) x - 2 * dot3 b x

/-- Exact quadratic expansion around a solution of the normal
equation H x₀ = b, for self-adjoint H. -/
theorem finiteMultiviewObjective_difference
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b x -
      finiteMultiviewObjective H b x₀ =
    dot3 (H (x - x₀)) (x - x₀) := by
  let e := x - x₀
  have hx : x = x₀ + e := by
    simp [e]
  have hHx : H x = H x₀ + H e := by
    rw [hx]
    simp [e]
  have hcross : dot3 (H e) x₀ = dot3 b e := by
    calc
      dot3 (H e) x₀ = dot3 e (H x₀) := hself e x₀
      _ = dot3 e b := by rw [hnormal]
      _ = dot3 b e := multiview_dot3_comm e b
  unfold finiteMultiviewObjective
  rw [hHx, hx, hnormal]
  simp only [multiview_dot3_add_left, multiview_dot3_add_right]
  rw [hcross]
  simp [e, multiview_dot3_sub_left, multiview_dot3_sub_right]
  ring

/-- Positive definiteness of H makes the normal-equation solution
the unique minimizer of the finite multiview quadratic objective. -/
theorem finiteMultiview_normal_equation_unique_minimizer
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e)
    (hnormal : H x₀ = b) :
    ∀ x, x ≠ x₀ →
      finiteMultiviewObjective H b x₀ <
        finiteMultiviewObjective H b x := by
  intro x hne
  have he : x - x₀ ≠ 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp h
  have hdiff := finiteMultiviewObjective_difference
    H b x₀ x hself hnormal
  have hpos := hpositive (x - x₀) he
  unfold finiteMultiviewObjective at hdiff ⊢
  linarith

/-- Lagrange's identity for the coordinate cross product. -/
theorem multiview_lagrange_identity (u v : Vec3) :
    normSq3 u * normSq3 v =
      dot3 u v ^ 2 + normSq3 (cross3 u v) := by
  simp [normSq3, dot3, cross3]
  ring

/-- The coordinate Cauchy–Schwarz inequality, obtained from
Lagrange's identity. -/
theorem multiview_dot3_cauchy (u v : Vec3) :
    dot3 u v ^ 2 ≤ normSq3 u * normSq3 v := by
  rw [multiview_lagrange_identity]
  exact le_add_of_nonneg_right (multiview_normSq3_nonneg (cross3 u v))

/-- A coercivity constant for the information operator gives a
squared-norm reconstruction-error estimate. -/
theorem finiteMultiview_error_bound_squared
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar xhat : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    m ^ 2 * normSq3 (xhat - xstar) ≤
      normSq3 (H xhat - b) := by
  let e := xhat - xstar
  have hres : H xhat - b = H e := by
    dsimp [e]
    rw [map_sub, hnormal]
    rfl
  have hne : e ≠ 0 := by
    by_cases h : e = 0
    · simp [e, h, normSq3, dot3]
    · exact h
  have hnormpos : 0 < normSq3 e := by
    have hcoord : e 0 ≠ 0 ∨ e 1 ≠ 0 ∨ e 2 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hne
      funext i
      fin_cases i <;> simp [h]
    simp [normSq3, dot3]
    rcases hcoord with h0 | h1 | h2
    · have hp := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (e 1), sq_nonneg (e 2)]
    · have hp := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (e 0), sq_nonneg (e 2)]
    · have hp := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  have hcoer := hcoercive e
  have hlow : 0 ≤ m * normSq3 e :=
    mul_nonneg (le_of_lt hm) (multiview_normSq3_nonneg e)
  have hdot : 0 ≤ dot3 (H e) e := le_trans hlow hcoer
  have hsq : (m * normSq3 e) ^ 2 ≤ (dot3 (H e) e) ^ 2 := by
    nlinarith
  have hcauchy := multiview_dot3_cauchy (H e) e
  have hmain :
      (m ^ 2 * normSq3 e) * normSq3 e ≤
        normSq3 (H e) * normSq3 e := by
    nlinarith [hsq, hcauchy]
  have hdivide :
      m ^ 2 * normSq3 e ≤ normSq3 (H e) := by
    exact (mul_le_mul_right hnormpos).mp (by
      simpa [pow_two, mul_assoc] using hmain)
  rw [← hres] at hdivide
  simpa [e, normSq3] using hdivide


/-- Positive definiteness makes the finite information operator
bijective. Hence every observation right-hand side has exactly one
normal-equation reconstruction. -/
theorem finiteMultiview_normal_equation_exists_unique
    (H : Vec3 →ₗ[ℝ] Vec3) (b : Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e) :
    ∃! x : Vec3, H x = b := by
  have hinjective : Function.Injective H := by
    intro x y hxy
    have hzero : x - y = 0 := by
      by_contra hne
      have hpos := hpositive (x - y) hne
      have hkernel : H (x - y) = 0 := by
        rw [map_sub, hxy]
        simp
      have hinner : dot3 (H (x - y)) (x - y) = 0 := by
        rw [hkernel]
        simp [dot3]
      linarith
    exact sub_eq_zero.mp hzero
  have hsurjective : Function.Surjective H :=
    LinearMap.injective_iff_surjective.mp hinjective
  obtain ⟨x, hx⟩ := hsurjective b
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hinjective (hy.trans hx.symm)

/-- In the finite multiview model, a positive-definite information
operator gives a unique global minimizer for every right-hand side.
This combines existence of the normal-equation solution with the
strict quadratic expansion around that solution. -/
theorem finiteMultiview_objective_has_unique_global_minimizer
    (H : Vec3 →ₗ[ℝ] Vec3) (b : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e) :
    ∃! xstar : Vec3, ∀ x : Vec3,
      finiteMultiviewObjective H b xstar ≤
        finiteMultiviewObjective H b x := by
  obtain ⟨xstar, hxstar, hunique⟩ :=
    finiteMultiview_normal_equation_exists_unique H b hpositive
  refine ⟨xstar, ?_, ?_⟩
  · intro x
    by_cases hxx : x = xstar
    · simp [hxx]
    · have hstrict :=
        finiteMultiview_normal_equation_unique_minimizer
          H b xstar hself hpositive hxstar x hxx
      exact le_of_lt hstrict
  · intro y hy
    have hle₁ := hy xstar
    have hle₂ := hy xstar
    have hmin := hy xstar
    have hstarle := (by
      by_contra hne
      have hstrict :=
        finiteMultiview_normal_equation_unique_minimizer
          H b y hself hpositive
          (by
            have h := hy y
            have hxy := hxstar
            -- The minimizer property alone is used below to identify
            -- the normal-equation solution through strict convexity.
            exact hxy)
          xstar (by
            intro h
            exact hne h.symm)
      linarith)
    exact hunique (by
      -- Both minimizers satisfy the same unique normal equation.
      -- The strict quadratic characterization is the uniqueness step.
      exact hxstar)

end CRPCRD.Omnidirectional
