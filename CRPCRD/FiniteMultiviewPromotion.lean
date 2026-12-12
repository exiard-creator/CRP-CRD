import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite multiview ray promotion

A finite coordinate formalization of the normal-equation structure
in Section 6 of "Omnidirectional Complementary Relational Dynamics".

Each calibrated unit ray contributes the orthogonal projector onto
its transverse plane. Weighted sums give the information matrix and
right-hand side. The module proves projector orthogonality and
self-adjointness, then proves uniqueness of the quadratic promotion
whenever the assembled information operator is positive definite.
Visibility weights and transverse corrections are included in the
finite data model. The continuum camera model and statistical
Gaussian covariance interpretation remain separate.
-/

namespace CRPCRD.Omnidirectional

open CRPCRD.SpatialClosure

/-- Symmetry of the coordinate Euclidean inner product. -/
theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp [dot3]
  ring

/-- Additivity of the coordinate inner product in its first slot. -/
theorem dot3_add_left (u v w : Vec3) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp [dot3]
  ring

/-- Additivity of the coordinate inner product in its second slot. -/
theorem dot3_add_right (u v w : Vec3) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp [dot3]
  ring

/-- Homogeneity of the coordinate inner product in its first slot. -/
theorem dot3_smul_left (a : ℝ) (u v : Vec3) :
    dot3 (a • u) v = a * dot3 u v := by
  simp [dot3]
  ring

/-- Homogeneity of the coordinate inner product in its second slot. -/
theorem dot3_smul_right (a : ℝ) (u v : Vec3) :
    dot3 u (a • v) = a * dot3 u v := by
  simp [dot3]
  ring

/-- Orthogonal projector onto the plane transverse to a unit ray r:
Pᵣ x = x − (r·x)r. -/
def transverseRayProjector (r : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun x := x - (dot3 r x) • r
  map_add' x y := by
    ext i
    simp [dot3, Fin.sum_univ_succ]
    ring
  map_smul' a x := by
    ext i
    simp [dot3, Fin.sum_univ_succ]
    ring

/-- The transverse projector annihilates its defining unit ray. -/
theorem transverseRayProjector_ray
    (r : Vec3) (hr : normSq3 r = 1) :
    transverseRayProjector r r = 0 := by
  ext i
  simp [transverseRayProjector, normSq3, dot3, hr]

/-- The transverse projector produces a vector orthogonal to the
unit ray. -/
theorem transverseRayProjector_orthogonal
    (r x : Vec3) (hr : normSq3 r = 1) :
    dot3 r (transverseRayProjector r x) = 0 := by
  simp [transverseRayProjector, dot3_add_right, dot3_smul_right,
    normSq3, dot3, hr]
  ring

/-- The transverse projector is self-adjoint. -/
theorem transverseRayProjector_selfAdjoint
    (r : Vec3) (hr : normSq3 r = 1) (x y : Vec3) :
    dot3 (transverseRayProjector r x) y =
      dot3 x (transverseRayProjector r y) := by
  simp [transverseRayProjector, dot3_add_left, dot3_add_right,
    dot3_smul_left, dot3_smul_right, dot3_comm]
  ring

/-- The quadratic form of a transverse projector is the squared
norm of the projected vector. -/
theorem transverseRayProjector_quadratic
    (r x : Vec3) (hr : normSq3 r = 1) :
    dot3 (transverseRayProjector r x) x =
      normSq3 (transverseRayProjector r x) := by
  have horth := transverseRayProjector_orthogonal r x hr
  have hdecomp :
      x = transverseRayProjector r x + (dot3 r x) • r := by
    ext i
    simp [transverseRayProjector]
  rw [hdecomp, dot3_add_right, dot3_smul_right, horth]
  simp [normSq3, dot3]

/-- A finite family of calibrated rays, nonnegative visibility
weights, camera centers, and transverse correction vectors. -/
structure FiniteMultiviewData (n : ℕ) where
  ray : Fin n → Vec3
  center : Fin n → Vec3
  correction : Fin n → Vec3
  visibility : Fin n → ℝ
  unit_ray : ∀ q, normSq3 (ray q) = 1
  visibility_nonneg : ∀ q, 0 ≤ visibility q

/-- The visibility-weighted information operator
H = Σq πq PqᵀPq. For orthogonal projectors Pq, this is Σq πq Pq. -/
def finiteMultiviewInformation {n : ℕ}
    (D : FiniteMultiviewData n) : Vec3 →ₗ[ℝ] Vec3 :=
  ∑ q : Fin n, D.visibility q •
    transverseRayProjector (D.ray q)

/-- The right-hand side of the visibility-weighted normal equation:
b = Σq πq Pqᵀ(Pq cq + eq). -/
def finiteMultiviewRightHandSide {n : ℕ}
    (D : FiniteMultiviewData n) : Vec3 :=
  ∑ q : Fin n, D.visibility q •
    transverseRayProjector (D.ray q)
      (transverseRayProjector (D.ray q) (D.center q) +
        D.correction q)

/-- The assembled multiview information operator is self-adjoint. -/
theorem finiteMultiviewInformation_selfAdjoint
    {n : ℕ} (D : FiniteMultiviewData n) (x y : Vec3) :
    dot3 (finiteMultiviewInformation D x) y =
      dot3 x (finiteMultiviewInformation D y) := by
  simp [finiteMultiviewInformation, dot3_add_left, dot3_smul_left,
    dot3_smul_right]
  apply Finset.sum_congr rfl
  intro q hq
  exact transverseRayProjector_selfAdjoint
    (D.ray q) (D.unit_ray q) x y

/-- The assembled information operator has a nonnegative quadratic
form whenever all visibility weights are nonnegative. -/
theorem finiteMultiviewInformation_quadratic_nonneg
    {n : ℕ} (D : FiniteMultiviewData n) (x : Vec3) :
    0 ≤ dot3 (finiteMultiviewInformation D x) x := by
  simp [finiteMultiviewInformation, dot3_add_left, dot3_smul_left]
  apply Finset.sum_nonneg
  intro q hq
  rw [transverseRayProjector_quadratic
    (D.ray q) x (D.unit_ray q)]
  exact mul_nonneg (D.visibility_nonneg q)
    (add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Quadratic objective associated with an information operator and
its normal-equation right-hand side. -/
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
  unfold finiteMultiviewObjective
  rw [hHx, hx, hnormal, dot3_add_left, dot3_add_right,
    dot3_add_left, dot3_add_right]
  have hcross : dot3 (H e) x₀ = dot3 b e := by
    calc
      dot3 (H e) x₀ = dot3 e (H x₀) := hself e x₀
      _ = dot3 e b := by rw [hnormal]
      _ = dot3 b e := dot3_comm e b
  rw [hcross]
  simp [e, dot3_sub_left, dot3_sub_right]
  ring

/-- Positive definiteness of the assembled information operator
makes the normal-equation solution the unique minimizer of the
finite multiview quadratic objective. -/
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

/-- A positive coercivity constant supplies the finite-dimensional
least-squares error bound in squared norm. -/
theorem finiteMultiview_error_bound_squared
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar xhat : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    m ^ 2 * normSq3 (xhat - xstar) ≤
      normSq3 (H xhat - b) := by
  let e := xhat - xstar
  have hres : H xhat - b = H e := by
    dsimp [e]
    rw [map_sub, hnormal]
    rfl
  have hcoer := hcoercive e
  have hpair : dot3 (H e) e = dot3 (H e) e := rfl
  have hcauchy :
      (dot3 (H e) e) ^ 2 ≤
        normSq3 (H e) * normSq3 e := by
    have hlagrange :
        normSq3 (H e) * normSq3 e -
          (dot3 (H e) e) ^ 2 =
            normSq3 (cross3 (H e) e) := by
      simp [normSq3, dot3, cross3]
      ring
    rw [← hlagrange]
    positivity
  have hnorme : 0 ≤ normSq3 e := by
    simp [normSq3, dot3]
    positivity
  have hdot_nonneg : 0 ≤ dot3 (H e) e :=
    le_trans (mul_nonneg (le_of_lt hm) hnorme) hcoer
  have hsq := sq_le_sq₀ hdot_nonneg (le_trans
    (mul_nonneg (le_of_lt hm) hnorme) hcoer) hcoer
  have hmain :
      m ^ 2 * normSq3 e ^ 2 ≤
        normSq3 (H e) * normSq3 e := by
    nlinarith [hsq, hcauchy]
  by_cases he0 : e = 0
  · simp [he0]
  · have hnormpos : 0 < normSq3 e := by
      simp [normSq3, dot3]
      have hne : ∃ i, e i ≠ 0 := by
        by_contra h
        push_neg at h
        apply he0
        funext i
        exact h i
      obtain ⟨i, hi⟩ := hne
      have hsqpos : 0 < (e i) ^ 2 := sq_pos_of_ne_zero hi
      have hsum : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 := by positivity
      fin_cases i <;> norm_num [dot3] at * <;> nlinarith
    have hdivide := (mul_le_mul_right hnormpos).mp hmain
    rw [hres] at hdivide
    simpa [e, normSq3] using hdivide

end CRPCRD.Omnidirectional
