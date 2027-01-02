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
  unfold normSq3 dot3
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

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

/-- The difference between the objectives of any two finite
multiview candidates factors into the information pairing of their
displacement and their sum relative to a normal-equation solution.
This is the exact polarization form of pairwise objective comparison,
so it identifies which component of the midpoint geometry controls
the ordering of two reconstructions.

**Assumptions:** a real-linear self-adjoint information operator on
the finite coordinate space and a normal-equation solution H x₀ = b.
No positivity, coercivity, or nonzero-displacement assumption is
required. -/
theorem finiteMultiviewObjective_pairwise_gap_polarization
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x y : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b y =
      dot3 (H (x - y)) (x + y - (2 : ℝ) • x₀) := by
  let e := x - x₀
  let f := y - x₀
  have hdiff : e - f = x - y := by
    dsimp [e, f]
    abel
  have hsum : e + f = x + y - (2 : ℝ) • x₀ := by
    dsimp [e, f]
    module
  have hquad :
      dot3 (H (e - f)) (e + f) =
        dot3 (H e) e - dot3 (H f) f := by
    rw [map_sub, multiview_dot3_sub_left,
      multiview_dot3_add_right, multiview_dot3_add_right]
    rw [hself e f, multiview_dot3_comm e (H f)]
    ring
  have hx := finiteMultiviewObjective_difference H b x₀ x hself hnormal
  have hy := finiteMultiviewObjective_difference H b x₀ y hself hnormal
  calc
    finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b y =
        dot3 (H e) e - dot3 (H f) f := by
          dsimp only [e, f]
          linear_combination hx - hy
    _ = dot3 (H (e - f)) (e + f) := hquad.symm
    _ = dot3 (H (x - y)) (x + y - (2 : ℝ) • x₀) := by
          rw [hdiff, hsum]


/-- The objective gap around a normal-equation solution scales
quadratically when the candidate displacement is multiplied by an
arbitrary real factor. This gives an exact radial response law,
including negative and zero scale factors.

**Assumptions:** a real-linear self-adjoint information operator and
a normal-equation solution H x₀ = b. No positivity, coercivity, or
nonzero-displacement assumption is required. -/
theorem finiteMultiviewObjective_radial_quadratic_scaling
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x : Vec3) (t : ℝ)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b (x₀ + t • (x - x₀)) -
        finiteMultiviewObjective H b x₀ =
      t ^ 2 *
        (finiteMultiviewObjective H b x -
          finiteMultiviewObjective H b x₀) := by
  rw [finiteMultiviewObjective_difference
      H b x₀ (x₀ + t • (x - x₀)) hself hnormal,
    finiteMultiviewObjective_difference H b x₀ x hself hnormal]
  have hdisp : (x₀ + t • (x - x₀)) - x₀ =
      t • (x - x₀) := by
    module
  rw [hdisp, map_smul]
  simp only [dot3, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact two-direction expansion of the finite multiview objective
gap. A displacement formed from two independently scaled directions
contains both diagonal information energies and their self-adjoint
cross interaction. This identifies the mixed term that cannot be
recovered from the two radial scaling laws separately.

**Assumptions:** a real-linear self-adjoint information operator and
a normal-equation solution H x₀ = b. The two directions and both
real scale factors are arbitrary; positivity and nonzero assumptions
are not required. -/
theorem finiteMultiviewObjective_two_direction_quadratic_expansion
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ u v : Vec3) (s t : ℝ)
    (hself : ∀ a c, dot3 (H a) c = dot3 a (H c))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b (x₀ + s • u + t • v) -
        finiteMultiviewObjective H b x₀ =
      s ^ 2 *
          (finiteMultiviewObjective H b (x₀ + u) -
            finiteMultiviewObjective H b x₀) +
        2 * s * t * dot3 (H u) v +
        t ^ 2 *
          (finiteMultiviewObjective H b (x₀ + v) -
            finiteMultiviewObjective H b x₀) := by
  have hcross : dot3 (H u) v = dot3 (H v) u := by
    calc
      dot3 (H u) v = dot3 u (H v) := hself u v
      _ = dot3 (H v) u := multiview_dot3_comm u (H v)
  have hsmul (a c : ℝ) (w z : Vec3) :
      dot3 (a • w) (c • z) = a * c * dot3 w z := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad :
      dot3 (H (s • u + t • v)) (s • u + t • v) =
        s ^ 2 * dot3 (H u) u +
          2 * s * t * dot3 (H u) v +
          t ^ 2 * dot3 (H v) v := by
    simp only [map_add, map_smul,
      multiview_dot3_add_left, multiview_dot3_add_right, hsmul]
    rw [hcross]
    ring
  have hdisp :
      (x₀ + s • u + t • v) - x₀ = s • u + t • v := by
    module
  have hu : (x₀ + u) - x₀ = u := by
    module
  have hv : (x₀ + v) - x₀ = v := by
    module
  rw [finiteMultiviewObjective_difference
      H b x₀ (x₀ + s • u + t • v) hself hnormal,
    finiteMultiviewObjective_difference
      H b x₀ (x₀ + u) hself hnormal,
    finiteMultiviewObjective_difference
      H b x₀ (x₀ + v) hself hnormal,
    hdisp, hu, hv, hquad]

/-- The objective gaps at two candidate reconstructions satisfy an exact
midpoint parallelogram identity around any solution of the normal
equation. The correction term is one half of the information energy
of the difference between the candidates.

**Assumptions:** a self-adjoint real-linear information operator on
the finite coordinate space and a normal-equation solution
H x₀ = b. No positivity, coercivity, or nonzero-displacement
assumption is required. -/
theorem finiteMultiviewObjective_midpoint_parallelogram_identity
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x y : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b x +
        finiteMultiviewObjective H b y =
      2 * finiteMultiviewObjective H b
        (x₀ + (1 / 2 : ℝ) • ((x - x₀) + (y - x₀))) +
      (1 / 2 : ℝ) * dot3 (H (x - y)) (x - y) := by
  let e := x - x₀
  let f := y - x₀
  let m := x₀ + (1 / 2 : ℝ) • (e + f)
  have hm : m - x₀ = (1 / 2 : ℝ) • (e + f) := by
    dsimp [m]
    abel
  have hdiff : e - f = x - y := by
    dsimp [e, f]
    abel
  have hcross : dot3 (H e) f = dot3 (H f) e := by
    calc
      dot3 (H e) f = dot3 e (H f) := hself e f
      _ = dot3 (H f) e := multiview_dot3_comm e (H f)
  have hscale (r : ℝ) (u v : Vec3) :
      dot3 (r • u) (r • v) = r ^ 2 * dot3 u v := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul, pow_two]
    ring
  have hsum :
      dot3 (H (e + f)) (e + f) =
        dot3 (H e) e + dot3 (H e) f +
          dot3 (H f) e + dot3 (H f) f := by
    simp only [map_add, multiview_dot3_add_left,
      multiview_dot3_add_right]
    ring
  have hsub :
      dot3 (H (e - f)) (e - f) =
        dot3 (H e) e - dot3 (H e) f -
          dot3 (H f) e + dot3 (H f) f := by
    simp only [map_sub, multiview_dot3_sub_left,
      multiview_dot3_sub_right]
    ring
  have hquad :
      dot3 (H e) e + dot3 (H f) f =
        2 * dot3 (H ((1 / 2 : ℝ) • (e + f)))
            ((1 / 2 : ℝ) • (e + f)) +
          (1 / 2 : ℝ) * dot3 (H (e - f)) (e - f) := by
    rw [map_smul, hscale, hsum, hsub, hcross]
    ring
  have hx :=
    finiteMultiviewObjective_difference H b x₀ x hself hnormal
  have hy :=
    finiteMultiviewObjective_difference H b x₀ y hself hnormal
  have hmobj :=
    finiteMultiviewObjective_difference H b x₀ m hself hnormal
  rw [hm] at hmobj
  rw [hdiff] at hquad
  dsimp only [e, f, m] at hx hy hmobj hquad
  linear_combination hx + hy - 2 * hmobj + hquad

/-- The finite multiview objective obeys an exact weighted
quadratic interpolation law along every segment between two candidate
reconstructions. The correction is the product of the two interpolation
weights times the information energy of the endpoint difference.

**Assumptions:** a self-adjoint real-linear information operator on
the finite coordinate space and a normal-equation solution H x₀ = b.
The interpolation parameter is arbitrary real; no positivity,
coercivity, or nonzero-displacement assumption is required. -/
theorem finiteMultiviewObjective_affine_interpolation_identity
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x y : Vec3) (t : ℝ)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b
        (x₀ + (1 - t) • (x - x₀) + t • (y - x₀)) =
      (1 - t) * finiteMultiviewObjective H b x +
        t * finiteMultiviewObjective H b y -
        t * (1 - t) * dot3 (H (x - y)) (x - y) := by
  let e := x - x₀
  let f := y - x₀
  let z := x₀ + (1 - t) • e + t • f
  have hz : z - x₀ = (1 - t) • e + t • f := by
    dsimp [z]
    abel
  have hcross : dot3 (H e) f = dot3 (H f) e := by
    calc
      dot3 (H e) f = dot3 e (H f) := hself e f
      _ = dot3 (H f) e := multiview_dot3_comm e (H f)
  have hsmul (r s : ℝ) (u v : Vec3) :
      dot3 (r • u) (s • v) = r * s * dot3 u v := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : e - f = x - y := by
    dsimp [e, f]
    abel
  have hquad :
      dot3 (H ((1 - t) • e + t • f))
          ((1 - t) • e + t • f) =
        (1 - t) * dot3 (H e) e +
          t * dot3 (H f) f -
          t * (1 - t) * dot3 (H (e - f)) (e - f) := by
    simp only [map_add, map_smul, map_sub,
      multiview_dot3_add_left, multiview_dot3_add_right,
      multiview_dot3_sub_left, multiview_dot3_sub_right, hsmul]
    rw [hcross]
    ring
  have hx := finiteMultiviewObjective_difference H b x₀ x hself hnormal
  have hy := finiteMultiviewObjective_difference H b x₀ y hself hnormal
  have hzobj := finiteMultiviewObjective_difference H b x₀ z hself hnormal
  rw [hz] at hzobj
  rw [hdiff] at hquad
  dsimp only [e, f, z] at hx hy hzobj hquad
  linear_combination hzobj - (1 - t) * hx - t * hy + hquad

/-- Exact three-point barycentric identity for the finite multiview
quadratic objective. The objective at an affine combination of three
candidates equals the same affine combination of their objective
values minus the three pairwise information-energy corrections.
The weights may be negative; only their sum must be one.

**Assumptions:** a real-linear self-adjoint information operator on
the finite coordinate space and three real affine weights summing to
one. No positivity, coercivity, normal-equation solution, or
nonzero-displacement assumption is required. -/
theorem finiteMultiviewObjective_three_point_barycentric_identity
    (H : Vec3 →ₗ[ℝ] Vec3) (b x y z : Vec3)
    (p q r : ℝ)
    (hweights : p + q + r = 1)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v)) :
    finiteMultiviewObjective H b (p • x + q • y + r • z) =
      p * finiteMultiviewObjective H b x +
        q * finiteMultiviewObjective H b y +
        r * finiteMultiviewObjective H b z -
        (p * q * dot3 (H (x - y)) (x - y) +
          p * r * dot3 (H (x - z)) (x - z) +
          q * r * dot3 (H (y - z)) (y - z)) := by
  have hcrossxy : dot3 (H x) y = dot3 (H y) x := by
    calc
      dot3 (H x) y = dot3 x (H y) := hself x y
      _ = dot3 (H y) x := multiview_dot3_comm x (H y)
  have hcrossxz : dot3 (H x) z = dot3 (H z) x := by
    calc
      dot3 (H x) z = dot3 x (H z) := hself x z
      _ = dot3 (H z) x := multiview_dot3_comm x (H z)
  have hcrossyz : dot3 (H y) z = dot3 (H z) y := by
    calc
      dot3 (H y) z = dot3 y (H z) := hself y z
      _ = dot3 (H z) y := multiview_dot3_comm y (H z)
  have hsmul (s t : ℝ) (u v : Vec3) :
      dot3 (s • u) (t • v) = s * t * dot3 u v := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad :
      dot3 (H (p • x + q • y + r • z))
          (p • x + q • y + r • z) =
        p * dot3 (H x) x + q * dot3 (H y) y +
          r * dot3 (H z) z -
          (p * q * dot3 (H (x - y)) (x - y) +
            p * r * dot3 (H (x - z)) (x - z) +
            q * r * dot3 (H (y - z)) (y - z)) := by
    simp only [map_add, map_smul, map_sub,
      multiview_dot3_add_left, multiview_dot3_add_right,
      multiview_dot3_sub_left, multiview_dot3_sub_right, hsmul]
    rw [hcrossxy, hcrossxz, hcrossyz]
    linear_combination
      (p * dot3 (H x) x + q * dot3 (H y) y +
        r * dot3 (H z) z) * hweights
  have hlinear :
      dot3 b (p • x + q • y + r • z) =
        p * dot3 b x + q * dot3 b y + r * dot3 b z := by
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold finiteMultiviewObjective
  rw [hquad, hlinear]
  ring


/-- The objective gap is invariant under simultaneous translation
of the candidate and normal-equation solution, provided the right-hand
side is translated by the corresponding information-operator image.
This expresses that reconstruction error depends only on the displacement,
not on the chosen affine origin.

**Assumptions:** a self-adjoint finite-dimensional information operator,
a normal-equation solution H x₀ = b, and an arbitrary translation c.
No positivity or coercivity is needed. -/
theorem finiteMultiviewObjective_simultaneous_translation_invariant_gap
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x c : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H (b + H c) (x + c) -
        finiteMultiviewObjective H (b + H c) (x₀ + c) =
      finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b x₀ := by
  have hnormal' : H (x₀ + c) = b + H c := by
    rw [map_add, hnormal]
  rw [finiteMultiviewObjective_difference
      H (b + H c) (x₀ + c) (x + c) hself hnormal',
    finiteMultiviewObjective_difference H b x₀ x hself hnormal]
  have herror : (x + c) - (x₀ + c) = x - x₀ := by
    abel
  rw [herror]


/-- Under a self-adjoint information operator and the translated
normal equation, simultaneous translation of the candidate and
right-hand side changes the objective by an explicit constant
independent of the candidate. This is the exact affine covariance
law underlying translation invariance of objective gaps.

**Assumptions:** a self-adjoint finite-dimensional information
operator, a normal-equation solution H x₀ = b, and an arbitrary
translation c. No positivity or coercivity is required. -/
theorem finiteMultiviewObjective_simultaneous_translation_exact
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ x c : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H (b + H c) (x + c) =
      finiteMultiviewObjective H b x -
        dot3 (H c) c - 2 * dot3 b c := by
  have hcross : dot3 (H x) c = dot3 (H c) x := by
    calc
      dot3 (H x) c = dot3 x (H c) := hself x c
      _ = dot3 (H c) x := multiview_dot3_comm x (H c)
  unfold finiteMultiviewObjective
  rw [map_add]
  simp only [multiview_dot3_add_left, multiview_dot3_add_right]
  rw [hcross]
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
  by_cases he : e = 0
  · have hx : xhat = xstar := by
      dsimp [e] at he
      exact sub_eq_zero.mp he
    subst xhat
    simp [hnormal, normSq3, dot3]
  · have hnormpos : 0 < normSq3 e := by
      have hcoord : e 0 ≠ 0 ∨ e 1 ≠ 0 ∨ e 2 ≠ 0 := by
        by_contra hcoord'
        push_neg at hcoord'
        apply he
        funext i
        fin_cases i <;> simp [hcoord']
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


/-- Every finite multiview objective with a positive-definite
self-adjoint information operator has a unique minimizer, and that
minimizer is exactly the unique solution of the normal equation. -/
theorem finiteMultiview_normal_equation_is_unique_minimizer
    (H : Vec3 →ₗ[ℝ] Vec3) (b : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e) :
    ∃! xstar : Vec3,
      H xstar = b ∧
        ∀ x : Vec3,
          finiteMultiviewObjective H b xstar ≤
            finiteMultiviewObjective H b x := by
  obtain ⟨xstar, hxstar, hunique⟩ :=
    finiteMultiview_normal_equation_exists_unique H b hpositive
  refine ⟨xstar, ⟨hxstar, ?_⟩, ?_⟩
  · intro x
    by_cases hxx : x = xstar
    · simp [hxx]
    · exact le_of_lt
        (finiteMultiview_normal_equation_unique_minimizer
          H b xstar hself hpositive hxstar x hxx)
  · intro y hy
    exact hunique y hy.1


/--
Coercivity gives a quantitative quadratic-growth bound for the
finite multiview objective around its normal-equation solution.
Unlike uniqueness alone, this estimates the objective gap for every
candidate reconstruction by the squared reconstruction error.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator H, a coercivity constant
m > 0, and a normal-equation solution H xstar = b. No spectral
decomposition or condition-number estimate is required.
-/
theorem finiteMultiviewObjective_coercive_quadratic_growth
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    m * normSq3 (x - xstar) ≤
      finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b xstar := by
  rw [finiteMultiviewObjective_difference H b xstar x hself hnormal]
  exact hcoercive (x - xstar)



/-- Two-sided quadratic equivalence between objective suboptimality
and squared reconstruction error for a finite multiview normal
equation. The lower information bound prevents flat directions; the
upper bound controls the largest curvature.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator, constants 0 < m ≤ M,
the pointwise quadratic-form bounds
m‖e‖² ≤ ⟨He,e⟩ ≤ M‖e‖² for every error vector, and a solution
H xstar = b. No diagonalization or eigenbasis is required. -/
theorem finiteMultiviewObjective_two_sided_quadratic_growth
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hbounded : ∀ e, dot3 (H e) e ≤ M * normSq3 e)
    (hnormal : H xstar = b) :
    m * normSq3 (x - xstar) ≤
        finiteMultiviewObjective H b x -
          finiteMultiviewObjective H b xstar ∧
      finiteMultiviewObjective H b x -
          finiteMultiviewObjective H b xstar ≤
        M * normSq3 (x - xstar) := by
  rw [finiteMultiviewObjective_difference H b xstar x hself hnormal]
  exact ⟨hcoercive (x - xstar), hbounded (x - xstar)⟩


/-- The two-sided objective-gap estimate around a normal-equation
solution is equivalent to the corresponding two-sided quadratic-form
bounds on the information operator.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator, constants m > 0 and M > 0,
and a normal-equation solution H xstar = b. The equivalence quantifies
over every candidate reconstruction and every error vector; it needs
no eigenbasis or diagonalization. -/
theorem finiteMultiviewObjective_two_sided_quadratic_growth_iff_operator_bounds
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar : Vec3)
    (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H xstar = b) :
    (∀ x : Vec3,
      m * normSq3 (x - xstar) ≤
          finiteMultiviewObjective H b x -
            finiteMultiviewObjective H b xstar ∧
        finiteMultiviewObjective H b x -
            finiteMultiviewObjective H b xstar ≤
          M * normSq3 (x - xstar)) ↔
    (∀ e : Vec3,
      m * normSq3 e ≤ dot3 (H e) e ∧
        dot3 (H e) e ≤ M * normSq3 e) := by
  constructor
  · intro hobjective e
    have hgap := hobjective (e + xstar)
    have hdiff := finiteMultiviewObjective_difference
      H b xstar (e + xstar) hself hnormal
    have hcancel : (e + xstar) - xstar = e := by
      abel
    rw [hdiff, hcancel] at hgap
    exact hgap
  · intro hquadratic x
    rw [finiteMultiviewObjective_difference H b xstar x hself hnormal]
    exact hquadratic (x - xstar)


/-- A certified objective-gap tolerance gives an explicit squared-error
bound for finite multiview reconstruction. Thus an approximate minimizer
with gap at most ε is guaranteed to lie within squared distance ε/m of
the exact normal-equation solution.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint information operator with coercivity constant m > 0,
a normal-equation solution H xstar = b, and a nonnegative objective-gap
tolerance ε. No spectral decomposition is required. -/
theorem finiteMultiviewObjective_gap_controls_reconstruction_error
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b)
    (hgap : finiteMultiviewObjective H b x -
      finiteMultiviewObjective H b xstar ≤ ε) :
    normSq3 (x - xstar) ≤ ε / m := by
  have hlower :=
    finiteMultiviewObjective_coercive_quadratic_growth
      H b xstar x m hm hself hcoercive hnormal
  have hbound : m * normSq3 (x - xstar) ≤ ε := le_trans hlower hgap
  exact (le_div_iff₀ hm).2 (by nlinarith)

/-- A finite multiview objective gap is bounded above by the squared
normal-equation residual divided by the coercivity constant. This is
a complementary residual certificate: together with the usual
coercive lower bound, it controls the objective error directly from
the computable residual without first estimating the reconstruction
error.

**Assumptions:** a self-adjoint real-linear information operator on
the finite three-dimensional coordinate space, a coercivity bound
m > 0 on every error direction, and a normal-equation solution
H xstar = b. No spectral decomposition or upper operator bound is
required. -/
theorem finiteMultiviewObjective_gap_le_residual_normSq_div_coercivity
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b xstar ≤
      normSq3 (H (x - xstar)) / m := by
  let e := x - xstar
  have hcoer := hcoercive e
  have hnorme := multiview_normSq3_nonneg e
  have hq_nonneg : 0 ≤ dot3 (H e) e :=
    le_trans (mul_nonneg (le_of_lt hm) hnorme) hcoer
  have hres_nonneg := multiview_normSq3_nonneg (H e)
  have hcs := multiview_dot3_cauchy (H e) e
  have hmul :
      m * (dot3 (H e) e) ^ 2 ≤
        normSq3 (H e) * dot3 (H e) e := by
    calc
      m * (dot3 (H e) e) ^ 2 ≤
          m * (normSq3 (H e) * normSq3 e) :=
        mul_le_mul_of_nonneg_left hcs (le_of_lt hm)
      _ = normSq3 (H e) * (m * normSq3 e) := by ring
      _ ≤ normSq3 (H e) * dot3 (H e) e :=
        mul_le_mul_of_nonneg_left hcoer hres_nonneg
  have hbound :
      dot3 (H e) e ≤ normSq3 (H e) / m := by
    apply (le_div_iff₀ hm).2
    by_cases hq : dot3 (H e) e = 0
    · simpa [hq] using hres_nonneg
    · have hqpos : 0 < dot3 (H e) e :=
        lt_of_le_of_ne hq_nonneg (Ne.symm hq)
      nlinarith [hmul]
  rw [finiteMultiviewObjective_difference H b xstar x hself hnormal]
  simpa [e] using hbound


/-- A finite operator-norm upper bound complements the coercive
residual certificate: the squared normal-equation residual cannot be
too small relative to the objective gap. Together with
`finiteMultiviewObjective_gap_le_residual_normSq_div_coercivity`,
this gives a two-sided residual certificate for the objective gap.

**Assumptions:** a finite three-dimensional real coordinate space,
a self-adjoint information operator, coercivity constant m > 0,
a squared operator bound L > 0 satisfying
‖H e‖² ≤ L‖e‖² for every error vector, and a normal-equation
solution H xstar = b. No spectral decomposition is required. -/
theorem finiteMultiviewObjective_residual_lower_bound_from_operator_bound
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hoperator : ∀ e, normSq3 (H e) ≤ L * normSq3 e)
    (hnormal : H xstar = b) :
    m * normSq3 (H (x - xstar)) ≤
      L * (finiteMultiviewObjective H b x -
        finiteMultiviewObjective H b xstar) := by
  rw [finiteMultiviewObjective_difference H b xstar x hself hnormal]
  let e := x - xstar
  have hmain : m * normSq3 (H e) ≤ L * dot3 (H e) e := by
    calc
      m * normSq3 (H e) ≤ m * (L * normSq3 e) :=
        mul_le_mul_of_nonneg_left (hoperator e) (le_of_lt hm)
      _ = L * (m * normSq3 e) := by ring
      _ ≤ L * dot3 (H e) e :=
        mul_le_mul_of_nonneg_left (hcoercive e) (le_of_lt hL)
  simpa [e] using hmain


/--
A normal-equation solution of the finite
multiview objective exactly when the self-adjoint information operator
is positive semidefinite. This characterizes global minimality even
when the operator has flat directions, distinguishing it from the
positive-definite criterion for a unique minimizer.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator H, and a normal-equation
solution H xstar = b. No strict positivity or coercivity is assumed.
-/
theorem finiteMultiview_normal_equation_global_minimizer_iff_positive_semidefinite
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H xstar = b) :
    (∀ x : Vec3,
      finiteMultiviewObjective H b xstar ≤
        finiteMultiviewObjective H b x) ↔
      ∀ e : Vec3, 0 ≤ dot3 (H e) e := by
  constructor
  · intro hmin e
    have hgap := hmin (e + xstar)
    have hdiff := finiteMultiviewObjective_difference
      H b xstar (e + xstar) hself hnormal
    have hcancel : (e + xstar) - xstar = e := by
      abel
    rw [hcancel] at hdiff
    linarith
  · intro hpositive x
    have hdiff := finiteMultiviewObjective_difference
      H b xstar x hself hnormal
    have hpos := hpositive (x - xstar)
    linarith


/-- Under a positive-semidefinite self-adjoint information operator,
the global minimizers of the finite multiview objective are exactly
the points whose displacement from a normal-equation solution has
zero quadratic energy. This characterizes the full minimizer set,
including all flat directions when strict positivity fails.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator, a normal-equation solution
H xstar = b, and positive semidefiniteness of its quadratic form.
No positive-definiteness or coercivity assumption is required. -/
theorem finiteMultiview_global_minimizer_iff_zero_displacement_energy
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H xstar = b)
    (hpositive : ∀ e, 0 ≤ dot3 (H e) e) :
    ∀ x : Vec3,
      (∀ y : Vec3,
        finiteMultiviewObjective H b x ≤
          finiteMultiviewObjective H b y) ↔
        dot3 (H (x - xstar)) (x - xstar) = 0 := by
  intro x
  constructor
  · intro hmin
    have hle := hmin xstar
    have hdiff := finiteMultiviewObjective_difference
      H b xstar x hself hnormal
    have hpos := hpositive (x - xstar)
    linarith
  · intro hzero y
    have hdiffx := finiteMultiviewObjective_difference
      H b xstar x hself hnormal
    have hdiffy := finiteMultiviewObjective_difference
      H b xstar y hself hnormal
    have hypos := hpositive (y - xstar)
    rw [hzero] at hdiffx
    linarith


/-- Strict minimality of a finite multiview normal-equation solution
is equivalent to positive definiteness of the information quadratic
form. This gives a converse to the usual coercivity-to-uniqueness
direction without requiring a uniform coercivity constant.

**Assumptions:** a self-adjoint real-linear information operator on
the finite coordinate space and a normal-equation solution H xstar = b.
No quantitative lower bound or spectral decomposition is assumed. -/
theorem finiteMultiviewObjective_strict_minimizer_iff_positive_definite
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H xstar = b) :
    (∀ x : Vec3, x ≠ xstar →
      finiteMultiviewObjective H b xstar <
        finiteMultiviewObjective H b x) ↔
    ∀ e : Vec3, e ≠ 0 → 0 < dot3 (H e) e := by
  constructor
  · intro hstrict e he
    have hne : xstar + e ≠ xstar := by
      intro hEq
      apply he
      have hsum : xstar + e = xstar + 0 := by simpa using hEq
      exact add_left_cancel hsum
    have hmin := hstrict (xstar + e) hne
    have hdiff := finiteMultiviewObjective_difference
      H b xstar (xstar + e) hself hnormal
    have hcancel : (xstar + e) - xstar = e := by abel
    rw [hcancel] at hdiff
    linarith
  · intro hpositive x hne
    have he : x - xstar ≠ 0 := by
      intro hzero
      apply hne
      exact sub_eq_zero.mp hzero
    have hpos := hpositive (x - xstar) he
    have hdiff := finiteMultiviewObjective_difference
      H b xstar x hself hnormal
    linarith


/-- Under a positive-semidefinite self-adjoint information operator,
the normal-equation solution is the unique global minimizer exactly
when the information quadratic form is positive definite. This
distinguishes mere global minimality (which permits flat directions)
from uniqueness of the minimizing reconstruction.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator, a normal-equation solution
H xstar = b, and positive semidefiniteness of the quadratic form.
No quantitative coercivity constant or spectral decomposition is
required. -/
theorem finiteMultiview_global_minimizer_unique_iff_positive_definite
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar : Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hnormal : H xstar = b)
    (hpositive : ∀ e, 0 ≤ dot3 (H e) e) :
    (∀ x : Vec3,
      (∀ y : Vec3,
        finiteMultiviewObjective H b x ≤
          finiteMultiviewObjective H b y) →
      x = xstar) ↔
    ∀ e : Vec3, e ≠ 0 → 0 < dot3 (H e) e := by
  constructor
  · intro hunique e he
    have hnonzero : dot3 (H e) e ≠ 0 := by
      intro hz
      have hdisp : (xstar + e) - xstar = e := by
        abel
      have hchar :=
        finiteMultiview_global_minimizer_iff_zero_displacement_energy
          H b xstar hself hnormal hpositive (xstar + e)
      have hmin : ∀ y : Vec3,
          finiteMultiviewObjective H b (xstar + e) ≤
            finiteMultiviewObjective H b y := by
        apply hchar.mpr
        rw [hdisp, hz]
      have heq := hunique (xstar + e) hmin
      have hsum : xstar + e = xstar + 0 := by
        simpa using heq
      exact he (add_left_cancel hsum)
    have hnonneg := hpositive e
    exact lt_of_le_of_ne hnonneg (Ne.symm hnonzero)
  · intro hdefinite x hmin
    have hchar :=
      finiteMultiview_global_minimizer_iff_zero_displacement_energy
        H b xstar hself hnormal hpositive x
    have hzero := hchar.mp hmin
    by_cases hEq : x = xstar
    · exact hEq
    · have he : x - xstar ≠ 0 := by
        intro hsub
        apply hEq
        exact sub_eq_zero.mp hsub
      have hstrict := hdefinite (x - xstar) he
      linarith


/-- A zero normal-equation residual identifies the exact finite
multiview reconstruction whenever the information operator is
coercive. This gives a converse to the forward fact that the exact
solution has zero residual.

**Assumptions:** a finite three-dimensional real coordinate space,
a coercivity constant m > 0 satisfying
m‖e‖² ≤ ⟨He,e⟩ for every error vector, and a reference solution
H xstar = b. Self-adjointness is not needed for this residual
identifiability statement. -/
theorem finiteMultiview_normal_equation_residual_zero_iff_exact_reconstruction
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    H x = b ↔ x = xstar := by
  constructor
  · intro hres
    have hbound :=
      finiteMultiview_error_bound_squared
        H b xstar x m hm hcoercive hnormal
    have hreszero : normSq3 (H x - b) = 0 := by
      rw [hres]
      simp [normSq3, dot3]
    have herrnonneg := multiview_normSq3_nonneg (x - xstar)
    have herrzero : normSq3 (x - xstar) = 0 := by
      nlinarith [sq_pos_of_pos hm]
    have hdiffzero := (normSq3_eq_zero_iff (x - xstar)).mp herrzero
    exact sub_eq_zero.mp hdiffzero
  · intro hx
    simpa [hx] using hnormal


/--
A coercive finite information operator separates every pair of
reconstructions quantitatively: the squared distance between two
states is bounded by the squared distance between their observations.
This is a pairwise stability estimate and does not require either
state to solve a prescribed normal equation.

**Assumptions:** the finite three-dimensional real coordinate space,
a linear information operator H, and a uniform coercivity constant
m > 0 satisfying m‖e‖² ≤ ⟨He,e⟩ for every error vector.
No self-adjointness, surjectivity, or choice of a reference solution
is required.
-/
theorem finiteMultiview_operator_pairwise_lower_bound
    (H : Vec3 →ₗ[ℝ] Vec3) (x y : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e) :
    m ^ 2 * normSq3 (x - y) ≤
      normSq3 (H x - H y) := by
  have hbound :=
    finiteMultiview_error_bound_squared
      H (H y) y x m hm hcoercive rfl
  simpa [map_sub] using hbound


/-- A finite multiview information operator satisfying a uniform
coercivity lower bound and a squared operator-norm upper bound is
quantitatively bi-Lipschitz on pairs of reconstructions. The lower
estimate prevents distinct states from collapsing under observation,
while the upper estimate controls observation sensitivity.

**Assumptions:** a linear operator on the finite three-dimensional
real coordinate space; constants m > 0 and L ≥ 0; the coercivity
inequality m‖e‖² ≤ ⟨He,e⟩ for every error vector; and the squared
operator bound ‖He‖² ≤ L‖e‖² for every error vector. No
self-adjointness, surjectivity, or normal-equation solution is required. -/
theorem finiteMultiview_operator_pairwise_two_sided_bounds
    (H : Vec3 →ₗ[ℝ] Vec3) (x y : Vec3)
    (m L : ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hoperator : ∀ e, normSq3 (H e) ≤ L * normSq3 e) :
    m ^ 2 * normSq3 (x - y) ≤ normSq3 (H x - H y) ∧
      normSq3 (H x - H y) ≤ L * normSq3 (x - y) := by
  have hlower :=
    finiteMultiview_operator_pairwise_lower_bound
      H x y m hm hcoercive
  have hupper := hoperator (x - y)
  constructor
  · exact hlower
  · simpa [map_sub] using hupper


/-- Pairwise two-sided stability of a finite linear observation map is
equivalent to the corresponding one-vector norm bounds. The pairwise
form controls separation and sensitivity for every pair of states;
the pointwise form is the same quantitative condition on every
displacement vector.

**Assumptions:** a real-linear map on the finite three-dimensional
coordinate space and arbitrary real constants m and L. No
self-adjointness, coercivity, positivity, or normal-equation solution
is assumed. -/
theorem finiteMultiview_operator_pairwise_two_sided_bounds_iff_pointwise_bounds
    (H : Vec3 →ₗ[ℝ] Vec3) (m L : ℝ) :
    (∀ x y : Vec3,
      m ^ 2 * normSq3 (x - y) ≤ normSq3 (H x - H y) ∧
        normSq3 (H x - H y) ≤ L * normSq3 (x - y)) ↔
    (∀ e : Vec3,
      m ^ 2 * normSq3 e ≤ normSq3 (H e) ∧
        normSq3 (H e) ≤ L * normSq3 e) := by
  constructor
  · intro h e
    have he := h e 0
    simpa using he
  · intro h x y
    have he := h (x - y)
    simpa [map_sub] using he


/-- A two-sided residual certificate for the finite multiview objective
gap: coercivity bounds the objective gap from above by the squared
normal-equation residual, while the squared operator bound and
coercivity together bound it from below.

**Assumptions:** the finite three-dimensional real coordinate space,
a self-adjoint linear information operator, constants m > 0 and L > 0,
the coercivity inequality m‖e‖² ≤ ⟨He,e⟩, the squared operator bound
‖He‖² ≤ L‖e‖² for every error vector, and a normal-equation solution
H xstar = b. No spectral decomposition is required. -/
theorem finiteMultiviewObjective_two_sided_residual_certificate
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hoperator : ∀ e, normSq3 (H e) ≤ L * normSq3 e)
    (hnormal : H xstar = b) :
    m * normSq3 (H (x - xstar)) ≤
        L * (finiteMultiviewObjective H b x -
          finiteMultiviewObjective H b xstar) ∧
      finiteMultiviewObjective H b x -
          finiteMultiviewObjective H b xstar ≤
        normSq3 (H (x - xstar)) / m := by
  exact
    ⟨finiteMultiviewObjective_residual_lower_bound_from_operator_bound
        H b xstar x m L hm hL hself hcoercive hoperator hnormal,
      finiteMultiviewObjective_gap_le_residual_normSq_div_coercivity
        H b xstar x m hm hself hcoercive hnormal⟩


/-- Under coercivity, the objective gap above a normal-equation
solution is strictly positive exactly at every distinct candidate.
Thus the solution is not merely a global minimizer: every other
finite reconstruction has a strictly larger objective value.

**Assumptions:** a self-adjoint real-linear information operator on
the finite three-dimensional coordinate space, a normal-equation
solution H xstar = b, and a uniform coercivity constant m > 0.
No operator-norm upper bound or spectral decomposition is required. -/
theorem finiteMultiviewObjective_gap_positive_iff_distinct_from_solution
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar x : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    0 < finiteMultiviewObjective H b x -
      finiteMultiviewObjective H b xstar ↔ x ≠ xstar := by
  have hgap := finiteMultiviewObjective_difference
    H b xstar x hself hnormal
  rw [hgap]
  constructor
  · intro hpos hEq
    subst x
    simp [normSq3, dot3] at hpos
  · intro hne
    have he : x - xstar ≠ 0 := sub_ne_zero.mpr hne
    have hnormne : normSq3 (x - xstar) ≠ 0 := by
      intro hz
      exact he ((normSq3_eq_zero_iff (x - xstar)).mp hz)
    have hnormpos : 0 < normSq3 (x - xstar) :=
      lt_of_le_of_ne
        (multiview_normSq3_nonneg (x - xstar)) (Ne.symm hnormne)
    have hlower := hcoercive (x - xstar)
    exact lt_of_lt_of_le (mul_pos hm hnormpos) hlower



/-- The two-direction objective gap separates additively into its
individual directional gaps exactly when the two directions are
orthogonal with respect to the information pairing. This identifies
the mixed interaction term as the precise obstruction to additive
decoupling.

**Assumptions:** a real-linear self-adjoint information operator on
the finite three-dimensional coordinate space, a normal-equation
solution H x₀ = b, and two nonzero real displacement scales. No
positivity, coercivity, or nondegeneracy assumption on H is required. -/
theorem finiteMultiviewObjective_two_direction_additivity_iff_orthogonal_information_directions
    (H : Vec3 →ₗ[ℝ] Vec3) (b x₀ u v : Vec3) (s t : ℝ)
    (hs : s ≠ 0) (ht : t ≠ 0)
    (hself : ∀ a c, dot3 (H a) c = dot3 a (H c))
    (hnormal : H x₀ = b) :
    finiteMultiviewObjective H b (x₀ + s • u + t • v) -
        finiteMultiviewObjective H b x₀ =
      s ^ 2 *
          (finiteMultiviewObjective H b (x₀ + u) -
            finiteMultiviewObjective H b x₀) +
        t ^ 2 *
          (finiteMultiviewObjective H b (x₀ + v) -
            finiteMultiviewObjective H b x₀) ↔
      dot3 (H u) v = 0 := by
  rw [finiteMultiviewObjective_two_direction_quadratic_expansion
    H b x₀ u v s t hself hnormal]
  constructor
  · intro hadd
    have hcross : 2 * s * t * dot3 (H u) v = 0 := by
      linarith
    have hscale : 2 * s * t ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs) ht
    exact (mul_eq_zero.mp hcross).resolve_left hscale
  · intro horth
    simp [horth]



end CRPCRD.Omnidirectional
