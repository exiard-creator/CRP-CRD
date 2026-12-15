import Mathlib
import CRPCRD.FiniteMultiviewPromotion

/-!
# Section 6, Definitions 6.1 and 6.3; Proposition 6.2 and Theorem 6.4:
# finite multiview ray reconstruction

Finite-dimensional specialization of Section 6 of
"Omnidirectional Complementary Relational Dynamics"
(DOI: 10.5281/zenodo.23114723).

For a calibrated unit ray r_q and camera center c_q, the transverse
projector is P_q = I - r_q r_qᵀ. Definition 6.1 uses the objective
Σ_q w_q ‖P_q (X-c_q)‖², with w_q ≥ 0, and the information pair
H = Σ_q w_q P_q, b = Σ_q w_q P_q c_q. Proposition 6.2 assumes H is
positive definite; it does not assume that nominal angular coverage
alone guarantees nondegeneracy.

Definition 6.3 uses posterior visibility π_q ∈ [0,1], a positive
precision operator W_q on the transverse plane, and a calibrated
transverse correction e_q. Its objective is
Σ_q π_q (P_q(X-c_q)-e_q)ᵀ W_q (P_q(X-c_q)-e_q), with
H_occ = Σ_q π_q P_qᵀ W_q P_q and
b_occ = Σ_q π_q P_qᵀ W_q(P_q c_q+e_q). In particular π_q = 0
removes a certified-occluded view.

This module declares the finite ray and information-matrix data and
formalizes finite-dimensional normal-equation uniqueness, coercive
error bounds, and the inverse-information covariance operator.
The geometric derivation that the assembled ray objectives have these
normal equations, the eigenvalue identification of the coercivity
constant, and the Gaussian likelihood-to-covariance derivation are
kept explicit as remaining proof obligations where not established
below. The code has not been build-verified.

Only finite index sets and ℝ³ are treated. Continuous camera fields,
continuous angular coverage, arbitrary binary-occlusion mixture
marginalization, and continuum limits are excluded.
-/

namespace CRPCRD.Omnidirectional

open CRPCRD.SpatialClosure

noncomputable section

/-- Orthogonal projection onto the plane perpendicular to a calibrated
ray direction. The unit-length hypothesis is carried by the ray data. -/
def finiteRayTransverseProjection (r : Vec3) :
    Vec3 →ₗ[ℝ] Vec3 where
  toFun x := x - (dot3 r x) • r
  map_add' x y := by
    ext i
    simp [dot3, Pi.smul_apply]
    <;> ring
  map_smul' a x := by
    ext i
    simp [dot3, Pi.smul_apply]
    <;> ring

/-- Symmetry of the transverse projection with respect to dot3. -/
theorem finiteRayTransverseProjection_selfAdjoint
    (r x y : Vec3) :
    dot3 (finiteRayTransverseProjection r x) y =
      dot3 x (finiteRayTransverseProjection r y) := by
  rw [finiteRayTransverseProjection, multiview_dot3_sub_left,
    multiview_dot3_sub_right, multiview_dot3_comm r x,
    multiview_dot3_comm r y]
  simp [dot3, Pi.smul_apply]
  <;> ring

/-- Idempotence of the transverse projection for a unit ray. -/
theorem finiteRayTransverseProjection_idempotent
    (r x : Vec3) (hr : normSq3 r = 1) :
    finiteRayTransverseProjection r
      (finiteRayTransverseProjection r x) =
        finiteRayTransverseProjection r x := by
  have hrr : dot3 r r = 1 := by
    simpa [normSq3] using hr
  have hdot :
      dot3 r (finiteRayTransverseProjection r x) = 0 := by
    rw [finiteRayTransverseProjection, multiview_dot3_sub_right]
    have hsmul :
        dot3 r ((dot3 r x) • r) =
          (dot3 r x) * dot3 r r := by
      simp [dot3, Pi.smul_apply]
      <;> ring
    rw [hsmul, hrr]
    ring
  ext i
  simp [finiteRayTransverseProjection, hdot]

/-- Finite calibrated multiview data for Definition 6.1.
Each ray is unit length and each correspondence weight is nonnegative. -/
structure FiniteMultiviewRayData (n : ℕ) where
  center : Fin n → Vec3
  direction : Fin n → Vec3
  weight : Fin n → ℝ
  direction_unit : ∀ q, normSq3 (direction q) = 1
  weight_nonneg : ∀ q, 0 ≤ weight q

/-- The calibrated transverse residual P_q(X-c_q) in equation (44). -/
def finiteMultiviewRayResidual {n : ℕ}
    (D : FiniteMultiviewRayData n) (q : Fin n) (x : Vec3) : Vec3 :=
  finiteRayTransverseProjection (D.direction q) (x - D.center q)

/-- The exact finite least-squares objective in Definition 6.1. -/
def finiteMultiviewRayObjective {n : ℕ}
    (D : FiniteMultiviewRayData n) (x : Vec3) : ℝ :=
  ∑ q : Fin n,
    D.weight q * normSq3 (finiteMultiviewRayResidual D q x)

/-- Information operator H = Σ_q w_q P_q from equation (45). -/
def finiteMultiviewRayInformation {n : ℕ}
    (D : FiniteMultiviewRayData n) : Vec3 →ₗ[ℝ] Vec3 :=
  ∑ q : Fin n,
    D.weight q • finiteRayTransverseProjection (D.direction q)

/-- Right-hand side b = Σ_q w_q P_q c_q from equation (45). -/
def finiteMultiviewRayRightHandSide {n : ℕ}
    (D : FiniteMultiviewRayData n) : Vec3 :=
  ∑ q : Fin n,
    D.weight q •
      finiteRayTransverseProjection (D.direction q) (D.center q)

/-- The normal-equation quadratic associated with the information
pair (H,b). Its minimizer is characterized by Hx=b. -/
def finiteMultiviewRayNormalObjective {n : ℕ}
    (D : FiniteMultiviewRayData n) (x : Vec3) : ℝ :=
  finiteMultiviewObjective
    (finiteMultiviewRayInformation D)
    (finiteMultiviewRayRightHandSide D) x

/-- Conditional finite form of Proposition 6.2: if the assembled
information operator is self-adjoint and positive definite, the
normal-equation objective has exactly one minimizer, namely the
unique solution of Hx=b. -/
theorem finiteMultiviewRay_normal_equation_unique
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (hself : ∀ u v,
      dot3 (finiteMultiviewRayInformation D u) v =
        dot3 u (finiteMultiviewRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteMultiviewRayInformation D e) e) :
    ∃! xstar : Vec3,
      finiteMultiviewRayInformation D xstar =
        finiteMultiviewRayRightHandSide D ∧
      ∀ x : Vec3,
        finiteMultiviewRayNormalObjective D xstar ≤
          finiteMultiviewRayNormalObjective D x := by
  exact finiteMultiview_normal_equation_is_unique_minimizer
    (finiteMultiviewRayInformation D)
    (finiteMultiviewRayRightHandSide D)
    hself hpositive

/-- A precision operator is self-adjoint and strictly positive on
nonzero vectors in the transverse plane. -/
structure FiniteTransversePrecision where
  apply : Vec3 →ₗ[ℝ] Vec3
  selfAdjoint : ∀ u v, dot3 (apply u) v = dot3 u (apply v)
  positiveOnTransverse : ∀ r v,
    normSq3 r = 1 →
    finiteRayTransverseProjection r v = v →
    v ≠ 0 →
    0 < dot3 (apply v) v

/-- Finite visibility-weighted camera/ray data for Definition 6.3.
The visibility values are posterior probabilities, not binary
visibility flags. -/
structure FiniteVisibilityWeightedRayData (n : ℕ) where
  center : Fin n → Vec3
  direction : Fin n → Vec3
  visibility : Fin n → ℝ
  precision : Fin n → FiniteTransversePrecision
  correction : Fin n → Vec3
  direction_unit : ∀ q, normSq3 (direction q) = 1
  visibility_nonneg : ∀ q, 0 ≤ visibility q
  visibility_le_one : ∀ q, visibility q ≤ 1
  correction_transverse : ∀ q,
    finiteRayTransverseProjection (direction q) (correction q) =
      correction q

/-- Residual in the visibility-weighted objective (47). -/
def finiteVisibilityRayResidual {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) (q : Fin n) (x : Vec3) : Vec3 :=
  finiteRayTransverseProjection (D.direction q) (x - D.center q) -
    D.correction q

/-- Exact finite visibility-weighted objective (47), with W_q acting
on the transverse residual. -/
def finiteVisibilityRayObjective {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) (x : Vec3) : ℝ :=
  ∑ q : Fin n,
    D.visibility q *
      dot3
        (D.precision q).apply (finiteVisibilityRayResidual D q x)
        (finiteVisibilityRayResidual D q x)

/-- H_occ = Σ_q π_q P_qᵀ W_q P_q. The projection is self-adjoint,
so its transpose is represented by the same projection. -/
def finiteVisibilityRayInformation {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) : Vec3 →ₗ[ℝ] Vec3 :=
  ∑ q : Fin n,
    D.visibility q •
      ((finiteRayTransverseProjection (D.direction q)).comp
        ((D.precision q).apply.comp
          (finiteRayTransverseProjection (D.direction q)))

/-- b_occ = Σ_q π_q P_qᵀ W_q(P_q c_q+e_q). -/
def finiteVisibilityRayRightHandSide {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) : Vec3 :=
  ∑ q : Fin n,
    D.visibility q •
      finiteRayTransverseProjection (D.direction q)
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))

/-- The finite normal-equation objective associated with (48). -/
def finiteVisibilityRayNormalObjective {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) (x : Vec3) : ℝ :=
  finiteMultiviewObjective
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayRightHandSide D) x

/-- Conditional finite uniqueness statement in Theorem 6.4. The
positive-definite information operator gives one and only one
normal-equation minimizer. -/
theorem finiteVisibilityRay_normal_equation_unique
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e) :
    ∃! xstar : Vec3,
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D ∧
      ∀ x : Vec3,
        finiteVisibilityRayNormalObjective D xstar ≤
          finiteVisibilityRayNormalObjective D x := by
  exact finiteMultiview_normal_equation_is_unique_minimizer
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayRightHandSide D)
    hself hpositive

/-- Finite coercivity-form error estimate. The scalar m is an
explicit lower spectral bound: m‖e‖² ≤ ⟨H e,e⟩. When m is the
smallest eigenvalue of a positive-definite symmetric information
matrix, this is the λ_min bound in equation (50). -/
theorem finiteVisibilityRay_error_bound_squared
    (H : Vec3 →ₗ[ℝ] Vec3) (b xstar xhat : Vec3)
    (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ e, m * normSq3 e ≤ dot3 (H e) e)
    (hnormal : H xstar = b) :
    m ^ 2 * normSq3 (xhat - xstar) ≤
      normSq3 (H xhat - b) :=
  finiteMultiview_error_bound_squared
    H b xstar xhat m hm hcoercive hnormal

/-- The finite covariance operator for the independent Gaussian
information model: it is the inverse of the positive-definite
information operator. This is an inverse-information identity; it
does not itself derive a likelihood model from image statistics. -/
noncomputable def finiteRayGaussianCovariance
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e) :
    Vec3 →ₗ[ℝ] Vec3 := by
  have hinj : Function.Injective H := by
    intro x y hxy
    have hzero : x - y = 0 := by
      by_contra hne
      have hp := hpositive (x - y) hne
      have hk : H (x - y) = 0 := by
        rw [map_sub, hxy]
        simp
      have hz : dot3 (H (x - y)) (x - y) = 0 := by
        rw [hk]
        simp [dot3]
      linarith
    exact sub_eq_zero.mp hzero
  have hsurj : Function.Surjective H :=
    LinearMap.injective_iff_surjective.mp hinj
  exact (LinearEquiv.ofBijective H ⟨hinj, hsurj⟩).symm.toLinearMap

/-- The covariance operator is a right inverse of the information
operator, i.e. H H_occ⁻¹ = I in the finite Gaussian information model. -/
theorem finiteRayGaussianCovariance_right_inverse
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e)
    (x : Vec3) :
    H (finiteRayGaussianCovariance H hpositive x) = x := by
  simp [finiteRayGaussianCovariance]

end

end CRPCRD.Omnidirectional


/-- The explicit forcing term on the right-hand side of equation
(51): Σ_q π_q P_qᵀ W_q ε_q. The projector is self-adjoint, so P_qᵀ
is represented by P_q. -/
def finiteVisibilityRayErrorForcing {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n)
    (epsilon : Fin n → Vec3) : Vec3 :=
  ∑ q : Fin n,
    D.visibility q •
      finiteRayTransverseProjection (D.direction q)
        ((D.precision q).apply (epsilon q))

/-- Equation (51) is the error equation
H_occ (xhat-X*) = -Σ_q π_q P_qᵀ W_q ε_q. Under a certified
coercivity lower bound m, the following is the squared-norm form of
the bound in equation (50). -/
theorem finiteVisibilityRay_error_bound_from_equation51
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar xhat : Vec3) (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ e,
      m * normSq3 e ≤
        dot3 (finiteVisibilityRayInformation D e) e)
    (epsilon : Fin n → Vec3)
    (herror :
      finiteVisibilityRayInformation D xhat -
        finiteVisibilityRayInformation D xstar =
          -finiteVisibilityRayErrorForcing D epsilon) :
    m ^ 2 * normSq3 (xhat - xstar) ≤
      normSq3 (finiteVisibilityRayErrorForcing D epsilon) := by
  have h := finiteMultiview_error_bound_squared
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayInformation D xstar)
    xstar xhat m hm hcoercive rfl
  rw [herror] at h
  simpa [normSq3, dot3] using h


/-- A unit-ray transverse projector is positive semidefinite:
its quadratic form is exactly the squared transverse residual. -/
theorem finiteRayTransverseProjection_quadratic
    (r x : Vec3) (hr : normSq3 r = 1) :
    dot3 (finiteRayTransverseProjection r x) x =
      normSq3 (finiteRayTransverseProjection r x) := by
  calc
    dot3 (finiteRayTransverseProjection r x) x =
        dot3
          (finiteRayTransverseProjection r
            (finiteRayTransverseProjection r x)) x := by
          rw [finiteRayTransverseProjection_idempotent r x hr]
    _ = dot3 (finiteRayTransverseProjection r x)
          (finiteRayTransverseProjection r x) :=
        finiteRayTransverseProjection_selfAdjoint r
          (finiteRayTransverseProjection r x) x
