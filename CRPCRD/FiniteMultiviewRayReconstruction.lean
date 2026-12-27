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
precision operator W_q represented by a self-adjoint extension to ℝ³
that is strictly positive on the transverse plane, and a calibrated
transverse correction e_q. Its objective is
Σ_q π_q (P_q(X-c_q)-e_q)ᵀ W_q (P_q(X-c_q)-e_q), with
H_occ = Σ_q π_q P_qᵀ W_q P_q and
b_occ = Σ_q π_q P_qᵀ W_q(P_q c_q+e_q). In particular π_q = 0
removes a certified-occluded view.

This module formalizes the finite ℝ³ objectives (44) and (47),
their exact constant-term expansions, the normal equations (45) and
(48), and the finite square-completion identities. The uniqueness
statements retain positive definiteness as an explicit hypothesis;
the two-nonparallel-ray condition is only a sufficient geometric
criterion for deriving it, not a replacement for the paper's
nondegeneracy condition. The coercivity constant is the minimum of
all three eigenvalues of the transported real self-adjoint operator.
Mathlib 4.19.0 does not order the eigenvector basis: its
`eigenvectorBasis` and `eigenvalues` documentation explicitly leaves
the ordering TODO. The definition therefore takes a minimum over all
three entries, and the Rayleigh, coercivity, and positivity proofs
use that minimum rather than a fixed index.
The Gaussian part is an algebraic independent-score covariance
interface: additivity of per-view score covariance is supplied as a
model hypothesis. It does not derive statistical independence,
Gaussian likelihoods, or the covariance identity from a probability
density. The code has not been build-verified.

Remark 6.5 is respected: posterior-visibility weighting is not
identified with exact marginalization of a binary-occlusion mixture.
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
  change dot3 (x - dot3 r x • r) y =
    dot3 x (y - dot3 r y • r)
  rw [multiview_dot3_sub_left, multiview_dot3_sub_right,
    multiview_dot3_comm r x, multiview_dot3_comm r y]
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
    change dot3 r (x - dot3 r x • r) = 0
    rw [multiview_dot3_sub_right]
    have hsmul :
        dot3 r ((dot3 r x) • r) =
          (dot3 r x) * dot3 r r := by
      simp [dot3, Pi.smul_apply]
      <;> ring
    rw [hsmul, hrr]
    ring
  ext i
  change (finiteRayTransverseProjection r x) i -
      dot3 r (finiteRayTransverseProjection r x) * r i =
    (finiteRayTransverseProjection r x) i
  rw [hdot]
  ring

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

/-- A full-space self-adjoint extension of the transverse precision
operator, required to be strictly positive on nonzero vectors in the
transverse plane. Its action outside that plane is not used by the
projected information operator. -/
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
        ((D.precision q).apply (finiteVisibilityRayResidual D q x))
        (finiteVisibilityRayResidual D q x)

/-- H_occ = Σ_q π_q P_qᵀ W_q P_q. The projection is self-adjoint,
so its transpose is represented by the same projection. -/
def finiteVisibilityRayInformation {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) : Vec3 →ₗ[ℝ] Vec3 :=
  ∑ q : Fin n,
    D.visibility q •
      ((finiteRayTransverseProjection (D.direction q)).comp
        ((D.precision q).apply.comp
          (finiteRayTransverseProjection (D.direction q))))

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



/-- Finite-sum linearity of the coordinate inner product in its first
argument. -/
theorem finiteMultiview_dot3_sum_left {α : Type*} [Fintype α]
    (f : α → Vec3) (v : Vec3) :
    dot3 (∑ a, f a) v = ∑ a, dot3 (f a) v := by
  classical
  simp [dot3, Finset.sum_add_distrib, Finset.sum_mul]

/-- Scalar linearity of the coordinate inner product in its first
argument. -/
theorem finiteMultiview_dot3_smul_left
    (a : ℝ) (u v : Vec3) :
    dot3 (a • u) v = a * dot3 u v := by
  simp [dot3, Pi.smul_apply]
  <;> ring

/-- A finite weighted-sum version of inner-product linearity. -/
theorem finiteMultiview_dot3_weighted_sum
    {α : Type*} [Fintype α] (w : α → ℝ) (f : α → Vec3)
    (v : Vec3) :
    dot3 (∑ a, w a • f a) v =
      ∑ a, w a * dot3 (f a) v := by
  rw [finiteMultiview_dot3_sum_left]
  apply Finset.sum_congr rfl
  intro a ha
  exact finiteMultiview_dot3_smul_left (w a) (f a) v

/-- The transverse residual square expands exactly, using symmetry and
idempotence of the unit-ray projector. -/
theorem finiteRayTransverseProjection_residual_expand
    (r x c : Vec3) (hr : normSq3 r = 1) :
    normSq3 (finiteRayTransverseProjection r (x - c)) =
      dot3 (finiteRayTransverseProjection r x) x -
        2 * dot3 (finiteRayTransverseProjection r c) x +
        normSq3 (finiteRayTransverseProjection r c) := by
  let P := finiteRayTransverseProjection r
  have hlin : P (x - c) = P x - P c := by
    exact map_sub P x c
  have hxx : dot3 (P x) (P x) = dot3 (P x) x := by
    calc
      dot3 (P x) (P x) = dot3 (P (P x)) x :=
        (finiteRayTransverseProjection_selfAdjoint r (P x) x).symm
      _ = dot3 (P x) x := by rw [finiteRayTransverseProjection_idempotent r x hr]
  have hxc : dot3 (P x) (P c) = dot3 (P c) x := by
    calc
      dot3 (P x) (P c) = dot3 (P (P x)) c :=
        (finiteRayTransverseProjection_selfAdjoint r (P x) c).symm
      _ = dot3 (P x) c := by rw [finiteRayTransverseProjection_idempotent r x hr]
      _ = dot3 c (P x) := multiview_dot3_comm _ _
      _ = dot3 (P c) x :=
        (finiteRayTransverseProjection_selfAdjoint r c x).symm
  have hcx : dot3 (P c) (P x) = dot3 (P c) x := by
    calc
      dot3 (P c) (P x) = dot3 (P x) (P c) :=
        multiview_dot3_comm _ _
      _ = dot3 (P c) x := hxc
  rw [hlin]
  unfold normSq3
  simp only [multiview_dot3_sub_left, multiview_dot3_sub_right]
  rw [hxx, hxc, hcx]
  ring

/-- The constant term in the expansion of equation (44). -/
def finiteMultiviewRayConstant {n : ℕ}
    (D : FiniteMultiviewRayData n) : ℝ :=
  ∑ q : Fin n,
    D.weight q *
      normSq3 (finiteRayTransverseProjection (D.direction q) (D.center q))

/-- Exact expansion of equation (44): its difference from the
normal-equation quadratic is the displayed, X-independent constant. -/
theorem finiteMultiviewRayObjective_eq_normalObjective_add_constant
    {n : ℕ} (D : FiniteMultiviewRayData n) (x : Vec3) :
    finiteMultiviewRayObjective D x =
      finiteMultiviewRayNormalObjective D x +
        finiteMultiviewRayConstant D := by
  have hterm (q : Fin n) :
      normSq3 (finiteMultiviewRayResidual D q x) =
        dot3 (finiteRayTransverseProjection (D.direction q) x) x -
          2 * dot3
            (finiteRayTransverseProjection (D.direction q) (D.center q)) x +
          normSq3
            (finiteRayTransverseProjection (D.direction q) (D.center q)) := by
    exact finiteRayTransverseProjection_residual_expand
      (D.direction q) x (D.center q) (D.direction_unit q)
  have hH :
      dot3 (finiteMultiviewRayInformation D x) x =
        ∑ q : Fin n,
          D.weight q *
            dot3 (finiteRayTransverseProjection (D.direction q) x) x := by
    simpa [finiteMultiviewRayInformation] using
      (finiteMultiview_dot3_weighted_sum D.weight
        (fun q => finiteRayTransverseProjection (D.direction q) x) x)
  have hb :
      dot3 (finiteMultiviewRayRightHandSide D) x =
        ∑ q : Fin n,
          D.weight q *
            dot3
              (finiteRayTransverseProjection (D.direction q) (D.center q)) x := by
    exact finiteMultiview_dot3_weighted_sum D.weight
      (fun q => finiteRayTransverseProjection (D.direction q)
        (D.center q)) x
  unfold finiteMultiviewRayObjective finiteMultiviewRayNormalObjective
    finiteMultiviewObjective
  simp_rw [hterm]
  rw [show
    (∑ q : Fin n, D.weight q *
      (dot3 (finiteRayTransverseProjection (D.direction q) x) x -
        2 * dot3 (finiteRayTransverseProjection (D.direction q) (D.center q)) x +
        normSq3 (finiteRayTransverseProjection (D.direction q) (D.center q)))) =
      (∑ q : Fin n, D.weight q *
        dot3 (finiteRayTransverseProjection (D.direction q) x) x) -
      2 * (∑ q : Fin n, D.weight q *
        dot3 (finiteRayTransverseProjection (D.direction q) (D.center q)) x) +
      finiteMultiviewRayConstant D by
        simp [finiteMultiviewRayConstant, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_add, mul_sub]
        have hfactor :
            (∑ q : Fin n, D.weight q *
              (2 * dot3
                (finiteRayTransverseProjection (D.direction q) (D.center q)) x)) =
              2 * (∑ q : Fin n, D.weight q *
                dot3
                  (finiteRayTransverseProjection (D.direction q) (D.center q)) x) := by
          calc
            _ = ∑ q : Fin n, 2 * (D.weight q *
                dot3
                  (finiteRayTransverseProjection (D.direction q) (D.center q)) x) := by
              apply Finset.sum_congr rfl
              intro q hq
              ring
            _ = _ := by rw [Finset.mul_sum]
        rw [hfactor]]
  rw [← hH, ← hb]
  -- The preceding rewrites already normalize the scalar identity.

/-- A geometric nondegeneracy condition for a finite ray family:
every nonzero displacement has a nonzero transverse component in
at least one positively weighted view. Equivalently, no nonzero
direction lies along every positively weighted camera ray. -/
def finiteMultiviewRayCoverage {n : ℕ}
    (D : FiniteMultiviewRayData n) : Prop :=
  ∀ e, e ≠ 0 →
    ∃ q : Fin n,
      0 < D.weight q ∧
      finiteRayTransverseProjection (D.direction q) e ≠ 0

/-- The information quadratic is the weighted sum of squared
transverse components. -/
theorem finiteMultiviewRayInformation_quadratic
    {n : ℕ} (D : FiniteMultiviewRayData n) (e : Vec3) :
    dot3 (finiteMultiviewRayInformation D e) e =
      ∑ q : Fin n,
        D.weight q *
          normSq3 (finiteRayTransverseProjection (D.direction q) e) := by
  simp only [finiteMultiviewRayInformation, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [finiteMultiview_dot3_weighted_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [finiteRayTransverseProjection_quadratic
    (D.direction q) e (D.direction_unit q)]

/-- The unweighted information operator is self-adjoint. -/
theorem finiteMultiviewRayInformation_selfAdjoint
    {n : ℕ} (D : FiniteMultiviewRayData n) (u v : Vec3) :
    dot3 (finiteMultiviewRayInformation D u) v =
      dot3 u (finiteMultiviewRayInformation D v) := by
  simp only [finiteMultiviewRayInformation, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [finiteMultiview_dot3_weighted_sum]
  rw [multiview_dot3_comm u
      (∑ q : Fin n, D.weight q • finiteRayTransverseProjection (D.direction q) v),
    finiteMultiview_dot3_weighted_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [multiview_dot3_comm
    (finiteRayTransverseProjection (D.direction q) v) u,
    finiteRayTransverseProjection_selfAdjoint]

/-- The coverage condition implies strict positive definiteness of
the finite ray information operator. -/
theorem finiteMultiviewRayInformation_positiveDefinite
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (hcoverage : finiteMultiviewRayCoverage D) :
    ∀ e, e ≠ 0 →
      0 < dot3 (finiteMultiviewRayInformation D e) e := by
  intro e he
  obtain ⟨q, hweight, htransverse⟩ := hcoverage e he
  rw [finiteMultiviewRayInformation_quadratic]
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (D.weight_nonneg j)
      (multiview_normSq3_nonneg _)
  · refine ⟨q, Finset.mem_univ q, mul_pos hweight ?_⟩
    have hnorm : normSq3
        (finiteRayTransverseProjection (D.direction q) e) ≠ 0 := by
      intro hz
      exact htransverse
        ((normSq3_eq_zero_iff _).mp hz)
    exact lt_of_le_of_ne (multiview_normSq3_nonneg _) (Ne.symm hnorm)

/-- Exact geometric criterion for nondegeneracy of the ordinary
finite multiview information operator. Its quadratic form is strictly
positive on every nonzero displacement if and only if every such
displacement has a nonzero transverse component in at least one
strictly positively weighted view.

**Assumptions:** a finite family of unit ray directions and
nonnegative correspondence weights. No lower bound uniform in the
view index and no two-nonparallel-rays premise are required. This is
the finite calibrated-ray model of Proposition 6.2. -/
theorem finiteMultiviewRayInformation_positiveDefinite_iff_coverage
    {n : ℕ} (D : FiniteMultiviewRayData n) :
    (∀ e, e ≠ 0 →
      0 < dot3 (finiteMultiviewRayInformation D e) e) ↔
      finiteMultiviewRayCoverage D := by
  constructor
  · intro hpositive e he
    by_contra hnone
    have hsum :
        (∑ q : Fin n,
          D.weight q *
            normSq3 (finiteRayTransverseProjection (D.direction q) e)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      by_cases hw : 0 < D.weight q
      · have htransverse :
            finiteRayTransverseProjection (D.direction q) e = 0 := by
          by_contra hne
          exact hnone ⟨q, hw, hne⟩
        simp [htransverse, normSq3, dot3]
      · have hweight : D.weight q = 0 :=
          le_antisymm (le_of_not_gt hw) (D.weight_nonneg q)
        simp [hweight]
    have hquadratic := finiteMultiviewRayInformation_quadratic D e
    rw [hsum] at hquadratic
    linarith [hpositive e he]
  · intro hcoverage
    exact finiteMultiviewRayInformation_positiveDefinite D hcoverage

/-- The visibility-weighted information quadratic is the sum of
transverse precision energies. -/
theorem finiteVisibilityRayInformation_quadratic
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) (e : Vec3) :
    dot3 (finiteVisibilityRayInformation D e) e =
      ∑ q : Fin n,
        D.visibility q *
          dot3
            ((D.precision q).apply
              (finiteRayTransverseProjection (D.direction q) e))
            (finiteRayTransverseProjection (D.direction q) e) := by
  simp only [finiteVisibilityRayInformation, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  rw [finiteMultiview_dot3_weighted_sum]
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  exact finiteRayTransverseProjection_selfAdjoint
    (D.direction q)
    ((D.precision q).apply
      (finiteRayTransverseProjection (D.direction q) e)) e

/-- The finite visibility-weighted information operator is positive
semidefinite even when transverse coverage fails. Each summand in its
quadratic form is nonnegative: a zero transverse projection contributes
zero, while a nonzero transverse projection has positive precision
energy. -/
theorem finiteVisibilityRayInformation_quadratic_nonneg
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) (e : Vec3) :
    0 ≤ dot3 (finiteVisibilityRayInformation D e) e := by
  rw [finiteVisibilityRayInformation_quadratic]
  apply Finset.sum_nonneg
  intro q hq
  apply mul_nonneg (D.visibility_nonneg q)
  let P := finiteRayTransverseProjection (D.direction q)
  by_cases hz : P e = 0
  · have hz' : finiteRayTransverseProjection (D.direction q) e = 0 := hz
    simp [hz', dot3]
  · have hproj : P (P e) = P e :=
      finiteRayTransverseProjection_idempotent
        (D.direction q) e (D.direction_unit q)
    exact le_of_lt ((D.precision q).positiveOnTransverse
      (D.direction q) (P e) (D.direction_unit q) hproj hz)

/-- A geometric coverage condition for the visibility-weighted rays:
every nonzero displacement is transverse to at least one view with
strictly positive posterior visibility. -/
def finiteVisibilityRayCoverage {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) : Prop :=
  ∀ e, e ≠ 0 →
    ∃ q : Fin n,
      0 < D.visibility q ∧
      finiteRayTransverseProjection (D.direction q) e ≠ 0

/-- The visibility-weighted information operator is self-adjoint. -/
theorem finiteVisibilityRayInformation_selfAdjoint
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) (u v : Vec3) :
    dot3 (finiteVisibilityRayInformation D u) v =
      dot3 u (finiteVisibilityRayInformation D v) := by
  simp only [finiteVisibilityRayInformation, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  rw [finiteMultiview_dot3_weighted_sum]
  rw [multiview_dot3_comm u
      (∑ q : Fin n, D.visibility q •
        finiteRayTransverseProjection (D.direction q)
          ((D.precision q).apply
            (finiteRayTransverseProjection (D.direction q) v))),
    finiteMultiview_dot3_weighted_sum]
  apply Finset.sum_congr rfl
  intro q hq
  let P := finiteRayTransverseProjection (D.direction q)
  let W := (D.precision q).apply
  calc
    D.visibility q * dot3 (P (W (P u))) v =
        D.visibility q * dot3 (W (P u)) (P v) := by
          rw [finiteRayTransverseProjection_selfAdjoint]
    _ = D.visibility q * dot3 (P u) (W (P v)) := by
          rw [(D.precision q).selfAdjoint]
    _ = D.visibility q * dot3 u (P (W (P v))) := by
          rw [finiteRayTransverseProjection_selfAdjoint]
    _ = D.visibility q * dot3 (P (W (P v))) u := by
          rw [multiview_dot3_comm]

/-- The visibility-weighted information operator is positive definite
under transverse coverage by positively visible views. -/
theorem finiteVisibilityRayInformation_positiveDefinite
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (hcoverage : finiteVisibilityRayCoverage D) :
    ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e := by
  intro e he
  obtain ⟨q, hvisibility, htransverse⟩ := hcoverage e he
  rw [finiteVisibilityRayInformation_quadratic]
  apply Finset.sum_pos'
  · intro j hj
    have hv :
        finiteRayTransverseProjection (D.direction j)
          (finiteRayTransverseProjection (D.direction j) e) =
            finiteRayTransverseProjection (D.direction j) e :=
      finiteRayTransverseProjection_idempotent
        (D.direction j) e (D.direction_unit j)
    by_cases hz :
        finiteRayTransverseProjection (D.direction j) e = 0
    · simp [hz, dot3]
    · exact mul_nonneg (D.visibility_nonneg j)
        (le_of_lt ((D.precision j).positiveOnTransverse
          (D.direction j)
          (finiteRayTransverseProjection (D.direction j) e)
          (D.direction_unit j) hv hz))
  · refine ⟨q, Finset.mem_univ q, mul_pos hvisibility ?_⟩
    have hv :
        finiteRayTransverseProjection (D.direction q)
          (finiteRayTransverseProjection (D.direction q) e) =
            finiteRayTransverseProjection (D.direction q) e :=
      finiteRayTransverseProjection_idempotent
        (D.direction q) e (D.direction_unit q)
    exact (D.precision q).positiveOnTransverse
      (D.direction q)
      (finiteRayTransverseProjection (D.direction q) e)
      (D.direction_unit q) hv htransverse

/-- Exact geometric criterion for nondegeneracy of the finite
visibility-weighted information operator. Its quadratic form is
strictly positive on every nonzero displacement if and only if every
such displacement has a nonzero transverse component in at least one
view with strictly positive visibility.

**Assumptions:** a finite family of unit ray directions; nonnegative
visibility weights; and, for each view, a self-adjoint precision map
strictly positive on its transverse plane. No lower bound uniform in
the view index is assumed. The result concerns the finite information
operator in Definition 6.3, not a continuous camera field. -/
theorem finiteVisibilityRayInformation_positiveDefinite_iff_coverage
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) :
    (∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e) ↔
      finiteVisibilityRayCoverage D := by
  constructor
  · intro hpositive e he
    by_contra hnone
    have hsum :
        (∑ q : Fin n,
          D.visibility q *
            dot3
              ((D.precision q).apply
                (finiteRayTransverseProjection (D.direction q) e))
              (finiteRayTransverseProjection (D.direction q) e)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      by_cases hv : 0 < D.visibility q
      · have htransverse :
            finiteRayTransverseProjection (D.direction q) e = 0 := by
          by_contra hne
          exact hnone ⟨q, hv, hne⟩
        simp only [htransverse, map_zero]
        apply mul_eq_zero.mpr
        exact Or.inr (by simp [dot3])
      · have hvisibility : D.visibility q = 0 :=
          le_antisymm (le_of_not_gt hv) (D.visibility_nonneg q)
        simp [hvisibility]
    have hquadratic := finiteVisibilityRayInformation_quadratic D e
    rw [hsum] at hquadratic
    linarith [hpositive e he]
  · intro hcoverage
    exact finiteVisibilityRayInformation_positiveDefinite D hcoverage

/-- Theorem 6.4's visibility-weighted normal equations have a unique
minimizer when the explicit finite transverse-coverage condition
holds. -/
theorem finiteVisibilityRay_unique_of_coverage
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (hcoverage : finiteVisibilityRayCoverage D) :
    ∃! xstar : Vec3,
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D ∧
      ∀ x : Vec3,
        finiteVisibilityRayNormalObjective D xstar ≤
          finiteVisibilityRayNormalObjective D x := by
  exact finiteMultiview_normal_equation_is_unique_minimizer
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayRightHandSide D)
    (finiteVisibilityRayInformation_selfAdjoint D)
    (finiteVisibilityRayInformation_positiveDefinite D hcoverage)

/-- Proposition 6.2's normal equations have a unique minimizer when
the finite rays satisfy the explicit transverse-coverage condition. -/
theorem finiteMultiviewRay_unique_of_coverage
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (hcoverage : finiteMultiviewRayCoverage D) :
    ∃! xstar : Vec3,
      finiteMultiviewRayInformation D xstar =
        finiteMultiviewRayRightHandSide D ∧
      ∀ x : Vec3,
        finiteMultiviewRayNormalObjective D xstar ≤
          finiteMultiviewRayNormalObjective D x := by
  exact finiteMultiview_normal_equation_is_unique_minimizer
    (finiteMultiviewRayInformation D)
    (finiteMultiviewRayRightHandSide D)
    (finiteMultiviewRayInformation_selfAdjoint D)
    (finiteMultiviewRayInformation_positiveDefinite D hcoverage)



/-- The constant term in the expansion of the visibility-weighted
objective (47). -/
def finiteVisibilityRayConstant {n : ℕ}
    (D : FiniteVisibilityWeightedRayData n) : ℝ :=
  ∑ q : Fin n,
    D.visibility q *
      dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))
        (finiteRayTransverseProjection (D.direction q) (D.center q) +
          D.correction q)

/-- Exact expansion of a residual quadratic for a self-adjoint
precision operator. -/
theorem finiteMultiview_precision_residual_expand
    (W : Vec3 →ₗ[ℝ] Vec3)
    (hself : ∀ u v, dot3 (W u) v = dot3 u (W v))
    (a v : Vec3) :
    dot3 (W (a - v)) (a - v) =
      dot3 (W a) a - 2 * dot3 (W v) a + dot3 (W v) v := by
  have hmap : W (a - v) = W a - W v := map_sub W a v
  have hcross : dot3 (W a) v = dot3 (W v) a := by
    calc
      dot3 (W a) v = dot3 a (W v) := hself a v
      _ = dot3 (W v) a := multiview_dot3_comm _ _
  rw [hmap]
  rw [multiview_dot3_sub_left, multiview_dot3_sub_right]
  rw [hcross, multiview_dot3_sub_right]
  ring_nf

/-- The residual in (47) is exactly P_q X minus the calibrated
transverse offset P_q c_q + e_q. -/
theorem finiteVisibilityRayResidual_eq_projected_minus_offset
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (q : Fin n) (x : Vec3) :
    finiteVisibilityRayResidual D q x =
      finiteRayTransverseProjection (D.direction q) x -
        (finiteRayTransverseProjection (D.direction q) (D.center q) +
          D.correction q) := by
  simp [finiteVisibilityRayResidual, map_sub]
  abel

/-- Exact expansion of equation (47): its difference from the
normal-equation quadratic is the displayed, X-independent constant. -/
theorem finiteVisibilityRayObjective_eq_normalObjective_add_constant
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) (x : Vec3) :
    finiteVisibilityRayObjective D x =
      finiteVisibilityRayNormalObjective D x +
        finiteVisibilityRayConstant D := by
  have hH :
      dot3 (finiteVisibilityRayInformation D x) x =
        ∑ q : Fin n,
          D.visibility q *
            dot3
              ((D.precision q).apply
                (finiteRayTransverseProjection (D.direction q) x))
              (finiteRayTransverseProjection (D.direction q) x) :=
    finiteVisibilityRayInformation_quadratic D x
  have hb :
      dot3 (finiteVisibilityRayRightHandSide D) x =
        ∑ q : Fin n,
          D.visibility q *
            dot3
              ((D.precision q).apply
                (finiteRayTransverseProjection (D.direction q)
                  (D.center q) + D.correction q))
              (finiteRayTransverseProjection (D.direction q) x) := by
    change dot3
      (∑ q : Fin n, D.visibility q •
        finiteRayTransverseProjection (D.direction q)
          ((D.precision q).apply
            (finiteRayTransverseProjection (D.direction q) (D.center q) +
              D.correction q))) x = _
    rw [finiteMultiview_dot3_weighted_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (fun z : ℝ => D.visibility q * z)
      (finiteRayTransverseProjection_selfAdjoint
        (D.direction q)
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q)) x)
  have hterm (q : Fin n) :
      dot3
        ((D.precision q).apply (finiteVisibilityRayResidual D q x))
        (finiteVisibilityRayResidual D q x) =
      dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) x))
        (finiteRayTransverseProjection (D.direction q) x) -
      2 * dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))
        (finiteRayTransverseProjection (D.direction q) x) +
      dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))
        (finiteRayTransverseProjection (D.direction q) (D.center q) +
          D.correction q) := by
    rw [finiteVisibilityRayResidual_eq_projected_minus_offset]
    exact finiteMultiview_precision_residual_expand
      (D.precision q).apply (D.precision q).selfAdjoint
      (finiteRayTransverseProjection (D.direction q) x)
      (finiteRayTransverseProjection (D.direction q) (D.center q) +
        D.correction q)
  unfold finiteVisibilityRayObjective finiteVisibilityRayNormalObjective
    finiteMultiviewObjective
  simp_rw [hterm]
  rw [show
    (∑ q : Fin n, D.visibility q *
      (dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) x))
        (finiteRayTransverseProjection (D.direction q) x) -
       2 * dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))
        (finiteRayTransverseProjection (D.direction q) x) +
       dot3
        ((D.precision q).apply
          (finiteRayTransverseProjection (D.direction q) (D.center q) +
            D.correction q))
        (finiteRayTransverseProjection (D.direction q) (D.center q) +
          D.correction q))) =
      (∑ q : Fin n, D.visibility q *
        dot3
          ((D.precision q).apply
            (finiteRayTransverseProjection (D.direction q) x))
          (finiteRayTransverseProjection (D.direction q) x)) -
      2 * (∑ q : Fin n, D.visibility q *
        dot3
          ((D.precision q).apply
            (finiteRayTransverseProjection (D.direction q) (D.center q) +
              D.correction q))
          (finiteRayTransverseProjection (D.direction q) x)) +
      finiteVisibilityRayConstant D by
        simp [finiteVisibilityRayConstant, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_add, mul_sub]
        have hfactor :
            (∑ q : Fin n, D.visibility q *
              (2 * dot3
                ((D.precision q).apply
                  (finiteRayTransverseProjection (D.direction q)
                    (D.center q) + D.correction q))
                (finiteRayTransverseProjection (D.direction q) x))) =
              2 * (∑ q : Fin n, D.visibility q *
                dot3
                  ((D.precision q).apply
                    (finiteRayTransverseProjection (D.direction q)
                      (D.center q) + D.correction q))
                  (finiteRayTransverseProjection (D.direction q) x)) := by
          calc
            _ = ∑ q : Fin n, 2 * (D.visibility q *
                dot3
                  ((D.precision q).apply
                    (finiteRayTransverseProjection (D.direction q)
                      (D.center q) + D.correction q))
                  (finiteRayTransverseProjection (D.direction q) x)) := by
              apply Finset.sum_congr rfl
              intro q hq
              ring
            _ = _ := by rw [Finset.mul_sum]
        simp only [← map_add]
        rw [hfactor]]
  rw [← hH, ← hb]

/-- A zero transverse component implies parallelism of the ray and
the displacement. -/
theorem finiteRayTransverseProjection_zero_cross
    (r e : Vec3) (hzero : finiteRayTransverseProjection r e = 0) :
    cross3 r e = 0 := by
  have heq : e = (dot3 r e) • r := by
    have hsub : e - (dot3 r e) • r = 0 := by
      simpa [finiteRayTransverseProjection] using hzero
    exact sub_eq_zero.mp hsub
  rw [heq, cross3_smul_right, cross3_self]
  simp

/-- Two positively weighted, nonparallel calibrated rays are a
sufficient geometric condition for transverse coverage. -/
theorem finiteMultiviewRayCoverage_of_two_nonparallel
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (q₁ q₂ : Fin n)
    (hw₁ : 0 < D.weight q₁) (hw₂ : 0 < D.weight q₂)
    (hnonparallel :
      cross3 (D.direction q₁) (D.direction q₂) ≠ 0) :
    finiteMultiviewRayCoverage D := by
  intro e he
  by_contra hnone
  have hq₁ :
      finiteRayTransverseProjection (D.direction q₁) e = 0 := by
    by_contra hne
    exact hnone ⟨q₁, hw₁, hne⟩
  have hq₂ :
      finiteRayTransverseProjection (D.direction q₂) e = 0 := by
    by_contra hne
    exact hnone ⟨q₂, hw₂, hne⟩
  have hc₁ := finiteRayTransverseProjection_zero_cross
    (D.direction q₁) e hq₁
  have hc₂ := finiteRayTransverseProjection_zero_cross
    (D.direction q₂) e hq₂
  have hr₁ : D.direction q₁ ≠ 0 := by
    intro hz
    have := D.direction_unit q₁
    simp [hz, normSq3, dot3] at this
  have hr₂ : D.direction q₂ ≠ 0 := by
    intro hz
    have := D.direction_unit q₂
    simp [hz, normSq3, dot3] at this
  obtain ⟨a, he₁⟩ :=
    (cross3_eq_zero_iff_parallel (D.direction q₁) e).mp hc₁
      |>.resolve_left hr₁
  obtain ⟨b, he₂⟩ :=
    (cross3_eq_zero_iff_parallel (D.direction q₂) e).mp hc₂
      |>.resolve_left hr₂
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he₁
    exact he he₁
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he₂
    exact he he₂
  have hdir : D.direction q₂ = (a / b) • D.direction q₁ := by
    ext i
    have hi : a * D.direction q₁ i = b * D.direction q₂ i := by
      have := congrFun (he₁.symm.trans he₂) i
      simpa [Pi.smul_apply] using this
    have hb' : b ≠ 0 := hb
    field_simp [hb]
    nlinarith [hi]
  apply hnonparallel
  rw [hdir, cross3_smul_right, cross3_self]
  simp

/-- Exact finite geometric characterization of transverse coverage:
the positively weighted ray family covers every nonzero displacement
if and only if it contains at least one pair of nonparallel ray
directions with strictly positive weights. The pair need not be
specified in advance; it may be selected from any finite family.

**Assumptions:** finite calibrated unit ray directions and
nonnegative correspondence weights. No uniform positive lower bound
on weights or prescribed pair of views is assumed. This is only the
finite three-dimensional ray model. -/
theorem finiteMultiviewRayCoverage_iff_exists_two_nonparallel
    {n : ℕ} (D : FiniteMultiviewRayData n) :
    finiteMultiviewRayCoverage D ↔
      ∃ q₁ q₂ : Fin n,
        0 < D.weight q₁ ∧
        0 < D.weight q₂ ∧
        cross3 (D.direction q₁) (D.direction q₂) ≠ 0 := by
  constructor
  · intro hcoverage
    let e : Vec3 := fun _ => 1
    have he : e ≠ 0 := by
      intro hz
      have hzero := congrFun hz 0
      norm_num [e] at hzero
    obtain ⟨q₁, hw₁, _⟩ := hcoverage e he
    have hr₁ : D.direction q₁ ≠ 0 := by
      intro hz
      have hunit := D.direction_unit q₁
      rw [hz] at hunit
      norm_num [normSq3, dot3] at hunit
    obtain ⟨q₂, hw₂, htransverse⟩ :=
      hcoverage (D.direction q₁) hr₁
    have hr₂ : D.direction q₂ ≠ 0 := by
      intro hz
      have hunit := D.direction_unit q₂
      rw [hz] at hunit
      norm_num [normSq3, dot3] at hunit
    have hnonparallel :
        cross3 (D.direction q₂) (D.direction q₁) ≠ 0 := by
      intro hcross
      obtain ⟨a, hparallel⟩ :=
        (cross3_eq_zero_iff_parallel
          (D.direction q₂) (D.direction q₁)).mp hcross
          |>.resolve_left hr₂
      have hrr : dot3 (D.direction q₂) (D.direction q₂) = 1 := by
        simpa [normSq3] using D.direction_unit q₂
      have hdot :
          dot3 (D.direction q₂) (a • D.direction q₂) = a := by
        calc
          dot3 (D.direction q₂) (a • D.direction q₂) =
              dot3 (a • D.direction q₂) (D.direction q₂) :=
                multiview_dot3_comm _ _
          _ = a * dot3 (D.direction q₂) (D.direction q₂) :=
                finiteMultiview_dot3_smul_left a
                  (D.direction q₂) (D.direction q₂)
          _ = a := by rw [hrr]; ring
      have hprojection :
          finiteRayTransverseProjection (D.direction q₂)
              (a • D.direction q₂) = 0 := by
        change
          (a • D.direction q₂) -
            dot3 (D.direction q₂) (a • D.direction q₂) •
              D.direction q₂ = 0
        rw [hdot]
        ext i
        simp [Pi.smul_apply]
      have hzero :
          finiteRayTransverseProjection
              (D.direction q₂) (D.direction q₁) = 0 := by
        rw [hparallel]
        exact hprojection
      exact htransverse hzero
    exact ⟨q₂, q₁, hw₂, hw₁, hnonparallel⟩
  · rintro ⟨q₁, q₂, hw₁, hw₂, hnonparallel⟩
    exact finiteMultiviewRayCoverage_of_two_nonparallel
      D q₁ q₂ hw₁ hw₂ hnonparallel


theorem finiteVisibilityRayCoverage_of_two_nonparallel
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (q₁ q₂ : Fin n)
    (hv₁ : 0 < D.visibility q₁) (hv₂ : 0 < D.visibility q₂)
    (hnonparallel :
      cross3 (D.direction q₁) (D.direction q₂) ≠ 0) :
    finiteVisibilityRayCoverage D := by
  intro e he
  by_contra hnone
  have hq₁ :
      finiteRayTransverseProjection (D.direction q₁) e = 0 := by
    by_contra hne
    exact hnone ⟨q₁, hv₁, hne⟩
  have hq₂ :
      finiteRayTransverseProjection (D.direction q₂) e = 0 := by
    by_contra hne
    exact hnone ⟨q₂, hv₂, hne⟩
  have hc₁ := finiteRayTransverseProjection_zero_cross
    (D.direction q₁) e hq₁
  have hc₂ := finiteRayTransverseProjection_zero_cross
    (D.direction q₂) e hq₂
  have hr₁ : D.direction q₁ ≠ 0 := by
    intro hz
    have := D.direction_unit q₁
    simp [hz, normSq3, dot3] at this
  have hr₂ : D.direction q₂ ≠ 0 := by
    intro hz
    have := D.direction_unit q₂
    simp [hz, normSq3, dot3] at this
  obtain ⟨a, he₁⟩ :=
    (cross3_eq_zero_iff_parallel (D.direction q₁) e).mp hc₁
      |>.resolve_left hr₁
  obtain ⟨b, he₂⟩ :=
    (cross3_eq_zero_iff_parallel (D.direction q₂) e).mp hc₂
      |>.resolve_left hr₂
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he₁
    exact he he₁
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he₂
    exact he he₂
  have hdir : D.direction q₂ = (a / b) • D.direction q₁ := by
    ext i
    have hi : a * D.direction q₁ i = b * D.direction q₂ i := by
      have := congrFun (he₁.symm.trans he₂) i
      simpa [Pi.smul_apply] using this
    field_simp [hb]
    nlinarith [hi]
  apply hnonparallel
  rw [hdir, cross3_smul_right, cross3_self]
  simp

/-- Exact finite geometric characterization of visibility-weighted
transverse coverage: every nonzero displacement has a nonzero
transverse component in a positively visible view if and only if
the finite ray family contains a positively visible nonparallel pair.

**Assumptions:** finite unit ray directions, nonnegative posterior
visibility weights, and the existing per-view transverse-precision
structure. The characterization itself uses the visibility weights
and unit directions; no uniform positive visibility lower bound,
prescribed pair, or continuity assumption is required. -/
theorem finiteVisibilityRayCoverage_iff_exists_two_nonparallel
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) :
    finiteVisibilityRayCoverage D ↔
      ∃ q₁ q₂ : Fin n,
        0 < D.visibility q₁ ∧
        0 < D.visibility q₂ ∧
        cross3 (D.direction q₁) (D.direction q₂) ≠ 0 := by
  constructor
  · intro hcoverage
    let e : Vec3 := fun _ => 1
    have he : e ≠ 0 := by
      intro hz
      have hzero := congrFun hz 0
      norm_num [e] at hzero
    obtain ⟨q₁, hv₁, _⟩ := hcoverage e he
    have hr₁ : D.direction q₁ ≠ 0 := by
      intro hz
      have hunit := D.direction_unit q₁
      rw [hz] at hunit
      norm_num [normSq3, dot3] at hunit
    obtain ⟨q₂, hv₂, htransverse⟩ :=
      hcoverage (D.direction q₁) hr₁
    have hr₂ : D.direction q₂ ≠ 0 := by
      intro hz
      have hunit := D.direction_unit q₂
      rw [hz] at hunit
      norm_num [normSq3, dot3] at hunit
    have hnonparallel :
        cross3 (D.direction q₂) (D.direction q₁) ≠ 0 := by
      intro hcross
      obtain ⟨a, hparallel⟩ :=
        (cross3_eq_zero_iff_parallel
          (D.direction q₂) (D.direction q₁)).mp hcross
          |>.resolve_left hr₂
      have hrr : dot3 (D.direction q₂) (D.direction q₂) = 1 := by
        simpa [normSq3] using D.direction_unit q₂
      have hdot :
          dot3 (D.direction q₂) (a • D.direction q₂) = a := by
        calc
          dot3 (D.direction q₂) (a • D.direction q₂) =
              dot3 (a • D.direction q₂) (D.direction q₂) :=
                multiview_dot3_comm _ _
          _ = a * dot3 (D.direction q₂) (D.direction q₂) :=
                finiteMultiview_dot3_smul_left a
                  (D.direction q₂) (D.direction q₂)
          _ = a := by rw [hrr]; ring
      have hprojection :
          finiteRayTransverseProjection (D.direction q₂)
              (a • D.direction q₂) = 0 := by
        change
          (a • D.direction q₂) -
            dot3 (D.direction q₂) (a • D.direction q₂) •
              D.direction q₂ = 0
        rw [hdot]
        ext i
        simp [Pi.smul_apply]
      have hzero :
          finiteRayTransverseProjection
              (D.direction q₂) (D.direction q₁) = 0 := by
        rw [hparallel]
        exact hprojection
      exact htransverse hzero
    exact ⟨q₂, q₁, hv₂, hv₁, hnonparallel⟩
  · rintro ⟨q₁, q₂, hv₁, hv₂, hnonparallel⟩
    exact finiteVisibilityRayCoverage_of_two_nonparallel
      D q₁ q₂ hv₁ hv₂ hnonparallel


/-- Strict minimization of the original equation-(44) residual
objective follows from the exact expansion and positive definiteness. -/
theorem finiteMultiviewRayObjective_strict_minimum
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (xstar : Vec3)
    (hself : ∀ u v,
      dot3 (finiteMultiviewRayInformation D u) v =
        dot3 u (finiteMultiviewRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteMultiviewRayInformation D e) e)
    (hnormal :
      finiteMultiviewRayInformation D xstar =
        finiteMultiviewRayRightHandSide D) :
    ∀ x, x ≠ xstar →
      finiteMultiviewRayObjective D xstar <
        finiteMultiviewRayObjective D x := by
  intro x hne
  have he : x - xstar ≠ 0 := by
    intro hz
    apply hne
    exact sub_eq_zero.mp hz
  have hpos := hpositive (x - xstar) he
  have hdiff := finiteMultiviewObjective_difference
    (finiteMultiviewRayInformation D)
    (finiteMultiviewRayRightHandSide D) xstar x hself hnormal
  rw [finiteMultiviewRayObjective_eq_normalObjective_add_constant D x,
    finiteMultiviewRayObjective_eq_normalObjective_add_constant D xstar]
  unfold finiteMultiviewRayNormalObjective finiteMultiviewObjective
  unfold finiteMultiviewObjective at hdiff
  linarith

/-- Strict minimization of the original equation-(47) visibility
objective follows from the exact expansion and positive definiteness. -/
theorem finiteVisibilityRayObjective_strict_minimum
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (hnormal :
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D) :
    ∀ x, x ≠ xstar →
      finiteVisibilityRayObjective D xstar <
        finiteVisibilityRayObjective D x := by
  intro x hne
  have he : x - xstar ≠ 0 := by
    intro hz
    apply hne
    exact sub_eq_zero.mp hz
  have hpos := hpositive (x - xstar) he
  have hdiff := finiteMultiviewObjective_difference
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayRightHandSide D) xstar x hself hnormal
  rw [finiteVisibilityRayObjective_eq_normalObjective_add_constant D x,
    finiteVisibilityRayObjective_eq_normalObjective_add_constant D xstar]
  unfold finiteVisibilityRayNormalObjective finiteMultiviewObjective
  unfold finiteMultiviewObjective at hdiff
  linarith

/-- Left-inverse identity for the finite positive-definite information
operator. -/
theorem finiteRayGaussianCovariance_left_inverse
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e)
    (x : Vec3) :
    finiteRayGaussianCovariance H hpositive (H x) = x := by
  simp [finiteRayGaussianCovariance]

/-- The inverse of a self-adjoint positive-definite information
operator is self-adjoint. -/
theorem finiteRayGaussianCovariance_selfAdjoint
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (u v : Vec3) :
    dot3 (finiteRayGaussianCovariance H hpositive u) v =
      dot3 u (finiteRayGaussianCovariance H hpositive v) := by
  calc
    dot3 (finiteRayGaussianCovariance H hpositive u) v =
        dot3 (finiteRayGaussianCovariance H hpositive u)
          (H (finiteRayGaussianCovariance H hpositive v)) := by
            rw [finiteRayGaussianCovariance_right_inverse]
    _ = dot3
          (H (finiteRayGaussianCovariance H hpositive u))
          (finiteRayGaussianCovariance H hpositive v) :=
        (hself _ _).symm
    _ = dot3 u (finiteRayGaussianCovariance H hpositive v) := by
          rw [finiteRayGaussianCovariance_right_inverse]

/-- The inverse of a positive-definite information operator is
itself positive definite: every nonzero finite displacement has
strictly positive covariance quadratic form. -/
theorem finiteRayGaussianCovariance_positiveDefinite
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e)
    (u : Vec3) (hu : u ≠ 0) :
    0 < dot3 (finiteRayGaussianCovariance H hpositive u) u := by
  have hCu : finiteRayGaussianCovariance H hpositive u ≠ 0 := by
    intro hz
    apply hu
    calc
      u = H (finiteRayGaussianCovariance H hpositive u) :=
        (finiteRayGaussianCovariance_right_inverse H hpositive u).symm
      _ = H 0 := by rw [hz]
      _ = 0 := map_zero H
  have hcov := hpositive
    (finiteRayGaussianCovariance H hpositive u) hCu
  calc
    0 < dot3
        (H (finiteRayGaussianCovariance H hpositive u))
        (finiteRayGaussianCovariance H hpositive u) := hcov
    _ = dot3
        (finiteRayGaussianCovariance H hpositive u)
        (H (finiteRayGaussianCovariance H hpositive u)) :=
      multiview_dot3_comm _ _
    _ = dot3 (finiteRayGaussianCovariance H hpositive u) u := by
      rw [finiteRayGaussianCovariance_right_inverse]

/-- Algebraic interface for a finite independent-Gaussian information
model. Each whitened ray score contributes the same operator to
Fisher information and score covariance; independence is represented
by additivity of the score covariance over the finite ray family.
This is a finite covariance identity interface, not a probability
density/integration formalization. -/
structure FiniteGaussianInformationModel (n : ℕ) where
  rayInformation : Fin n → Vec3 →ₗ[ℝ] Vec3
  rayScoreCovariance : Fin n → Vec3 →ₗ[ℝ] Vec3
  information : Vec3 →ₗ[ℝ] Vec3
  scoreCovariance : Vec3 →ₗ[ℝ] Vec3
  information_selfAdjoint : ∀ u v,
    dot3 (information u) v = dot3 u (information v)
  rayScoreCovariance_eq_information : ∀ q,
    rayScoreCovariance q = rayInformation q
  information_eq_sum :
    information = ∑ q : Fin n, rayInformation q
  scoreCovariance_eq_sum :
    scoreCovariance = ∑ q : Fin n, rayScoreCovariance q

/-- The independent finite score covariance equals the Fisher
information operator by finite additivity of independent ray scores. -/
theorem finiteGaussianInformationModel_scoreCovariance_eq_information
    {n : ℕ} (M : FiniteGaussianInformationModel n) :
    M.scoreCovariance = M.information := by
  rw [M.scoreCovariance_eq_sum, M.information_eq_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact M.rayScoreCovariance_eq_information q

/-- Covariance of the linear estimator H⁻¹ times the aggregate score:
H⁻¹ Cov(score) (H⁻¹)ᵀ. The transpose is represented by the same
inverse because the information operator is self-adjoint. -/
def finiteGaussianEstimatorCovariance
    {n : ℕ} (M : FiniteGaussianInformationModel n)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (M.information e) e) : Vec3 →ₗ[ℝ] Vec3 :=
  (finiteRayGaussianCovariance M.information hpositive).comp
    (M.scoreCovariance.comp
      (finiteRayGaussianCovariance M.information hpositive))

/-- Algebraic covariance identity for the finite independent-Gaussian
information model: the linear least-squares estimator has covariance
H⁻¹. The self-adjointness field makes the right-hand inverse factor
the adjoint of the estimator map. This proves the finite covariance
operator identity without claiming a Gaussian density or integral
theorem. -/
theorem finiteGaussianEstimatorCovariance_eq_inverse
    {n : ℕ} (M : FiniteGaussianInformationModel n)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (M.information e) e)
    (x : Vec3) :
    finiteGaussianEstimatorCovariance M hpositive x =
      finiteRayGaussianCovariance M.information hpositive x := by
  simp [finiteGaussianEstimatorCovariance,
    finiteGaussianInformationModel_scoreCovariance_eq_information,
    finiteRayGaussianCovariance_left_inverse]



/-- Square-completion identity for the original equation-(44)
residual objective at a normal-equation solution. -/
theorem finiteMultiviewRayObjective_difference
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (xstar x : Vec3)
    (hself : ∀ u v,
      dot3 (finiteMultiviewRayInformation D u) v =
        dot3 u (finiteMultiviewRayInformation D v))
    (hnormal :
      finiteMultiviewRayInformation D xstar =
        finiteMultiviewRayRightHandSide D) :
    finiteMultiviewRayObjective D x -
      finiteMultiviewRayObjective D xstar =
        dot3 (finiteMultiviewRayInformation D (x - xstar))
          (x - xstar) := by
  rw [finiteMultiviewRayObjective_eq_normalObjective_add_constant D x,
    finiteMultiviewRayObjective_eq_normalObjective_add_constant D xstar]
  simp only [finiteMultiviewRayNormalObjective]
  have hcancel :
      finiteMultiviewObjective (finiteMultiviewRayInformation D)
          (finiteMultiviewRayRightHandSide D) x +
        finiteMultiviewRayConstant D -
      (finiteMultiviewObjective (finiteMultiviewRayInformation D)
          (finiteMultiviewRayRightHandSide D) xstar +
        finiteMultiviewRayConstant D) =
      finiteMultiviewObjective (finiteMultiviewRayInformation D)
          (finiteMultiviewRayRightHandSide D) x -
        finiteMultiviewObjective (finiteMultiviewRayInformation D)
          (finiteMultiviewRayRightHandSide D) xstar := by ring
  rw [hcancel,
    finiteMultiviewObjective_difference
      (finiteMultiviewRayInformation D)
      (finiteMultiviewRayRightHandSide D) xstar x hself hnormal]

/-- Square-completion identity for the original equation-(47)
visibility-weighted objective at a normal-equation solution. -/
theorem finiteVisibilityRayObjective_difference
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar x : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hnormal :
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D) :
    finiteVisibilityRayObjective D x -
      finiteVisibilityRayObjective D xstar =
        dot3 (finiteVisibilityRayInformation D (x - xstar))
          (x - xstar) := by
  rw [finiteVisibilityRayObjective_eq_normalObjective_add_constant D x,
    finiteVisibilityRayObjective_eq_normalObjective_add_constant D xstar]
  simp only [finiteVisibilityRayNormalObjective]
  have hcancel :
      finiteMultiviewObjective (finiteVisibilityRayInformation D)
          (finiteVisibilityRayRightHandSide D) x +
        finiteVisibilityRayConstant D -
      (finiteMultiviewObjective (finiteVisibilityRayInformation D)
          (finiteVisibilityRayRightHandSide D) xstar +
        finiteVisibilityRayConstant D) =
      finiteMultiviewObjective (finiteVisibilityRayInformation D)
          (finiteVisibilityRayRightHandSide D) x -
        finiteMultiviewObjective (finiteVisibilityRayInformation D)
          (finiteVisibilityRayRightHandSide D) xstar := by ring
  rw [hcancel,
    finiteMultiviewObjective_difference
      (finiteVisibilityRayInformation D)
      (finiteVisibilityRayRightHandSide D) xstar x hself hnormal]

/-- A solution of the finite visibility-weighted normal equations
is a global minimizer of the original residual objective, even without
transverse coverage. Coverage is needed for uniqueness and strict
minimality, but not for existence of a global minimum at a normal-
equation solution.

**Assumptions:** finite visibility-weighted ray data, self-adjointness
of the assembled information operator, and the stated normal equation.
No coverage or positive-definiteness assumption is imposed. -/
theorem finiteVisibilityRayObjective_global_minimum_without_coverage
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hnormal :
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D) :
    ∀ x, finiteVisibilityRayObjective D xstar ≤
      finiteVisibilityRayObjective D x := by
  intro x
  have hdiff := finiteVisibilityRayObjective_difference D xstar x hself hnormal
  have hnonneg := finiteVisibilityRayInformation_quadratic_nonneg D (x - xstar)
  linarith

/-- The inverse estimator map in the algebraic Gaussian model is
self-adjoint, so its right covariance factor is its adjoint. -/
theorem finiteGaussianInformationModel_inverse_selfAdjoint
    {n : ℕ} (M : FiniteGaussianInformationModel n)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (M.information e) e)
    (u v : Vec3) :
    dot3 (finiteRayGaussianCovariance M.information hpositive u) v =
      dot3 u (finiteRayGaussianCovariance M.information hpositive v) :=
  finiteRayGaussianCovariance_selfAdjoint
    M.information hpositive M.information_selfAdjoint u v



/-- The algebraic independent-Gaussian score model specialized to
Definition 6.3: each ray contributes π_q P_qᵀ W_q P_q to both the
information and the whitened score covariance. Independence is the
finite additive covariance rule encoded by the model structure. -/
def finiteVisibilityGaussianInformationModel
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n) :
    FiniteGaussianInformationModel n where
  rayInformation q :=
    D.visibility q •
      ((finiteRayTransverseProjection (D.direction q)).comp
        ((D.precision q).apply.comp
          (finiteRayTransverseProjection (D.direction q))))
  rayScoreCovariance q :=
    D.visibility q •
      ((finiteRayTransverseProjection (D.direction q)).comp
        ((D.precision q).apply.comp
          (finiteRayTransverseProjection (D.direction q))))
  information := finiteVisibilityRayInformation D
  scoreCovariance := finiteVisibilityRayInformation D
  information_selfAdjoint := finiteVisibilityRayInformation_selfAdjoint D
  rayScoreCovariance_eq_information := by
    intro q
    rfl
  information_eq_sum := rfl
  scoreCovariance_eq_sum := rfl

/-- The equation-(48) finite information model has algebraic estimator
covariance equal to its inverse information operator. -/
theorem finiteVisibilityGaussianEstimatorCovariance_eq_inverse
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (x : Vec3) :
    finiteGaussianEstimatorCovariance
      (finiteVisibilityGaussianInformationModel D) hpositive x =
      finiteRayGaussianCovariance
        (finiteVisibilityRayInformation D) hpositive x := by
  simpa [finiteVisibilityGaussianInformationModel] using
    (finiteGaussianEstimatorCovariance_eq_inverse
      (finiteVisibilityGaussianInformationModel D)
      (by simpa [finiteVisibilityGaussianInformationModel] using hpositive)
      x)



/-- The coordinate representation of Vec3 as a Euclidean inner-product
space. This is the canonical L² identification, not a new metric. -/
noncomputable def finiteVec3EuclideanEquiv :
    Vec3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ Vec3).symm

/-- The canonical Euclidean-space identification preserves dot3. -/
theorem finiteVec3EuclideanEquiv_inner (u v : Vec3) :
    inner (finiteVec3EuclideanEquiv u)
      (finiteVec3EuclideanEquiv v) = dot3 u v := by
  simp [finiteVec3EuclideanEquiv, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dot3, Fin.sum_univ_succ]
  <;> ring

/-- Transport a Vec3 endomorphism to the finite-dimensional Euclidean
space on which Mathlib's real self-adjoint spectral theorem applies. -/
def finiteVec3EuclideanOperator (H : Vec3 →ₗ[ℝ] Vec3) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  finiteVec3EuclideanEquiv.toLinearMap.comp
    (H.comp finiteVec3EuclideanEquiv.symm.toLinearMap)

/-- Self-adjointness of the transported operator is exactly the
dot3-self-adjointness assumption on the original Vec3 operator. -/
theorem finiteVec3EuclideanOperator_isSymmetric
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v)) :
    (finiteVec3EuclideanOperator H).IsSymmetric := by
  intro u v
  change inner
      (finiteVec3EuclideanEquiv (H (finiteVec3EuclideanEquiv.symm u))) v =
    inner u
      (finiteVec3EuclideanEquiv (H (finiteVec3EuclideanEquiv.symm v)))
  rw [← finiteVec3EuclideanEquiv.apply_symm_apply v,
    ← finiteVec3EuclideanEquiv.apply_symm_apply u]
  rw [finiteVec3EuclideanEquiv_inner, finiteVec3EuclideanEquiv_inner]
  exact hself _ _

/-- The minimum of the three eigenvalues returned by Mathlib's
orthonormal eigenvector basis. Mathlib 4.19.0 explicitly leaves the
basis ordering unspecified, so the minimum is taken over all three
indices rather than selecting a fixed index. -/
noncomputable def finiteVec3EuclideanEigenvalueMinimum
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) : ℝ :=
  min (min (hT.eigenvalues hn 0) (hT.eigenvalues hn 1))
    (hT.eigenvalues hn 2)

/-- Every eigenvalue in the finite three-element eigenvalue family is
bounded below by its actual minimum. -/
theorem finiteVec3EuclideanEigenvalueMinimum_le
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (i : Fin 3) :
    finiteVec3EuclideanEigenvalueMinimum T hT hn ≤ hT.eigenvalues hn i := by
  fin_cases i <;>
    simp [finiteVec3EuclideanEigenvalueMinimum]

/-- Rayleigh's inequality with the minimum of the complete finite
eigenvalue family; no ordering of Mathlib's chosen eigenbasis is used. -/
theorem finiteVec3EuclideanOperator_rayleigh_lower_bound
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : T.IsSymmetric) (v : EuclideanSpace ℝ (Fin 3)) :
    finiteVec3EuclideanEigenvalueMinimum T hT
      (by norm_num : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) *
        inner v v ≤ inner (T v) v := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    norm_num
  let B := hT.eigenvectorBasis hn
  let c := B.repr v
  have hrepr :
      B.repr (T v) = fun i => hT.eigenvalues hn i * c i := by
    funext i
    exact hT.eigenvectorBasis_apply_self_apply hn v i
  have hreprnorm := B.repr.inner_map_map v v
  have hnorm : inner v v = ∑ i : Fin 3, c i ^ 2 := by
    calc
      inner v v = inner (B.repr v) (B.repr v) := hreprnorm.symm
      _ = ∑ i : Fin 3, c i ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [c, dotProduct, pow_two]
  have hquadratic :
      inner (T v) v =
        ∑ i : Fin 3, hT.eigenvalues hn i * c i ^ 2 := by
    rw [← B.repr.inner_map_map (T v) v, hrepr]
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      pow_two, mul_comm, mul_left_comm, mul_assoc]
  have hmin (i : Fin 3) :
      finiteVec3EuclideanEigenvalueMinimum T hT hn ≤ hT.eigenvalues hn i :=
    finiteVec3EuclideanEigenvalueMinimum_le T hT hn i
  calc
    finiteVec3EuclideanEigenvalueMinimum T hT hn * inner v v =
        finiteVec3EuclideanEigenvalueMinimum T hT hn *
          ∑ i : Fin 3, c i ^ 2 := by rw [hnorm]
    _ ≤ ∑ i : Fin 3, hT.eigenvalues hn i * c i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (s := Finset.univ) fun i hi =>
        mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg (c i))
    _ = inner (T v) v := hquadratic.symm

/-- The least eigenvalue of the transported Vec3 information operator,
defined as the minimum of its three eigenvalues, not as a chosen basis
index. -/
noncomputable def finiteVec3SmallestEigenvalue
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v)) : ℝ :=
  finiteVec3EuclideanEigenvalueMinimum
    (finiteVec3EuclideanOperator H)
    (finiteVec3EuclideanOperator_isSymmetric H hself)
    (by norm_num : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)

/-- The actual minimum eigenvalue is a coercivity constant for the
original dot3 quadratic form. -/
theorem finiteVec3SmallestEigenvalue_coercive
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (e : Vec3) :
    finiteVec3SmallestEigenvalue H hself * normSq3 e ≤
      dot3 (H e) e := by
  have hspec := finiteVec3EuclideanOperator_rayleigh_lower_bound
    (finiteVec3EuclideanOperator H)
    (finiteVec3EuclideanOperator_isSymmetric H hself)
    (finiteVec3EuclideanEquiv e)
  have hspec' :
      finiteVec3EuclideanEigenvalueMinimum
          (finiteVec3EuclideanOperator H)
          (finiteVec3EuclideanOperator_isSymmetric H hself)
          (by norm_num : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) *
        inner (finiteVec3EuclideanEquiv e) (finiteVec3EuclideanEquiv e) ≤
      inner (finiteVec3EuclideanEquiv (H e))
        (finiteVec3EuclideanEquiv e) := by
    simpa [finiteVec3EuclideanOperator] using hspec
  rw [finiteVec3EuclideanEquiv_inner,
    finiteVec3EuclideanEquiv_inner] at hspec'
  simpa [finiteVec3SmallestEigenvalue, normSq3] using hspec'

/-- Positive definiteness makes every eigenvalue positive, hence their
finite minimum is strictly positive. -/
theorem finiteVec3SmallestEigenvalue_pos
    (H : Vec3 →ₗ[ℝ] Vec3)
    (hself : ∀ u v, dot3 (H u) v = dot3 u (H v))
    (hpositive : ∀ e, e ≠ 0 → 0 < dot3 (H e) e) :
    0 < finiteVec3SmallestEigenvalue H hself := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    norm_num
  let E := finiteVec3EuclideanEquiv
  let T := finiteVec3EuclideanOperator H
  let hT := finiteVec3EuclideanOperator_isSymmetric H hself
  let B := hT.eigenvectorBasis hn
  have heigenpos (i : Fin 3) : 0 < hT.eigenvalues hn i := by
    have hB : B i ≠ 0 := B.orthonormal.ne_zero i
    have he : E.symm (B i) ≠ (0 : Vec3) := by
      intro hz
      apply hB
      have hz' := congrArg E hz
      simpa using hz'
    have hpos := hpositive (E.symm (B i)) he
    have hpos' : (0 : ℝ) < inner (T (B i)) (B i) := by
      change (0 : ℝ) <
        inner (E (H (E.symm (B i)))) (E (E.symm (B i)))
      rw [finiteVec3EuclideanEquiv_inner]
      exact hpos
    have heigen :
        T (B i) = (hT.eigenvalues hn i) • B i :=
      hT.apply_eigenvectorBasis hn i
    have hinner :
        inner (T (B i)) (B i) = hT.eigenvalues hn i := by
      calc
        inner (T (B i)) (B i) =
            hT.eigenvalues hn i * inner (B i) (B i) := by
          rw [heigen, real_inner_smul_left]
        _ = hT.eigenvalues hn i := by
          have hunitnorm : ‖B i‖ = 1 := B.orthonormal.1 i
          rw [real_inner_self_eq_norm_sq, hunitnorm]
          norm_num
    rw [hinner] at hpos'
    exact hpos'
  have hleast :
      0 < min (min (hT.eigenvalues hn 0) (hT.eigenvalues hn 1))
        (hT.eigenvalues hn 2) :=
    lt_min (lt_min (heigenpos 0) (heigenpos 1)) (heigenpos 2)
  simpa [finiteVec3SmallestEigenvalue,
    finiteVec3EuclideanEigenvalueMinimum, hT, hn] using hleast

/-- Equation (50), norm form: the least eigenvalue times the
reconstruction error norm is bounded by the norm of the normal-equation
residual. The Euclidean norm is represented as sqrt(normSq3). -/
theorem finiteVisibilityRay_error_bound_norm
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar xhat : Vec3) (epsilon : Fin n → Vec3)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (herror :
      finiteVisibilityRayInformation D xhat -
        finiteVisibilityRayInformation D xstar =
          -finiteVisibilityRayErrorForcing D epsilon) :
    finiteVec3SmallestEigenvalue
        (finiteVisibilityRayInformation D)
        (finiteVisibilityRayInformation_selfAdjoint D) *
      Real.sqrt (normSq3 (xhat - xstar)) ≤
    Real.sqrt (normSq3 (finiteVisibilityRayErrorForcing D epsilon)) := by
  let m := finiteVec3SmallestEigenvalue
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayInformation_selfAdjoint D)
  have hm : 0 < m := by
    exact finiteVec3SmallestEigenvalue_pos
      (finiteVisibilityRayInformation D)
      (finiteVisibilityRayInformation_selfAdjoint D) hpositive
  have hsq :=
    finiteVisibilityRay_error_bound_from_equation51
      D xstar xhat m hm
      (finiteVec3SmallestEigenvalue_coercive
        (finiteVisibilityRayInformation D)
        (finiteVisibilityRayInformation_selfAdjoint D))
      epsilon herror
  have ha : 0 ≤ normSq3 (xhat - xstar) :=
    multiview_normSq3_nonneg _
  have hb : 0 ≤ normSq3 (finiteVisibilityRayErrorForcing D epsilon) :=
    multiview_normSq3_nonneg _
  by_contra hnot
  have hlt :
      Real.sqrt (normSq3 (finiteVisibilityRayErrorForcing D epsilon)) <
        m * Real.sqrt (normSq3 (xhat - xstar)) :=
    lt_of_not_ge hnot
  have hsq' :
      (Real.sqrt (normSq3 (finiteVisibilityRayErrorForcing D epsilon))) ^ 2 <
        (m * Real.sqrt (normSq3 (xhat - xstar))) ^ 2 := by
    nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt]
  rw [Real.sq_sqrt hb, mul_pow, Real.sq_sqrt ha] at hsq'
  nlinarith [hsq, hsq']




/-- Strong-convexity gap for the finite visibility-weighted ray
objective. At any solution of the normal equation, the excess
least-squares objective controls the squared reconstruction error by
the smallest eigenvalue of the information operator.

**Assumptions:** finite family of rays; the existing unit directions,
nonnegative visibility weights, and self-adjoint transverse precision
maps; strict positive definiteness of the resulting information
operator; and a candidate normal-equation solution. This is a finite
three-dimensional quadratic-growth estimate, not a probabilistic
concentration bound. -/
theorem finiteVisibilityRayObjective_strong_convexity_gap
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar x : Vec3)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (hnormal :
      finiteVisibilityRayInformation D xstar =
        finiteVisibilityRayRightHandSide D) :
    0 < finiteVec3SmallestEigenvalue
        (finiteVisibilityRayInformation D)
        (finiteVisibilityRayInformation_selfAdjoint D) ∧
      finiteVec3SmallestEigenvalue
        (finiteVisibilityRayInformation D)
        (finiteVisibilityRayInformation_selfAdjoint D) *
        normSq3 (x - xstar) ≤
          finiteVisibilityRayObjective D x -
            finiteVisibilityRayObjective D xstar := by
  let H := finiteVisibilityRayInformation D
  have hself : ∀ u v, dot3 (H u) v = dot3 u (H v) := by
    intro u v
    exact finiteVisibilityRayInformation_selfAdjoint D u v
  have hminpos :=
    finiteVec3SmallestEigenvalue_pos H hself hpositive
  have hgap :
      finiteVec3SmallestEigenvalue H hself * normSq3 (x - xstar) ≤
        finiteVisibilityRayObjective D x -
          finiteVisibilityRayObjective D xstar := by
    rw [finiteVisibilityRayObjective_difference D xstar x hself hnormal]
    exact finiteVec3SmallestEigenvalue_coercive H hself (x - xstar)
  exact ⟨hminpos, hgap⟩

/-- Divided form of equation (50): the Euclidean reconstruction error
is at most the forcing norm divided by the least information
eigenvalue. -/
theorem finiteVisibilityRay_error_bound_norm_div
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (xstar xhat : Vec3) (epsilon : Fin n → Vec3)
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (herror :
      finiteVisibilityRayInformation D xhat -
        finiteVisibilityRayInformation D xstar =
          -finiteVisibilityRayErrorForcing D epsilon) :
    Real.sqrt (normSq3 (xhat - xstar)) ≤
      Real.sqrt (normSq3 (finiteVisibilityRayErrorForcing D epsilon)) /
        finiteVec3SmallestEigenvalue
          (finiteVisibilityRayInformation D)
          (finiteVisibilityRayInformation_selfAdjoint D) := by
  have hm := finiteVec3SmallestEigenvalue_pos
    (finiteVisibilityRayInformation D)
    (finiteVisibilityRayInformation_selfAdjoint D) hpositive
  have hbound := finiteVisibilityRay_error_bound_norm
    D xstar xhat epsilon hpositive herror
  rw [le_div_iff₀ hm]
  nlinarith [hbound]



/-- Exact equivalence for equation (44): under self-adjointness and
positive definiteness, x globally minimizes the residual objective
if and only if it solves the normal equation Hx=b. -/
theorem finiteMultiviewRayObjective_minimizer_iff_normal_equation
    {n : ℕ} (D : FiniteMultiviewRayData n)
    (hself : ∀ u v,
      dot3 (finiteMultiviewRayInformation D u) v =
        dot3 u (finiteMultiviewRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteMultiviewRayInformation D e) e)
    (x : Vec3) :
    (∀ y, finiteMultiviewRayObjective D x ≤
      finiteMultiviewRayObjective D y) ↔
      finiteMultiviewRayInformation D x =
        finiteMultiviewRayRightHandSide D := by
  constructor
  · intro hmin
    by_contra hnormal
    let xstar := finiteRayGaussianCovariance
      (finiteMultiviewRayInformation D) hpositive
      (finiteMultiviewRayRightHandSide D)
    have hstar :
        finiteMultiviewRayInformation D xstar =
          finiteMultiviewRayRightHandSide D :=
      finiteRayGaussianCovariance_right_inverse
        (finiteMultiviewRayInformation D) hpositive
        (finiteMultiviewRayRightHandSide D)
    have hne : x ≠ xstar := by
      intro heq
      exact hnormal (by
        rw [heq]
        exact hstar)
    have hstrict :=
      finiteMultiviewRayObjective_strict_minimum
        D xstar hself hpositive hstar x hne
    have hle := hmin xstar
    linarith
  · intro hnormal y
    by_cases hy : y = x
    · simp [hy]
    · exact (finiteMultiviewRayObjective_strict_minimum
        D x hself hpositive hnormal y hy).le

/-- Exact equivalence for equation (47): under self-adjointness and
positive definiteness of H_occ, global minimizers of the
visibility-weighted residual objective are exactly the solutions of
H_occ x=b_occ. -/
theorem finiteVisibilityRayObjective_minimizer_iff_normal_equation
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hpositive : ∀ e, e ≠ 0 →
      0 < dot3 (finiteVisibilityRayInformation D e) e)
    (x : Vec3) :
    (∀ y, finiteVisibilityRayObjective D x ≤
      finiteVisibilityRayObjective D y) ↔
      finiteVisibilityRayInformation D x =
        finiteVisibilityRayRightHandSide D := by
  constructor
  · intro hmin
    by_contra hnormal
    let xstar := finiteRayGaussianCovariance
      (finiteVisibilityRayInformation D) hpositive
      (finiteVisibilityRayRightHandSide D)
    have hstar :
        finiteVisibilityRayInformation D xstar =
          finiteVisibilityRayRightHandSide D :=
      finiteRayGaussianCovariance_right_inverse
        (finiteVisibilityRayInformation D) hpositive
        (finiteVisibilityRayRightHandSide D)
    have hne : x ≠ xstar := by
      intro heq
      exact hnormal (by
        rw [heq]
        exact hstar)
    have hstrict :=
      finiteVisibilityRayObjective_strict_minimum
        D xstar hself hpositive hstar x hne
    have hle := hmin xstar
    linarith
  · intro hnormal y
    by_cases hy : y = x
    · simp [hy]
    · exact (finiteVisibilityRayObjective_strict_minimum
        D x hself hpositive hnormal y hy).le


/-- Exact second-order increment formula for the finite
visibility-weighted ray objective (47). It identifies the linear
response in any displacement direction with the residual of the
normal equation, while the quadratic term is the information energy
of that displacement.

**Assumptions:** finite ray index type; the existing unit directions,
visibility weights, and self-adjoint transverse precision maps
encoded in `FiniteVisibilityWeightedRayData`; and self-adjointness
of the assembled information operator. No positive-definiteness,
coverage, or nonzero-visibility lower bound is required. This is an
exact finite-dimensional identity. -/
theorem finiteVisibilityRayObjective_increment_exact
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x v : Vec3) (t : ℝ)
    (hself : ∀ u w,
      dot3 (finiteVisibilityRayInformation D u) w =
        dot3 u (finiteVisibilityRayInformation D w)) :
    finiteVisibilityRayObjective D (x + t • v) -
        finiteVisibilityRayObjective D x =
      2 * t *
          dot3
            (finiteVisibilityRayInformation D x -
              finiteVisibilityRayRightHandSide D) v +
        t ^ 2 *
          dot3 (finiteVisibilityRayInformation D v) v := by
  have hsmulRight (a : ℝ) (u w : Vec3) :
      dot3 u (a • w) = a * dot3 u w := by
    rw [multiview_dot3_comm, finiteMultiview_dot3_smul_left,
      multiview_dot3_comm]
  rw [finiteVisibilityRayObjective_eq_normalObjective_add_constant
      D (x + t • v),
    finiteVisibilityRayObjective_eq_normalObjective_add_constant D x]
  simp only [finiteVisibilityRayNormalObjective,
    finiteMultiviewObjective]
  have hmap :
      finiteVisibilityRayInformation D (x + t • v) =
        finiteVisibilityRayInformation D x +
          t • finiteVisibilityRayInformation D v := by
    simp
  have hcross :
      dot3 (finiteVisibilityRayInformation D v) x =
        dot3 (finiteVisibilityRayInformation D x) v := by
    calc
      dot3 (finiteVisibilityRayInformation D v) x =
          dot3 v (finiteVisibilityRayInformation D x) :=
        hself v x
      _ = dot3 (finiteVisibilityRayInformation D x) v :=
        multiview_dot3_comm _ _
  rw [hmap]
  simp only [multiview_dot3_add_left, multiview_dot3_add_right,
    finiteMultiview_dot3_smul_left, hsmulRight, hcross,
    multiview_dot3_sub_left]
  ring


/-- Exact centered second-difference identity for the finite
visibility-weighted ray objective. The first-order terms cancel between
opposite displacements, leaving precisely twice the information energy.
Only self-adjointness is assumed; positive definiteness and coverage
are not needed. -/
theorem finiteVisibilityRayObjective_centered_second_difference
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x v : Vec3)
    (hself : ∀ u w,
      dot3 (finiteVisibilityRayInformation D u) w =
        dot3 u (finiteVisibilityRayInformation D w)) :
    finiteVisibilityRayObjective D (x + v) +
        finiteVisibilityRayObjective D (x - v) -
          2 * finiteVisibilityRayObjective D x =
      2 * dot3 (finiteVisibilityRayInformation D v) v := by
  have hplus :=
    finiteVisibilityRayObjective_increment_exact D x v 1 hself
  have hminus :=
    finiteVisibilityRayObjective_increment_exact D x v (-1) hself
  have hminus' :
      finiteVisibilityRayObjective D (x - v) -
          finiteVisibilityRayObjective D x =
        -(2 * dot3
            (finiteVisibilityRayInformation D x -
              finiteVisibilityRayRightHandSide D) v) +
          dot3 (finiteVisibilityRayInformation D v) v := by
    simpa [mul_assoc] using hminus
  have hplus' :
      finiteVisibilityRayObjective D (x + v) -
          finiteVisibilityRayObjective D x =
        2 * dot3
            (finiteVisibilityRayInformation D x -
              finiteVisibilityRayRightHandSide D) v +
          dot3 (finiteVisibilityRayInformation D v) v := by
    simpa using hplus
  linarith

/-- Scaled centered second-difference identity for the finite
visibility-weighted ray objective. For every real displacement scale
t, the odd first-order terms cancel and the remaining curvature is
2 t² times the information energy. This generalizes the unit-scale
centered identity without assuming positive definiteness or coverage. -/
theorem finiteVisibilityRayObjective_scaled_centered_second_difference
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x v : Vec3) (t : ℝ)
    (hself : ∀ u w,
      dot3 (finiteVisibilityRayInformation D u) w =
        dot3 u (finiteVisibilityRayInformation D w)) :
    finiteVisibilityRayObjective D (x + t • v) +
        finiteVisibilityRayObjective D (x - t • v) -
          2 * finiteVisibilityRayObjective D x =
      2 * t ^ 2 * dot3 (finiteVisibilityRayInformation D v) v := by
  have hplus :=
    finiteVisibilityRayObjective_increment_exact D x v t hself
  have hminus :=
    finiteVisibilityRayObjective_increment_exact D x v (-t) hself
  have hminus' :
      finiteVisibilityRayObjective D (x - t • v) -
          finiteVisibilityRayObjective D x =
        -(2 * t *
            dot3
              (finiteVisibilityRayInformation D x -
                finiteVisibilityRayRightHandSide D) v) +
          t ^ 2 *
            dot3 (finiteVisibilityRayInformation D v) v := by
    simpa [sub_eq_add_neg, neg_smul, mul_assoc, neg_sq] using hminus
  have hplus' :
      finiteVisibilityRayObjective D (x + t • v) -
          finiteVisibilityRayObjective D x =
        2 * t *
            dot3
              (finiteVisibilityRayInformation D x -
                finiteVisibilityRayRightHandSide D) v +
          t ^ 2 *
            dot3 (finiteVisibilityRayInformation D v) v := by
    simpa using hplus
  nlinarith [hplus', hminus']


/-- Mixed finite second-difference identity for the finite
visibility-weighted ray objective. The mixed increment in two
independent displacement directions is exactly the bilinear
information pairing. This is the polarization-level cross-curvature
identity, not merely a one-directional convexity bound.

**Assumptions:** finite visibility-weighted ray data and
self-adjointness of the assembled information operator. The
displacements are arbitrary; no positive definiteness, coverage,
or nonzero-displacement assumption is required. -/
theorem finiteVisibilityRayObjective_mixed_second_difference
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x u v : Vec3)
    (hself : ∀ a b,
      dot3 (finiteVisibilityRayInformation D a) b =
        dot3 a (finiteVisibilityRayInformation D b)) :
    finiteVisibilityRayObjective D (x + u + v) -
        finiteVisibilityRayObjective D (x + u) -
          finiteVisibilityRayObjective D (x + v) +
            finiteVisibilityRayObjective D x =
      2 * dot3 (finiteVisibilityRayInformation D u) v := by
  have hshift :=
    finiteVisibilityRayObjective_increment_exact D (x + u) v 1 hself
  have hbase :=
    finiteVisibilityRayObjective_increment_exact D x v 1 hself
  have hshift' :
      finiteVisibilityRayObjective D (x + u + v) -
          finiteVisibilityRayObjective D (x + u) =
        2 * dot3
            (finiteVisibilityRayInformation D (x + u) -
              finiteVisibilityRayRightHandSide D) v +
          dot3 (finiteVisibilityRayInformation D v) v := by
    simpa [add_assoc] using hshift
  have hbase' :
      finiteVisibilityRayObjective D (x + v) -
          finiteVisibilityRayObjective D x =
        2 * dot3
            (finiteVisibilityRayInformation D x -
              finiteVisibilityRayRightHandSide D) v +
          dot3 (finiteVisibilityRayInformation D v) v := by
    simpa using hbase
  have hcross :
      dot3
          (finiteVisibilityRayInformation D (x + u) -
            finiteVisibilityRayRightHandSide D) v -
        dot3
          (finiteVisibilityRayInformation D x -
            finiteVisibilityRayRightHandSide D) v =
        dot3 (finiteVisibilityRayInformation D u) v := by
    rw [map_add, multiview_dot3_sub_left, multiview_dot3_add_left,
      multiview_dot3_sub_left]
    ring
  linarith [hshift', hbase', hcross]


/-- Independently scaled mixed finite-difference identity for the
finite visibility-weighted ray objective. Scaling the two displacement
directions by arbitrary real parameters scales the cross-curvature by
their product. This records the full bilinear parameter dependence,
not only the unit-displacement case.

**Assumptions:** finite visibility-weighted ray data, arbitrary
base point and displacement vectors, arbitrary real scales, and
self-adjointness of the assembled information operator. No positive
definiteness, coverage, nonzero scale, or nonzero displacement is
required. -/
theorem finiteVisibilityRayObjective_independentlyScaled_mixed_second_difference
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x u v : Vec3) (s t : ℝ)
    (hself : ∀ a b,
      dot3 (finiteVisibilityRayInformation D a) b =
        dot3 a (finiteVisibilityRayInformation D b)) :
    finiteVisibilityRayObjective D (x + s • u + t • v) -
        finiteVisibilityRayObjective D (x + s • u) -
          finiteVisibilityRayObjective D (x + t • v) +
            finiteVisibilityRayObjective D x =
      2 * (s * t) * dot3 (finiteVisibilityRayInformation D u) v := by
  have h :=
    finiteVisibilityRayObjective_mixed_second_difference
      D x (s • u) (t • v) hself
  have hsmul_right : ∀ (a : Vec3) (c : ℝ) (b : Vec3),
      dot3 a (c • b) = c * dot3 a b := by
    intro a c b
    rw [multiview_dot3_comm, finiteMultiview_dot3_smul_left,
      multiview_dot3_comm]
  simpa [map_smul, finiteMultiview_dot3_smul_left,
    hsmul_right, mul_assoc, mul_left_comm, mul_comm] using h


/-- Without transverse coverage or positive definiteness, global
minimizers of the finite visibility-weighted residual objective are
still exactly the solutions of the normal equation. The forward
direction uses nonnegativity of the information quadratic and the
exact objective increment at an arbitrary real displacement scale;
the reverse direction is the coverage-free global-minimum theorem.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n` and
self-adjointness of the assembled information operator. The data
structure supplies nonnegative visibility weights and positive
transverse precision. No coverage, global positive-definiteness,
invertibility, or uniqueness assumption is imposed. -/
theorem finiteVisibilityRayObjective_minimizer_iff_normal_equation_without_coverage
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v)) :
    (∀ y, finiteVisibilityRayObjective D x ≤
      finiteVisibilityRayObjective D y) ↔
      finiteVisibilityRayInformation D x =
        finiteVisibilityRayRightHandSide D := by
  constructor
  · intro hmin
    have hstationary : ∀ v,
        dot3
          (finiteVisibilityRayInformation D x -
            finiteVisibilityRayRightHandSide D) v = 0 := by
      intro v
      let g := dot3
        (finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) v
      let q := dot3 (finiteVisibilityRayInformation D v) v
      have hq : 0 ≤ q := by
        simpa [q] using
          finiteVisibilityRayInformation_quadratic_nonneg D v
      let t : ℝ := -g / (q + 1)
      have hden : 0 < q + 1 := by linarith
      have hinc :=
        finiteVisibilityRayObjective_increment_exact D x v t hself
      have hmin' := hmin (x + t • v)
      have hineq :
          0 ≤ 2 * t *
              dot3
                (finiteVisibilityRayInformation D x -
                  finiteVisibilityRayRightHandSide D) v +
            t ^ 2 * dot3 (finiteVisibilityRayInformation D v) v := by
        linarith [hinc, hmin']
      have hineq' :
          0 ≤ 2 * ((-g) / (q + 1)) * g +
            ((-g) / (q + 1)) ^ 2 * q := by
        simpa [g, q, t] using hineq
      have hmul := mul_nonneg hineq' (sq_nonneg (q + 1))
      have hcancel :
          (2 * ((-g) / (q + 1)) * g +
              ((-g) / (q + 1)) ^ 2 * q) * (q + 1) ^ 2 =
            -g ^ 2 * (q + 2) := by
        field_simp [ne_of_gt hden]
        <;> ring
      rw [hcancel] at hmul
      have hg : g = 0 := by
        by_contra hne
        have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hne
        have hq2 : 0 < q + 2 := by linarith
        have hprod : 0 < g ^ 2 * (q + 2) := mul_pos hg2 hq2
        nlinarith
      simpa [g] using hg
    have hzz := hstationary
      (finiteVisibilityRayInformation D x -
        finiteVisibilityRayRightHandSide D)
    have h0 :
        (finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 0 = 0 := by
      have hzz' := hzz
      simp only [dot3, Pi.sub_apply] at hzz'
      simp only [Pi.sub_apply]
      nlinarith [
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 1),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 0),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 2)]
    have h1 :
        (finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 1 = 0 := by
      have hzz' := hzz
      simp only [dot3, Pi.sub_apply] at hzz'
      simp only [Pi.sub_apply]
      nlinarith [
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 2),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 0),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 1)]
    have h2 :
        (finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 2 = 0 := by
      have hzz' := hzz
      simp only [dot3, Pi.sub_apply] at hzz'
      simp only [Pi.sub_apply]
      nlinarith [
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 0),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 1),
        sq_nonneg ((finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D) 2)]
    have hz :
        finiteVisibilityRayInformation D x -
          finiteVisibilityRayRightHandSide D = 0 := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    exact sub_eq_zero.mp hz
  · intro hnormal y
    exact finiteVisibilityRayObjective_global_minimum_without_coverage
      D x hself hnormal y

/-- Complete affine description of all minimizers of the finite
visibility-weighted ray objective. Once one normal-equation solution
exists, every global minimizer is obtained by adding an element of the
kernel of the visibility-weighted information operator, and every such
kernel displacement preserves global minimality.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`,
self-adjointness of the assembled information operator, and one
reference solution of the normal equation. No transverse coverage,
positive definiteness, invertibility, or uniqueness is assumed. The
kernel records precisely the directions invisible to the assembled
finite information operator. -/
theorem finiteVisibilityRayObjective_minimizers_eq_affine_information_kernel
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x₀ : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hbase :
      finiteVisibilityRayInformation D x₀ =
        finiteVisibilityRayRightHandSide D) :
    ∀ x, (∀ y, finiteVisibilityRayObjective D x ≤
      finiteVisibilityRayObjective D y) ↔
      x - x₀ ∈ LinearMap.ker (finiteVisibilityRayInformation D) := by
  intro x
  have hmin :=
    finiteVisibilityRayObjective_minimizer_iff_normal_equation_without_coverage
      D x hself
  constructor
  · intro hglobal
    have hnormal := hmin.mp hglobal
    change finiteVisibilityRayInformation D (x - x₀) = 0
    rw [map_sub, hnormal, hbase]
    simp
  · intro hkernel
    change finiteVisibilityRayInformation D (x - x₀) = 0 at hkernel
    have hdiff :
        finiteVisibilityRayInformation D x -
          finiteVisibilityRayInformation D x₀ = 0 := by
      simpa only [map_sub] using hkernel
    have hnormal :
        finiteVisibilityRayInformation D x =
          finiteVisibilityRayRightHandSide D := by
      rw [sub_eq_zero.mp hdiff, hbase]
    exact hmin.mpr hnormal



/-- Uniqueness of the finite visibility-weighted residual minimizer is
equivalent to triviality of the assembled information operator's
kernel, provided a normal-equation solution exists. Together with the
affine-kernel description above, this gives an exact algebraic
criterion for whether the finite views determine a unique point.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`,
self-adjointness of the information operator, and an explicit
reference solution of the normal equation. No coverage or
positive-definiteness assumption is built into the statement;
uniqueness is characterized directly by the absence of invisible
kernel directions. -/
theorem finiteVisibilityRayObjective_unique_iff_information_kernel_trivial
    {n : ℕ} (D : FiniteVisibilityWeightedRayData n)
    (x₀ : Vec3)
    (hself : ∀ u v,
      dot3 (finiteVisibilityRayInformation D u) v =
        dot3 u (finiteVisibilityRayInformation D v))
    (hbase :
      finiteVisibilityRayInformation D x₀ =
        finiteVisibilityRayRightHandSide D) :
    (∃! x, ∀ y, finiteVisibilityRayObjective D x ≤
      finiteVisibilityRayObjective D y) ↔
      LinearMap.ker (finiteVisibilityRayInformation D) = ⊥ := by
  constructor
  · intro hunique
    rcases hunique with ⟨xstar, hstar, huniq⟩
    apply le_antisymm
    · intro v hv
      have hmin0 :
          ∀ y, finiteVisibilityRayObjective D x₀ ≤
            finiteVisibilityRayObjective D y :=
        finiteVisibilityRayObjective_global_minimum_without_coverage
          D x₀ hself hbase
      have hshift :
          (x₀ + v) - x₀ ∈
            LinearMap.ker (finiteVisibilityRayInformation D) := by
        change finiteVisibilityRayInformation D ((x₀ + v) - x₀) = 0
        rw [map_sub, map_add, hbase, hv]
        simp
      have hshiftmin :=
        (finiteVisibilityRayObjective_minimizers_eq_affine_information_kernel
          D x₀ hself hbase (x₀ + v)).mpr hshift
      have heq0 := huniq x₀ hmin0
      have heqv := huniq (x₀ + v) hshiftmin
      have hvEq : x₀ + v = x₀ := heqv.trans heq0.symm
      have hvzero : v = 0 := by
        apply add_left_cancel (a := x₀)
        simpa using hvEq
      exact hvzero
    · exact bot_le
  · intro hker
    refine ⟨x₀,
      finiteVisibilityRayObjective_global_minimum_without_coverage
        D x₀ hself hbase, ?_⟩
    intro y hy
    have hyker :=
      (finiteVisibilityRayObjective_minimizers_eq_affine_information_kernel
        D x₀ hself hbase y).mp hy
    have hzero : y - x₀ = 0 := by
      simpa [hker] using hyker
    exact sub_eq_zero.mp hzero



end

end CRPCRD.Omnidirectional
