import Mathlib

/-!
# Finite-dimensional curvature-energy estimate

A finite inner-product-space analogue of Proposition 22.22 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The result isolates the algebraic energy estimate used by the paper:
if the codifferential is adjoint to the curvature map, then the
instantaneous curvature-energy pairing for
A_dot = -η codifferentialF + coupling C is
-η ‖codifferentialF‖² + coupling ⟪codifferentialF,C⟫, and Young's inequality gives the dissipation/source
bound.

This is an abstract finite inner-product-space identity. It does not
construct differential forms, a Hodge star, an exterior derivative,
a codifferential on a manifold, or solutions of the coupled PDE.
-/

namespace CRPCRD

/-- A curvature map and its adjoint codifferential on real inner
product spaces. -/
structure FiniteCurvatureAdjunction
    (A F : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  d : A →ₗ[ℝ] F
  codifferential : F →ₗ[ℝ] A
  adjoint : ∀ a : A, ∀ f : F,
    (inner (d a) f : ℝ) = (inner a (codifferential f) : ℝ)

/-- The connection velocity in the finite curvature-feedback model. -/
def finiteConnectionVelocity
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (curvature : F) (source : A) : A :=
  -η • D.codifferential curvature + coupling • source

/-- The curvature-energy pairing equals the damping term plus
the source term. This is the finite algebraic counterpart of
the equality in Proposition 22.22. -/
theorem finiteCurvatureEnergyPairing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (curvature : F) (source : A) :
    (inner curvature (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) =
      -η * ‖D.codifferential curvature‖ ^ 2 +
        coupling * (inner (D.codifferential curvature) source : ℝ) := by
  calc
    (inner curvature
      (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) =
        inner (D.d (finiteConnectionVelocity D η coupling curvature source))
          curvature := real_inner_comm _ _
    _ = inner (finiteConnectionVelocity D η coupling curvature source)
          (D.codifferential curvature) := D.adjoint _ _
    _ = -η * ‖D.codifferential curvature‖ ^ 2 +
          coupling * (inner (D.codifferential curvature) source : ℝ) := by
        simp [finiteConnectionVelocity, inner_add_left, inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm, mul_comm, star_trivial]

/-- Young's inequality bounds the source contribution in the
finite curvature-energy estimate. -/
theorem finiteCurvatureEnergyPairing_le
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (hη : 0 < η) (curvature : F) (source : A) :
    (inner curvature (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) ≤
      -(η / 2) * ‖D.codifferential curvature‖ ^ 2 +
        (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
  rw [finiteCurvatureEnergyPairing]
  have hinner := abs_real_inner_le_norm (D.codifferential curvature) source
  have habs : |coupling * (inner (D.codifferential curvature) source : ℝ)| ≤
      |coupling| * (‖D.codifferential curvature‖ * ‖source‖) := by
    calc
      |coupling * (inner (D.codifferential curvature) source : ℝ)| =
          |coupling| * |(inner (D.codifferential curvature) source : ℝ)| := abs_mul _ _
      _ ≤ |coupling| * (‖D.codifferential curvature‖ * ‖source‖) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg coupling)
  have hyoung :
      |coupling| * (‖D.codifferential curvature‖ * ‖source‖) ≤
        (η / 2) * ‖D.codifferential curvature‖ ^ 2 +
          (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
    have hsq := sq_nonneg
      (|coupling| * ‖source‖ -
        η * ‖D.codifferential curvature‖)
    have hmul :
        2 * η *
          (|coupling| * ‖D.codifferential curvature‖ * ‖source‖) ≤
          η ^ 2 * ‖D.codifferential curvature‖ ^ 2 +
            coupling ^ 2 * ‖source‖ ^ 2 := by
      nlinarith [hsq, sq_abs coupling]
    calc
      |coupling| * (‖D.codifferential curvature‖ * ‖source‖) =
          (2 * η *
            (|coupling| * ‖D.codifferential curvature‖ * ‖source‖)) /
              (2 * η) := by
          field_simp [ne_of_gt hη]
          ring
      _ ≤ (η ^ 2 * ‖D.codifferential curvature‖ ^ 2 +
            coupling ^ 2 * ‖source‖ ^ 2) / (2 * η) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = (η / 2) * ‖D.codifferential curvature‖ ^ 2 +
            (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
          field_simp [ne_of_gt hη]
          ring
  have hterm :
      coupling * (inner (D.codifferential curvature) source : ℝ) ≤
        |coupling| * (‖D.codifferential curvature‖ * ‖source‖) :=
    le_trans (le_abs_self _) habs
  calc
    -η * ‖D.codifferential curvature‖ ^ 2 +
        coupling * (inner (D.codifferential curvature) source : ℝ) ≤
      -η * ‖D.codifferential curvature‖ ^ 2 +
        |coupling| * (‖D.codifferential curvature‖ * ‖source‖) :=
          add_le_add_left hterm _
    _ ≤ -(η / 2) * ‖D.codifferential curvature‖ ^ 2 +
        (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
          nlinarith [hyoung]


/-- Exact one-step energy increment for an explicit finite curvature
update. The time step is a real scalar; no differential equation or
limit is assumed. -/
theorem finiteCurvatureEnergy_explicitEuler_increment
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℝ) (curvature : F) (source : A) :
    (inner
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source))
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source)) : ℝ) =
      (inner curvature curvature : ℝ) +
        2 * τ * (inner curvature
          (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) +
        τ ^ 2 * (inner
          (D.d (finiteConnectionVelocity D η coupling curvature source))
          (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) := by
  simp [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm]
  <;> ring


/-- Exact forced explicit-Euler curvature-energy balance with the
adjoint damping and source terms made explicit. This separates the
linear dissipation, source correlation, and discrete quadratic
correction without replacing any of them by an estimate.

**Assumptions:** real inner-product spaces, a curvature map with its
specified adjoint codifferential, arbitrary real step/damping/source
coupling, and arbitrary curvature and source vectors. No positivity,
small-step, or orthogonality condition is required. -/
theorem finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℝ) (curvature : F) (source : A) :
    ‖curvature + τ •
        D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 =
      ‖curvature‖ ^ 2 +
        2 * τ *
          (-η * ‖D.codifferential curvature‖ ^ 2 +
            coupling * (inner (D.codifferential curvature) source : ℝ)) +
        τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    finiteCurvatureEnergy_explicitEuler_increment,
    finiteCurvatureEnergyPairing]
  rw [real_inner_self_eq_norm_sq]
  rw [real_inner_self_eq_norm_sq]

/-- Exact necessary-and-sufficient criterion for one-step
nonincrease of the finite explicit-Euler curvature energy. The
criterion retains the signed source correlation and the full
quadratic update correction, so it applies without a positivity,
small-step, or source-orthogonality assumption.

**Assumptions:** real inner-product spaces, the specified curvature
map/codifferential adjunction, arbitrary real step, damping and
source-coupling parameters, and arbitrary curvature/source vectors. -/
theorem finiteCurvatureEnergy_explicitEuler_nonincreasing_iff_exact_balance_condition
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℝ) (curvature : F) (source : A) :
    ‖curvature + τ •
        D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
      ‖curvature‖ ^ 2 ↔
      2 * τ *
          (-η * ‖D.codifferential curvature‖ ^ 2 +
            coupling * (inner (D.codifferential curvature) source : ℝ)) +
        τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
        0 := by
  rw [finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance]
  constructor <;> intro h <;> linarith


/-- Finite explicit-Euler curvature-energy estimate. Under positive
damping and a nonnegative step, the instantaneous source/dissipation
bound controls the linear energy increment; the final quadratic term
is the exact discrete-step correction. -/
theorem finiteCurvatureEnergy_explicitEuler_le
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℝ) (hτ : 0 ≤ τ) (hη : 0 < η)
    (curvature : F) (source : A) :
    (inner
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source))
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source)) : ℝ) ≤
      (inner curvature curvature : ℝ) +
        τ * (-η * ‖D.codifferential curvature‖ ^ 2 +
          (coupling ^ 2 / η) * ‖source‖ ^ 2) +
        τ ^ 2 * (inner
          (D.d (finiteConnectionVelocity D η coupling curvature source))
          (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) := by
  rw [finiteCurvatureEnergy_explicitEuler_increment]
  have hpair := finiteCurvatureEnergyPairing_le
    D η coupling hη curvature source
  have hscaled := mul_le_mul_of_nonneg_left hpair
    (show 0 ≤ 2 * τ by positivity)
  have hRHS : 2 * τ * (-(η / 2) * ‖D.codifferential curvature‖ ^ 2 + coupling ^ 2 / (2 * η) * ‖source‖ ^ 2)
      = τ * (-η * ‖D.codifferential curvature‖ ^ 2 + (coupling ^ 2 / η) * ‖source‖ ^ 2) := by
    field_simp
    ring
  rw [hRHS] at hscaled
  linarith


/-- Sufficient finite-step condition for nonincrease of curvature
energy under the explicit-Euler update. The hypothesis explicitly
requires the damping margin to dominate the source contribution and
the quadratic time-step correction. This is a discrete one-step
statement, not a continuum dissipation theorem. -/
theorem finiteCurvatureEnergy_explicitEuler_nonincreasing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℝ) (hτ : 0 ≤ τ) (hη : 0 < η)
    (curvature : F) (source : A)
    (hstep :
      τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
        τ * (η * ‖D.codifferential curvature‖ ^ 2 -
          (coupling ^ 2 / η) * ‖source‖ ^ 2)) :
    (inner
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source))
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source)) : ℝ) ≤
      (inner curvature curvature : ℝ) := by
  have hbound := finiteCurvatureEnergy_explicitEuler_le
    D τ η coupling hτ hη curvature source
  have hnorm :
      (inner
        (D.d (finiteConnectionVelocity D η coupling curvature source))
        (D.d (finiteConnectionVelocity D η coupling curvature source)) : ℝ) =
        ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 := by
    exact real_inner_self_eq_norm_sq _
  rw [hnorm] at hbound
  nlinarith [hstep]


/-- A directly checkable finite CFL-style sufficient condition for
explicit-Euler curvature-energy decay. If the update velocity is
bounded by V and the step satisfies τ V² ≤ the available damping
margin, then the energy is nonincreasing. The velocity bound is an
explicit hypothesis; this theorem does not estimate it from the
operator data. -/
theorem finiteCurvatureEnergy_explicitEuler_nonincreasing_of_velocity_bound
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling V : ℝ) (hτ : 0 ≤ τ) (hη : 0 < η)
    (hV : 0 ≤ V)
    (curvature : F) (source : A)
    (hvelocity :
      ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ≤ V)
    (hCFL :
      τ * V ^ 2 ≤
        η * ‖D.codifferential curvature‖ ^ 2 -
          (coupling ^ 2 / η) * ‖source‖ ^ 2) :
    (inner
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source))
      (curvature + τ • D.d
        (finiteConnectionVelocity D η coupling curvature source)) : ℝ) ≤
      (inner curvature curvature : ℝ) := by
  apply finiteCurvatureEnergy_explicitEuler_nonincreasing
    D τ η coupling hτ hη curvature source
  have hnorm : 0 ≤
      ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ := norm_nonneg _
  have hsq :
      ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
        V ^ 2 := by
    nlinarith [hvelocity]
  have hscaled := mul_le_mul_of_nonneg_left hsq hτ
  nlinarith [hCFL]


/-- Quantitative one-step curvature-energy dissipation under a
finite spectral-gap bound for the codifferential. The source is zero.
The gap constant μ controls the curvature norm through the
codifferential, while the explicit step condition controls the exact
quadratic Euler correction. The conclusion retains a positive
dissipation term rather than merely asserting nonincrease.

**Assumptions:** finite or abstract real inner-product spaces as
encoded by the existing adjunction structure; positive damping η,
nonnegative step τ, positive gap μ and dissipation margin ν;
the pointwise gap μ * ‖curvature‖ ≤ ‖codifferential curvature‖;
and the explicit step bound
τ² * ‖d(velocity)‖² ≤ τ * (η μ² - ν) * ‖curvature‖².
No continuum evolution or PDE solution is assumed. -/
theorem finiteCurvatureEnergy_explicitEuler_quantitative_dissipation
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling μ ν : ℝ)
    (hτ : 0 ≤ τ) (hη : 0 < η)
    (hμ : 0 < μ) (hν : 0 < ν)
    (curvature : F)
    (hgap :
      μ * ‖curvature‖ ≤ ‖D.codifferential curvature‖)
    (hstep :
      τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling curvature 0)‖ ^ 2 ≤
        τ * (η * μ ^ 2 - ν) * ‖curvature‖ ^ 2) :
    ‖curvature + τ •
        D.d (finiteConnectionVelocity D η coupling curvature 0)‖ ^ 2 +
      τ * ν * ‖curvature‖ ^ 2 ≤
        ‖curvature‖ ^ 2 := by
  have henergy := finiteCurvatureEnergy_explicitEuler_le
    D τ η coupling hτ hη curvature (0 : A)
  have henergy' :
      ‖curvature + τ •
          D.d (finiteConnectionVelocity D η coupling curvature 0)‖ ^ 2 ≤
        ‖curvature‖ ^ 2 +
          τ * (-η * ‖D.codifferential curvature‖ ^ 2) +
          τ ^ 2 *
            ‖D.d (finiteConnectionVelocity D η coupling curvature 0)‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using henergy
  have hgapSq :
      μ ^ 2 * ‖curvature‖ ^ 2 ≤
        ‖D.codifferential curvature‖ ^ 2 := by
    have h1 : 0 ≤ μ * ‖curvature‖ :=
      mul_nonneg (le_of_lt hμ) (norm_nonneg curvature)
    have h2 := mul_le_mul hgap hgap h1 (norm_nonneg _)
    nlinarith [h2]
  have hgapScaled := mul_le_mul_of_nonneg_left hgapSq
    (show 0 ≤ τ * η by positivity)
  nlinarith [henergy', hgapScaled, hstep]


/-- Quantitative one-step curvature-energy dissipation with a
nonzero external source. A spectral gap for the codifferential and an
explicit bound on the quadratic Euler correction retain a positive
dissipation margin; the source enters through an explicit quadratic
input term.

**Assumptions:** real inner-product spaces with the existing
curvature/codifferential adjunction; positive damping \u03b7, nonnegative
step \u03c4, positive gap \u03bc and margin \u03bd; the gap inequality
\u03bc * \u2016curvature\u2016 \u2264 \u2016codifferential curvature\u2016; arbitrary
source; and the explicit step bound
\u03c4\u00b2 * \u2016d(velocity)\u2016\u00b2 \u2264
\u03c4 * (\u03b7\u03bc\u00b2 - \u03bd) * \u2016curvature\u2016\u00b2.
This is a finite/algebraic one-step estimate, not a continuum
evolution or PDE theorem. -/
theorem finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling μ ν : ℝ)
    (hτ : 0 ≤ τ) (hη : 0 < η)
    (hμ : 0 < μ) (hν : 0 < ν)
    (curvature : F) (source : A)
    (hgap :
      μ * ‖curvature‖ ≤ ‖D.codifferential curvature‖)
    (hstep :
      τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
        τ * (η * μ ^ 2 - ν) * ‖curvature‖ ^ 2) :
    ‖curvature + τ •
        D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 +
      τ * ν * ‖curvature‖ ^ 2 ≤
        ‖curvature‖ ^ 2 +
          τ * (coupling ^ 2 / η) * ‖source‖ ^ 2 := by
  have henergy := finiteCurvatureEnergy_explicitEuler_le
    D τ η coupling hτ hη curvature source
  have henergy' :
      ‖curvature + τ •
          D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 ≤
        ‖curvature‖ ^ 2 +
          τ * (-η * ‖D.codifferential curvature‖ ^ 2 +
            (coupling ^ 2 / η) * ‖source‖ ^ 2) +
          τ ^ 2 *
            ‖D.d (finiteConnectionVelocity D η coupling curvature source)‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using henergy
  have hgapSq :
      μ ^ 2 * ‖curvature‖ ^ 2 ≤
        ‖D.codifferential curvature‖ ^ 2 := by
    have h1 : 0 ≤ μ * ‖curvature‖ :=
      mul_nonneg (le_of_lt hμ) (norm_nonneg curvature)
    have h2 := mul_le_mul hgap hgap h1 (norm_nonneg _)
    nlinarith [h2]
  have hgapScaled := mul_le_mul_of_nonneg_left hgapSq
    (show 0 ≤ τ * η by positivity)
  nlinarith [henergy', hgapScaled, hstep]


/-- Finite-horizon accumulation of the forced explicit-Euler
curvature-energy estimate. The one-step spectral-gap and quadratic
correction hypotheses are imposed at every step; summing them gives
a bound on the terminal curvature energy plus the accumulated
dissipation, with the accumulated source input on the right.

**Assumptions:** the existing real curvature/codifferential
adjunction; positive damping, gap, and dissipation margin; a
nonnegative fixed step size; a sequence of curvature states and
external sources satisfying the explicit-Euler recurrence; and,
at each of the finitely many steps, the spectral-gap and quadratic
correction bounds from the one-step forced estimate. This is a
finite-horizon discrete result only; no infinite-time convergence
or continuum evolution is asserted. -/
theorem finiteCurvatureEnergy_explicitEuler_forced_iterated_dissipation
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling μ ν : ℝ)
    (hτ : 0 ≤ τ) (hη : 0 < η)
    (hμ : 0 < μ) (hν : 0 < ν)
    (N : ℕ) (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ •
          D.d (finiteConnectionVelocity D η coupling (curvature k) (source k)))
    (hgap : ∀ k,
      μ * ‖curvature k‖ ≤ ‖D.codifferential (curvature k)‖)
    (hstep : ∀ k,
      τ ^ 2 *
          ‖D.d (finiteConnectionVelocity D η coupling (curvature k) (source k))‖ ^ 2 ≤
        τ * (η * μ ^ 2 - ν) * ‖curvature k‖ ^ 2) :
    ‖curvature N‖ ^ 2 +
        τ * ν * (∑ k in Finset.range N, ‖curvature k‖ ^ 2) ≤
      ‖curvature 0‖ ^ 2 +
        τ * (coupling ^ 2 / η) *
          (∑ k in Finset.range N, ‖source k‖ ^ 2) := by
  have hone : ∀ k,
      ‖curvature (k + 1)‖ ^ 2 + τ * ν * ‖curvature k‖ ^ 2 ≤
        ‖curvature k‖ ^ 2 +
          τ * (coupling ^ 2 / η) * ‖source k‖ ^ 2 := by
    intro k
    have h := finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation
      D τ η coupling μ ν hτ hη hμ hν (curvature k) (source k)
      (hgap k) (hstep k)
    rw [← hupdate k] at h
    exact h
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h := hone N
      nlinarith [ih, h]


/-- Finite-horizon forced curvature dissipation with time-varying
step sizes and source couplings. The damping, spectral-gap, and
dissipation-margin parameters remain fixed, while each step may use
its own nonnegative time step and source coupling.

**Assumptions:** the finite curvature/codifferential adjunction,
positive damping, gap and dissipation margin, a finite sequence of
nonnegative step sizes, arbitrary source couplings, the explicit
Euler recurrence, and the pointwise gap and quadratic-correction
bounds at every step. -/
theorem finiteCurvatureEnergy_explicitEuler_forced_varying_step_iterated_dissipation
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η μ ν : ℝ) (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν)
    (N : ℕ) (τ coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hτ : ∀ k, 0 ≤ τ k)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k)))
    (hgap : ∀ k,
      μ * ‖curvature k‖ ≤ ‖D.codifferential (curvature k)‖)
    (hstep : ∀ k,
      (τ k) ^ 2 *
          ‖D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k))‖ ^ 2 ≤
        τ k * (η * μ ^ 2 - ν) * ‖curvature k‖ ^ 2) :
    ‖curvature N‖ ^ 2 +
        (∑ k in Finset.range N, τ k * ν * ‖curvature k‖ ^ 2) ≤
      ‖curvature 0‖ ^ 2 +
        (∑ k in Finset.range N,
          τ k * ((coupling k) ^ 2 / η) * ‖source k‖ ^ 2) := by
  have hone : ∀ k,
      ‖curvature (k + 1)‖ ^ 2 +
          τ k * ν * ‖curvature k‖ ^ 2 ≤
        ‖curvature k‖ ^ 2 +
          τ k * ((coupling k) ^ 2 / η) * ‖source k‖ ^ 2 := by
    intro k
    have h := finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation
      D (τ k) η (coupling k) μ ν (hτ k) hη hμ hν
      (curvature k) (source k) (hgap k) (hstep k)
    rw [← hupdate k] at h
    exact h
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h := hone N
      nlinarith [ih, h]


/-- Exact finite-horizon energy ledger for forced explicit-Euler
curvature updates with independently varying step sizes and source
couplings. The terminal energy change is the sum of the signed
codifferential dissipation, source correlation, and quadratic
discrete-step correction at every update. Unlike the quantitative
iterated estimate above, this identity needs no spectral-gap or
small-step inequalities.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; a fixed damping parameter;
arbitrary finite sequences of real step sizes and source couplings;
an arbitrary curvature trajectory and source sequence satisfying
the explicit-Euler recurrence. -/
theorem finiteCurvatureEnergy_explicitEuler_varying_step_exact_iterated_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η : ℝ) (N : ℕ) (τ coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k))) :
    ‖curvature N‖ ^ 2 =
      ‖curvature 0‖ ^ 2 +
        ∑ k in Finset.range N,
          (2 * τ k *
              (-η * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D η (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hlocal :=
        finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
          D (τ N) η (coupling N) (curvature N) (source N)
      rw [← hupdate N] at hlocal
      nlinarith [ih, hlocal]



/-- Exact finite-horizon energy ledger when the explicit-Euler step,
damping, and source coupling all vary independently with time. Each
step contributes its own signed codifferential dissipation, source
correlation, and quadratic update correction.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary finite sequences of
real step sizes, damping parameters, and source couplings; and a
curvature trajectory and source sequence satisfying the corresponding
time-dependent explicit-Euler recurrence. No sign, spectral-gap,
small-step, or constancy assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_exact_iterated_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (N : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    ‖curvature N‖ ^ 2 =
      ‖curvature 0‖ ^ 2 +
        ∑ k in Finset.range N,
          (2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hlocal :=
        finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
          D (τ N) (η N) (coupling N) (curvature N) (source N)
      rw [← hupdate N] at hlocal
      nlinarith [ih, hlocal]


/-- Prefixwise monotonicity of a forced explicit-Euler curvature
trajectory is equivalent to nonpositivity of the cumulative signed
energy ledger at every finite prefix. Unlike a one-time terminal
estimate, this criterion identifies exactly which accumulated
dissipation, source correlation, and discrete correction budgets
must balance at each intermediate horizon.

**Assumptions:** a real curvature/codifferential adjunction, fixed
damping, arbitrary time-varying real step sizes and source couplings,
and an explicit-Euler trajectory. No spectral-gap, sign, or
small-step assumptions are imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_prefix_nonincreasing_iff_cumulative_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η : ℝ) (N : ℕ) (τ coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k))) :
    (∀ n, n ≤ N → ‖curvature n‖ ^ 2 ≤ ‖curvature 0‖ ^ 2) ↔
      (∀ n, n ≤ N →
        ∑ k in Finset.range n,
          (2 * τ k *
              (-η * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D η (coupling k)
                (curvature k) (source k))‖ ^ 2) ≤ 0) := by
  constructor
  · intro h n hn
    have hledger :=
      finiteCurvatureEnergy_explicitEuler_varying_step_exact_iterated_balance
        D η n τ coupling curvature source hupdate
    linarith [hledger, h n hn]
  · intro h n hn
    have hledger :=
      finiteCurvatureEnergy_explicitEuler_varying_step_exact_iterated_balance
        D η n τ coupling curvature source hupdate
    linarith [hledger, h n hn]


/-- Exact interval criterion for a forced explicit-Euler curvature
trajectory: energy at an arbitrary later time is no greater than energy
at an arbitrary earlier time if and only if the signed energy ledger
accumulated over precisely that interval is nonpositive. This is a
time-local statement and does not require monotonicity from the initial
time or at every prefix.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction, fixed damping, arbitrary
time-varying real step sizes and source couplings, and an
explicit-Euler trajectory. The interval endpoints satisfy m ≤ n;
no spectral-gap, sign, or small-step assumptions are imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_interval_nonincreasing_iff_interval_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η : ℝ) (m n : ℕ) (τ coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 ≤ ‖curvature m‖ ^ 2 ↔
      ∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-η * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D η (coupling (m + k))
              (curvature (m + k)) (source (m + k)))‖ ^ 2) ≤ 0 := by
  have hbalance : ∀ d : ℕ,
      ‖curvature (m + d)‖ ^ 2 =
        ‖curvature m‖ ^ 2 +
          ∑ k in Finset.range d,
            (2 * τ (m + k) *
                (-η * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
                  coupling (m + k) *
                    (inner (D.codifferential (curvature (m + k)))
                      (source (m + k)) : ℝ)) +
              (τ (m + k)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D η (coupling (m + k))
                  (curvature (m + k)) (source (m + k)))‖ ^ 2) := by
    intro d
    induction d with
    | zero =>
        simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have hlocal :=
          finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
            D (τ (m + d)) η (coupling (m + d))
              (curvature (m + d)) (source (m + d))
        have hnext : curvature (m + (d + 1)) =
            curvature (m + d) + τ (m + d) •
              D.d (finiteConnectionVelocity D η (coupling (m + d))
                (curvature (m + d)) (source (m + d))) := by
          simpa [Nat.add_assoc] using hupdate (m + d)
        rw [hnext]
        nlinarith [ih, hlocal]
  have hfinal := hbalance (n - m)
  have hindex : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [hindex] at hfinal
  rw [hfinal]
  constructor <;> intro h <;> linarith


/-- Global monotonicity of a forced explicit-Euler curvature trajectory
is equivalent to nonpositivity of the exact energy-ledger contribution
at every individual update. This removes any spectral-gap, sign, or
small-step assumptions: arbitrary time-varying steps and source
couplings are allowed, and the criterion is both necessary and
sufficient rather than merely a cumulative finite-horizon bound.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction, fixed damping, arbitrary
time-varying real step sizes and source couplings, and an
explicit-Euler trajectory. -/
theorem finiteCurvatureEnergy_explicitEuler_global_nonincreasing_iff_each_step_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η : ℝ) (τ coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D η (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m ≤ n → ‖curvature n‖ ^ 2 ≤ ‖curvature m‖ ^ 2) ↔
      (∀ k,
        2 * τ k *
            (-η * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D η (coupling k)
              (curvature k) (source k))‖ ^ 2 ≤ 0) := by
  constructor
  · intro hmono k
    have hinterval :=
      finiteCurvatureEnergy_explicitEuler_interval_nonincreasing_iff_interval_balance_nonpositive
        D η k (k + 1) τ coupling curvature source hupdate (Nat.le_succ k)
    have hstep := hinterval.mp (hmono k (k + 1) (Nat.le_succ k))
    simpa using hstep
  · intro hstep m n hmn
    have hinterval :=
      finiteCurvatureEnergy_explicitEuler_interval_nonincreasing_iff_interval_balance_nonpositive
        D η m n τ coupling curvature source hupdate hmn
    apply hinterval.mpr
    apply Finset.sum_nonpos
    intro j hj
    exact hstep (m + j)

/-- Exact interval criterion for a forced explicit-Euler curvature
trajectory with independently time-varying damping, step size, and
source coupling. Energy at a later time is no greater than at an
earlier time exactly when the signed dissipation, source-correlation,
and quadratic correction ledger over that interval is nonpositive.
Unlike a prefix criterion, this compares arbitrary interval endpoints.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and a trajectory
satisfying the corresponding explicit-Euler recurrence. No sign,
spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_nonincreasing_iff_interval_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 ≤ ‖curvature m‖ ^ 2 ↔
      ∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2) ≤ 0 := by
  have hbalance : ∀ d : ℕ,
      ‖curvature (m + d)‖ ^ 2 =
        ‖curvature m‖ ^ 2 +
          ∑ k in Finset.range d,
            (2 * τ (m + k) *
                (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
                  coupling (m + k) *
                    (inner (D.codifferential (curvature (m + k)))
                      (source (m + k)) : ℝ)) +
              (τ (m + k)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (m + k))
                  (coupling (m + k)) (curvature (m + k))
                  (source (m + k)))‖ ^ 2) := by
    intro d
    induction d with
    | zero =>
        simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have hlocal :=
          finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
            D (τ (m + d)) (η (m + d)) (coupling (m + d))
              (curvature (m + d)) (source (m + d))
        have hnext : curvature (m + (d + 1)) =
            curvature (m + d) + τ (m + d) •
              D.d (finiteConnectionVelocity D (η (m + d))
                (coupling (m + d)) (curvature (m + d))
                (source (m + d))) := by
          simpa [Nat.add_assoc] using hupdate (m + d)
        rw [hnext]
        nlinarith [ih, hlocal]
  have hfinal := hbalance (n - m)
  have hindex : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [hindex] at hfinal
  rw [hfinal]
  constructor <;> intro h <;> linarith


/-- Exact signed energy balance between arbitrary endpoints for a
forced explicit-Euler curvature trajectory with independently varying
step size, damping, and source coupling. This gives the actual energy
difference, not merely the sign criterion for that difference.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; a trajectory
satisfying the corresponding explicit-Euler recurrence; and interval
endpoints satisfying m ≤ n. No sign, spectral-gap, or small-step
assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 =
      ‖curvature m‖ ^ 2 +
        ∑ k in Finset.range (n - m),
          (2 * τ (m + k) *
              (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
                coupling (m + k) *
                  (inner (D.codifferential (curvature (m + k)))
                    (source (m + k)) : ℝ)) +
            (τ (m + k)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + k))
                (coupling (m + k)) (curvature (m + k))
                (source (m + k)))‖ ^ 2) := by
  have hbalance : ∀ d : ℕ,
      ‖curvature (m + d)‖ ^ 2 =
        ‖curvature m‖ ^ 2 +
          ∑ k in Finset.range d,
            (2 * τ (m + k) *
                (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
                  coupling (m + k) *
                    (inner (D.codifferential (curvature (m + k)))
                      (source (m + k)) : ℝ)) +
              (τ (m + k)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (m + k))
                  (coupling (m + k)) (curvature (m + k))
                  (source (m + k)))‖ ^ 2) := by
    intro d
    induction d with
    | zero =>
        simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have hlocal :=
          finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
            D (τ (m + d)) (η (m + d)) (coupling (m + d))
              (curvature (m + d)) (source (m + d))
        have hnext : curvature (m + (d + 1)) =
            curvature (m + d) + τ (m + d) •
              D.d (finiteConnectionVelocity D (η (m + d))
                (coupling (m + d)) (curvature (m + d))
                (source (m + d))) := by
          simpa [Nat.add_assoc] using hupdate (m + d)
        rw [hnext]
        nlinarith [ih, hlocal]
  have hfinal := hbalance (n - m)
  have hindex : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [hindex] at hfinal
  exact hfinal



/-- The exact energy ledger for a fully time-varying forced Euler
trajectory is additive across adjacent finite time intervals. In
particular, splitting an observation window at an arbitrary
intermediate time introduces no extra boundary or discretization
term: the first interval and the restarted second interval sum to
the ledger of the whole interval.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and ordered endpoints m ≤ k ≤ n. No
positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_balance_additive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      (2 * τ (m + j) *
          (-(η (m + j)) * ‖D.codifferential (curvature (m + j))‖ ^ 2 +
            coupling (m + j) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ)) +
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2)) =
    (∑ j in Finset.range (k - m),
      (2 * τ (m + j) *
          (-(η (m + j)) * ‖D.codifferential (curvature (m + j))‖ ^ 2 +
            coupling (m + j) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ)) +
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2)) +
    (∑ j in Finset.range (n - k),
      (2 * τ (k + j) *
          (-(η (k + j)) * ‖D.codifferential (curvature (k + j))‖ ^ 2 +
            coupling (k + j) *
              (inner (D.codifferential (curvature (k + j)))
                (source (k + j)) : ℝ)) +
        (τ (k + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (k + j))
            (coupling (k + j)) (curvature (k + j))
            (source (k + j)))‖ ^ 2)) := by
  let ledger : ℕ → ℝ := fun j =>
    2 * τ j *
        (-(η j) * ‖D.codifferential (curvature j)‖ ^ 2 +
          coupling j *
            (inner (D.codifferential (curvature j)) (source j) : ℝ)) +
      (τ j) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η j) (coupling j)
          (curvature j) (source j))‖ ^ 2
  have hwhole :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate (le_trans hmk hkn)
  have hleft :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m k τ η coupling curvature source hupdate hmk
  have hright :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D k n τ η coupling curvature source hupdate hkn
  linarith


/-- Exact saturation criterion for a fully time-varying forced
explicit-Euler curvature trajectory: the curvature energy is unchanged
between two arbitrary ordered endpoints if and only if the signed
dissipation, source-correlation, and quadratic-correction ledger over
that interval vanishes. This distinguishes exact conservation from
mere nonincrease without imposing sign or small-step restrictions.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and interval endpoints m ≤ n. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 = ‖curvature m‖ ^ 2 ↔
      ∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2) = 0 := by
  have hledger :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  constructor <;> intro h <;> linarith [hledger]


/-- A fully time-varying forced explicit-Euler curvature trajectory
conserves its energy at every pair of times if and only if the exact
local energy ledger vanishes at every update. The criterion separates
global conservation from cancellations that could otherwise occur
only after summing several steps.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and an
explicit-Euler trajectory. No sign, spectral-gap, or small-step
assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_global_constant_iff_each_step_balance_zero
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m ≤ n → ‖curvature n‖ ^ 2 = ‖curvature m‖ ^ 2) ↔
      (∀ k,
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 = 0) := by
  constructor
  · intro hglobal k
    have hstep :=
      (finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)).mp (hglobal k (k + 1) (Nat.le_succ k))
    simpa [Nat.add_sub_cancel_left] using hstep
  · intro hlocal m n hmn
    have hledger :=
      (finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
        D m n τ η coupling curvature source hupdate hmn).mpr
        (Finset.sum_eq_zero fun j hj => hlocal (m + j))
    exact hledger


/-- A fully time-varying forced explicit-Euler curvature trajectory
has nonincreasing energy at every pair of times if and only if each
individual update has a nonpositive exact energy-ledger contribution.
This gives a global monotonicity criterion without requiring fixed
step size, damping, or source coupling.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and a trajectory
satisfying the explicit-Euler recurrence. No positivity, spectral-gap,
or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_global_nonincreasing_iff_each_step_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m ≤ n → ‖curvature n‖ ^ 2 ≤ ‖curvature m‖ ^ 2) ↔
      (∀ k,
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 ≤ 0) := by
  let balance : ℕ → ℝ := fun k =>
    2 * τ k *
        (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
          coupling k *
            (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
      (τ k) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
          (curvature k) (source k))‖ ^ 2
  constructor
  · intro hglobal k
    have hstep := hglobal k (k + 1) (Nat.le_succ k)
    have hlocal :=
      finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance
        D (τ k) (η k) (coupling k) (curvature k) (source k)
    rw [← hupdate k] at hlocal
    linarith
  · intro hlocal m n hmn
    have hledger :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D m n τ η coupling curvature source hupdate hmn
    have hsum :
        (∑ j in Finset.range (n - m), balance (m + j)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      exact hlocal (m + j)
    rw [hledger]
    linarith



/-- On an interval where every local energy-ledger contribution is
nonpositive, equality of the endpoint energies is equivalent to
vanishing of every individual step contribution. This rules out
hidden cancellation between dissipative and source-driven steps:
under the sign condition, interval conservation is pointwise
conservation at each update.

**Assumptions:** a real inner-product curvature system with the
specified adjunction, an explicit-Euler trajectory with independently
varying step size, damping and source coupling, ordered interval
endpoints, and nonpositive exact energy-ledger contribution at every
step in that interval. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_each_step_balance_zero_of_nonpos
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hstep_nonpos : ∀ k, m ≤ k → k < n →
      2 * τ k *
          (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
            coupling k *
              (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
        (τ k) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))‖ ^ 2 ≤ 0) :
    ‖curvature n‖ ^ 2 = ‖curvature m‖ ^ 2 ↔
      ∀ k, m ≤ k → k < n →
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 = 0 := by
  let balance : ℕ → ℝ := fun k =>
    2 * τ k *
        (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
          coupling k *
            (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
      (τ k) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
          (curvature k) (source k))‖ ^ 2
  have hsum :=
    (finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
      D m n τ η coupling curvature source hupdate hmn)
  constructor
  · intro heq
    have hz : ∑ j in Finset.range (n - m), balance (m + j) = 0 := by
      apply hsum.mp
      exact heq
    have hnonpos : ∀ j ∈ Finset.range (n - m), balance (m + j) ≤ 0 := by
      intro j hj
      have hjlt : j < n - m := Finset.mem_range.mp hj
      have hjmn : m + j < n := by omega
      exact hstep_nonpos (m + j) (Nat.le_add_right _ _) hjmn
    have hallzero :
        ∀ j ∈ Finset.range (n - m), balance (m + j) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hz
    intro k hmk hkn
    have hklt : k - m < n - m := by omega
    have hmem : k - m ∈ Finset.range (n - m) := Finset.mem_range.mpr hklt
    have hkval := hallzero (k - m) hmem
    have hindex : m + (k - m) = k := Nat.add_sub_of_le hmk
    simpa [balance, hindex] using hkval
  · intro hall
    apply hsum.mpr
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < n - m := Finset.mem_range.mp hj
    have hzero := hall (m + j) (Nat.le_add_right _ _) (by omega)
    simpa [balance] using hzero


/-- Under a nonpositive local energy ledger at every step of an
arbitrary finite interval, strict endpoint energy loss occurs exactly
when at least one step has a strictly negative local ledger. This
identifies the active dissipative step and rules out strict loss being
caused by an unlocalized cumulative cancellation.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory with
independently time-varying step sizes, damping parameters, and source
couplings; ordered endpoints m ≤ n; and nonpositive exact local energy
ledger at every step in the interval. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_strict_iff_exists_negative_step
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hstep_nonpos : ∀ k, m ≤ k → k < n →
      2 * τ k *
          (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
            coupling k *
              (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
        (τ k) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))‖ ^ 2 ≤ 0) :
    ‖curvature n‖ ^ 2 < ‖curvature m‖ ^ 2 ↔
      ∃ k, m ≤ k ∧ k < n ∧
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 < 0 := by
  let balance : ℕ → ℝ := fun k =>
    2 * τ k *
        (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
          coupling k *
            (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
      (τ k) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
          (curvature k) (source k))‖ ^ 2
  have hledger :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  have hnonpos : ∀ j ∈ Finset.range (n - m), balance (m + j) ≤ 0 := by
    intro j hj
    have hjlt : j < n - m := Finset.mem_range.mp hj
    have hjmn : m + j < n := by omega
    exact hstep_nonpos (m + j) (Nat.le_add_right _ _) hjmn
  constructor
  · intro hstrict
    have hsumlt : (∑ j in Finset.range (n - m), balance (m + j)) < 0 := by
      rw [hledger] at hstrict
      linarith
    have hexists : ∃ j ∈ Finset.range (n - m), balance (m + j) < 0 := by
      by_contra hnone
      push_neg at hnone
      have hallzero : ∀ j ∈ Finset.range (n - m), balance (m + j) = 0 := by
        intro j hj
        have hnonneg : 0 ≤ balance (m + j) := hnone j hj
        exact le_antisymm (hnonpos j hj) hnonneg
      have hzero : (∑ j in Finset.range (n - m), balance (m + j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hallzero j hj
      linarith
    obtain ⟨j, hj, hjneg⟩ := hexists
    have hjlt : j < n - m := Finset.mem_range.mp hj
    refine ⟨m + j, Nat.le_add_right _ _, ?_, ?_⟩
    · omega
    · simpa [balance] using hjneg
  · rintro ⟨k, hmk, hkn, hkneg⟩
    have hjlt : k - m < n - m := by omega
    have hjmem : k - m ∈ Finset.range (n - m) := Finset.mem_range.mpr hjlt
    have hindex : m + (k - m) = k := Nat.add_sub_of_le hmk
    have hsum_ne :
        (∑ j in Finset.range (n - m), balance (m + j)) ≠ 0 := by
      intro hzero
      have hallzero :=
        (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hzero
      have hkzero := hallzero (k - m) hjmem
      rw [hindex] at hkzero
      exact (ne_of_lt (by simpa [balance] using hkneg)) hkzero
    have hsumlt : (∑ j in Finset.range (n - m), balance (m + j)) < 0 := by
      have hsumle := Finset.sum_nonpos hnonpos
      exact lt_of_le_of_ne hsumle hsum_ne
    rw [hledger]
    linarith


/-- Under a nonnegative local energy ledger at every step of a
fully time-varying forced explicit-Euler curvature trajectory, strict
endpoint energy growth occurs exactly when at least one step has a
strictly positive local ledger. This is the source-driven counterpart
to the strict energy-loss criterion and identifies the precise update
at which net energy is injected.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory with
independently time-varying step sizes, damping parameters, and source
couplings; ordered endpoints m ≤ n; and nonnegative exact local energy
ledger at every step in the interval. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_increase_iff_exists_positive_step
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hstep_nonneg : ∀ k, m ≤ k → k < n →
      0 ≤
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2) :
    ‖curvature m‖ ^ 2 < ‖curvature n‖ ^ 2 ↔
      ∃ k, m ≤ k ∧ k < n ∧
        0 <
          2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2 := by
  let balance : ℕ → ℝ := fun k =>
    2 * τ k *
        (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
          coupling k *
            (inner (D.codifferential (curvature k)) (source k) : ℝ)) +
      (τ k) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
          (curvature k) (source k))‖ ^ 2
  have hledger :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  have hnonneg : ∀ j ∈ Finset.range (n - m), 0 ≤ balance (m + j) := by
    intro j hj
    have hjlt : j < n - m := Finset.mem_range.mp hj
    have hjmn : m + j < n := by omega
    exact hstep_nonneg (m + j) (Nat.le_add_right _ _) hjmn
  constructor
  · intro hstrict
    have hsumpos : (∑ j in Finset.range (n - m), balance (m + j)) > 0 := by
      rw [hledger] at hstrict
      linarith
    have hexists : ∃ j ∈ Finset.range (n - m), 0 < balance (m + j) := by
      by_contra hnone
      push_neg at hnone
      have hallzero : ∀ j ∈ Finset.range (n - m), balance (m + j) = 0 := by
        intro j hj
        exact le_antisymm (hnone j hj) (hnonneg j hj)
      have hzero : (∑ j in Finset.range (n - m), balance (m + j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hallzero j hj
      linarith
    obtain ⟨j, hj, hjpos⟩ := hexists
    have hjlt : j < n - m := Finset.mem_range.mp hj
    refine ⟨m + j, Nat.le_add_right _ _, ?_, ?_⟩
    · omega
    · simpa [balance] using hjpos
  · rintro ⟨k, hmk, hkn, hkpos⟩
    have hjlt : k - m < n - m := by omega
    have hjmem : k - m ∈ Finset.range (n - m) := Finset.mem_range.mpr hjlt
    have hsum_nonneg :
        0 ≤ ∑ j in Finset.range (n - m), balance (m + j) :=
      Finset.sum_nonneg hnonneg
    have hsingle :
        balance (m + (k - m)) ≤
          ∑ j in Finset.range (n - m), balance (m + j) := by
      exact Finset.single_le_sum (fun j hj => hnonneg j hj) hjmem
    have hindex : m + (k - m) = k := Nat.add_sub_of_le hmk
    have hkpos' : 0 < balance (m + (k - m)) := by
      simpa [hindex, balance] using hkpos
    have hsumpos :
        0 < ∑ j in Finset.range (n - m), balance (m + j) :=
      lt_of_lt_of_le hkpos' hsingle
    rw [hledger]
    linarith


/-- For a fully time-varying forced explicit-Euler curvature trajectory,
strict energy growth across an arbitrary finite interval is equivalent
to positivity of the *total signed energy ledger* on that interval.
Unlike criteria requiring every local contribution to have the same
sign, this criterion permits dissipation and source injection to
coexist and characterizes their net effect exactly.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; a trajectory
satisfying the explicit-Euler recurrence; and ordered endpoints
m ≤ n. No sign condition on individual ledger terms, positivity,
spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_increase_iff_positive_cumulative_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature m‖ ^ 2 < ‖curvature n‖ ^ 2 ↔
      0 < ∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2) := by
  rw [finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
    D m n τ η coupling curvature source hupdate hmn]
  constructor <;> intro h <;> linarith


/-- For a fully time-varying forced explicit-Euler curvature trajectory,
strict energy decrease across an arbitrary finite interval is equivalent
to negativity of the total signed energy ledger on that interval.
Individual steps may inject or dissipate energy; no common sign is
required, because the endpoint ordering is determined exactly by the
net cumulative balance.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; a trajectory
satisfying the explicit-Euler recurrence; and ordered endpoints
m ≤ n. No sign condition on individual ledger terms, positivity,
spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_decrease_iff_negative_cumulative_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 < ‖curvature m‖ ^ 2 ↔
      (∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2)) < 0 := by
  rw [finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
    D m n τ η coupling curvature source hupdate hmn]
  constructor <;> intro h <;> linarith


/-- For a fully time-varying forced explicit-Euler curvature trajectory,
the endpoint energy is no greater than its initial value on an arbitrary
finite interval if and only if the signed energy ledger over that interval
is nonpositive. Individual steps may inject or dissipate energy; only their
exact cumulative balance determines the endpoint ordering.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an explicit-Euler
trajectory; and ordered endpoints m ≤ n. No sign restriction on local
ledger terms, positivity, spectral-gap, or small-step assumption is
imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_le_iff_nonpositive_cumulative_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 ≤ ‖curvature m‖ ^ 2 ↔
      (∑ k in Finset.range (n - m),
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2)) ≤ 0 := by
  have hledger :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  rw [hledger]
  constructor <;> intro h <;> linarith


/-- Global monotonic increase of a fully time-varying forced
explicit-Euler curvature trajectory is equivalent to nonnegativity
of every one-step signed energy-ledger contribution. Unlike an
endpoint-only cumulative criterion, this identifies the exact local
condition that guarantees energy ordering for every pair of times.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and a
trajectory satisfying the corresponding explicit-Euler recurrence.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters or local update terms. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_global_nondecreasing_iff_each_step_balance_nonnegative
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m ≤ n → ‖curvature m‖ ^ 2 ≤ ‖curvature n‖ ^ 2) ↔
      (∀ k,
        0 ≤
          2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k))
                    (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  constructor
  · intro hglobal k
    have hstep := hglobal k (k + 1) (Nat.le_succ k)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        0 ≤
          ∑ j in Finset.range ((k + 1) - k),
            (2 * τ (k + j) *
                (-(η (k + j)) *
                    ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                  coupling (k + j) *
                    (inner (D.codifferential (curvature (k + j)))
                      (source (k + j)) : ℝ)) +
              (τ (k + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (k + j))
                  (coupling (k + j)) (curvature (k + j))
                  (source (k + j)))‖ ^ 2) := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal m n hmn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D m n τ η coupling curvature source hupdate hmn
    have hsum :
        0 ≤
          ∑ j in Finset.range (n - m),
            (2 * τ (m + j) *
                (-(η (m + j)) *
                    ‖D.codifferential (curvature (m + j))‖ ^ 2 +
                  coupling (m + j) *
                    (inner (D.codifferential (curvature (m + j)))
                      (source (m + j)) : ℝ)) +
              (τ (m + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (m + j))
                  (coupling (m + j)) (curvature (m + j))
                  (source (m + j)))‖ ^ 2) := by
      apply Finset.sum_nonneg
      intro j hj
      exact hlocal (m + j)
    rw [hbalance]
    linarith


/-- Strict increase of a fully time-varying forced explicit-Euler
curvature energy between every pair of distinct times is equivalent
to strict positivity of every one-step signed energy-ledger contribution.
This strengthens the nondecreasing characterization: zero-ledger steps
are excluded exactly when every nontrivial time interval must increase.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and a trajectory
satisfying the explicit-Euler recurrence. No sign, positivity,
spectral-gap, or small-step assumptions are imposed on the parameters;
the characterized local strict sign is the only additional condition. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_global_strictly_increasing_iff_each_step_balance_positive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m < n → ‖curvature m‖ ^ 2 < ‖curvature n‖ ^ 2) ↔
      (∀ k,
        0 <
          2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k))
                    (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  constructor
  · intro hglobal k
    have hstep := hglobal k (k + 1) (Nat.lt_succ_self k)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        0 <
          ∑ j in Finset.range ((k + 1) - k),
            (2 * τ (k + j) *
                (-(η (k + j)) *
                    ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                  coupling (k + j) *
                    (inner (D.codifferential (curvature (k + j)))
                      (source (k + j)) : ℝ)) +
              (τ (k + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (k + j))
                  (coupling (k + j)) (curvature (k + j))
                  (source (k + j)))‖ ^ 2) := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal m n hmn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D m n τ η coupling curvature source hupdate (Nat.le_of_lt hmn)
    have hsum :
        0 <
          ∑ j in Finset.range (n - m),
            (2 * τ (m + j) *
                (-(η (m + j)) *
                    ‖D.codifferential (curvature (m + j))‖ ^ 2 +
                  coupling (m + j) *
                    (inner (D.codifferential (curvature (m + j)))
                      (source (m + j)) : ℝ)) +
              (τ (m + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (m + j))
                  (coupling (m + j)) (curvature (m + j))
                  (source (m + j)))‖ ^ 2) := by
      apply Finset.sum_pos
      · intro j hj
        exact hlocal (m + j)
      · refine ⟨0, ?_⟩
        simp [Nat.sub_pos_of_lt hmn]
    rw [hbalance]
    linarith


/-- Strict decrease of a fully time-varying forced explicit-Euler
curvature energy between every pair of distinct times is equivalent
to strict negativity of every one-step signed energy-ledger contribution.
Thus no individual step may be energy-neutral or inject energy when
the trajectory is strictly dissipative at every time separation.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; and a trajectory
satisfying the explicit-Euler recurrence. No positivity, spectral-gap,
or small-step assumption is imposed on the parameters; strict local
ledger negativity is the characterized condition. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_global_strictly_decreasing_iff_each_step_balance_negative
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ m n, m < n → ‖curvature n‖ ^ 2 < ‖curvature m‖ ^ 2) ↔
      (∀ k,
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k))
                  (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 < 0) := by
  constructor
  · intro hglobal k
    have hstep := hglobal k (k + 1) (Nat.lt_succ_self k)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        (∑ j in Finset.range ((k + 1) - k),
          (2 * τ (k + j) *
              (-(η (k + j)) *
                  ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                coupling (k + j) *
                  (inner (D.codifferential (curvature (k + j)))
                    (source (k + j)) : ℝ)) +
            (τ (k + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (k + j))
                (coupling (k + j)) (curvature (k + j))
                (source (k + j)))‖ ^ 2)) < 0 := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal m n hmn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D m n τ η coupling curvature source hupdate (Nat.le_of_lt hmn)
    have hpositive :
        0 <
          ∑ j in Finset.range (n - m),
            -(2 * τ (m + j) *
                (-(η (m + j)) *
                    ‖D.codifferential (curvature (m + j))‖ ^ 2 +
                  coupling (m + j) *
                    (inner (D.codifferential (curvature (m + j)))
                      (source (m + j)) : ℝ)) +
              (τ (m + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (m + j))
                  (coupling (m + j)) (curvature (m + j))
                  (source (m + j)))‖ ^ 2) := by
      apply Finset.sum_pos
      · intro j hj
        exact neg_pos.mpr (hlocal (m + j))
      · refine ⟨0, ?_⟩
        simp [Nat.sub_pos_of_lt hmn]
    have hneg :
        (∑ j in Finset.range (n - m),
          -(2 * τ (m + j) *
              (-(η (m + j)) *
                  ‖D.codifferential (curvature (m + j))‖ ^ 2 +
                coupling (m + j) *
                  (inner (D.codifferential (curvature (m + j)))
                    (source (m + j)) : ℝ)) +
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2) =
        -(∑ j in Finset.range (n - m),
          (2 * τ (m + j) *
              (-(η (m + j)) *
                  ‖D.codifferential (curvature (m + j))‖ ^ 2 +
                coupling (m + j) *
                  (inner (D.codifferential (curvature (m + j)))
                    (source (m + j)) : ℝ)) +
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2))) := by
      exact Finset.sum_neg_distrib
    rw [hneg] at hpositive
    rw [hbalance]
    linarith


/-- Separates the exact finite-interval energy change of a fully
time-varying forced explicit-Euler curvature trajectory into three
independent cumulative ledgers: curvature damping, source injection,
and the nonnegative quadratic discretization correction. Unlike the
combined one-step ledger, this formula exposes the total contribution
of each physical mechanism over the same interval.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and ordered endpoints m ≤ n. No sign,
positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    ‖curvature n‖ ^ 2 =
      ‖curvature m‖ ^ 2
        + (∑ j in Finset.range (n - m),
            (-2 * τ (m + j) * η (m + j)) *
              ‖D.codifferential (curvature (m + j))‖ ^ 2)
        + (∑ j in Finset.range (n - m),
            (2 * τ (m + j) * coupling (m + j)) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ))
        + (∑ j in Finset.range (n - m),
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2) := by
  have hbalance :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  have hsplit :
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) *
            (-(η (m + j)) *
                ‖D.codifferential (curvature (m + j))‖ ^ 2 +
              coupling (m + j) *
                (inner (D.codifferential (curvature (m + j)))
                  (source (m + j)) : ℝ)) +
          (τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2)) =
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) +
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) +
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsplit] at hbalance
  linarith [hbalance]


/-- The three independent terms in the fully varying curvature-energy
budget each compose additively across an arbitrary intermediate time.
Consequently, the separated energy budget on a whole interval is the
sum of the damping, source-injection, and discretization ledgers on
its two adjacent subintervals.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; and ordered endpoints m ≤ k ≤ n. No sign,
positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget_compose
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    ‖curvature n‖ ^ 2 =
      ‖curvature m‖ ^ 2
        + (∑ j in Finset.range (k - m),
            (-2 * τ (m + j) * η (m + j)) *
              ‖D.codifferential (curvature (m + j))‖ ^ 2)
        + (∑ j in Finset.range (n - k),
            (-2 * τ (k + j) * η (k + j)) *
              ‖D.codifferential (curvature (k + j))‖ ^ 2)
        + (∑ j in Finset.range (k - m),
            (2 * τ (m + j) * coupling (m + j)) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ))
        + (∑ j in Finset.range (n - k),
            (2 * τ (k + j) * coupling (k + j)) *
              (inner (D.codifferential (curvature (k + j)))
                (source (k + j)) : ℝ))
        + (∑ j in Finset.range (k - m),
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2)
        + (∑ j in Finset.range (n - k),
            (τ (k + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (k + j))
                (coupling (k + j)) (curvature (k + j))
                (source (k + j)))‖ ^ 2) := by
  have hsplit (f : ℕ → ℝ) :
      (∑ j in Finset.range (n - m), f (m + j)) =
        (∑ j in Finset.range (k - m), f (m + j)) +
          (∑ j in Finset.range (n - k), f (k + j)) := by
    have hlen : n - m = (k - m) + (n - k) := by omega
    rw [hlen, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    omega
  have hbudget :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
      D m n τ η coupling curvature source hupdate (le_trans hmk hkn)
  rw [hsplit (fun j =>
        (-2 * τ j * η j) * ‖D.codifferential (curvature j)‖ ^ 2),
      hsplit (fun j =>
        (2 * τ j * coupling j) *
          (inner (D.codifferential (curvature j)) (source j) : ℝ)),
      hsplit (fun j =>
        (τ j) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j))‖ ^ 2)] at hbudget
  linarith [hbudget]

/-- On a fixed finite time window, curvature energy is nondecreasing
between every pair of times in that window if and only if every
one-step signed energy-ledger contribution inside the window is
nonnegative. This localizes the global monotonicity criterion: no
condition is imposed on steps before the window or after it.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and finite window endpoints m ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters.
-/



theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_nondecreasing_iff_each_step_balance_nonnegative
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ a b, m ≤ a → a ≤ b → b ≤ n →
      ‖curvature a‖ ^ 2 ≤ ‖curvature b‖ ^ 2) ↔
      (∀ k, m ≤ k → k < n →
        0 ≤
          2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k))
                    (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  constructor
  · intro hwindow k hmk hkn
    have hstep := hwindow k (k + 1) hmk (Nat.le_succ k) (by omega)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate (Nat.le_succ k)
    have hlocal :
        0 ≤
          ∑ j in Finset.range ((k + 1) - k),
            (2 * τ (k + j) *
                (-(η (k + j)) *
                    ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                  coupling (k + j) *
                    (inner (D.codifferential (curvature (k + j)))
                      (source (k + j)) : ℝ)) +
              (τ (k + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (k + j))
                  (coupling (k + j)) (curvature (k + j))
                  (source (k + j)))‖ ^ 2) := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal a b hma hab hbn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D a b τ η coupling curvature source hupdate hab
    have hsum :
        0 ≤
          ∑ j in Finset.range (b - a),
            (2 * τ (a + j) *
                (-(η (a + j)) *
                    ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                  coupling (a + j) *
                    (inner (D.codifferential (curvature (a + j)))
                      (source (a + j)) : ℝ)) +
              (τ (a + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (a + j))
                  (coupling (a + j)) (curvature (a + j))
                  (source (a + j)))‖ ^ 2) := by
      apply Finset.sum_nonneg
      intro j hj
      have hjlt : j < b - a := Finset.mem_range.mp hj
      apply hlocal
      · omega
      · omega
    rw [hbalance]
    linarith


/-- On a fixed finite time window, curvature energy is strictly
increasing between every pair of distinct times in that window if and
only if every one-step signed energy-ledger contribution inside the
window is strictly positive. This is the strict local-window analogue
of the nondecreasing criterion and excludes neutral steps exactly.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and finite window endpoints m ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_strictly_increasing_iff_each_step_balance_positive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ a b, m ≤ a → a < b → b ≤ n →
      ‖curvature a‖ ^ 2 < ‖curvature b‖ ^ 2) ↔
      (∀ k, m ≤ k → k < n →
        0 <
          2 * τ k *
              (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
                coupling k *
                  (inner (D.codifferential (curvature k))
                    (source k) : ℝ)) +
            (τ k) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
                (curvature k) (source k))‖ ^ 2) := by
  constructor
  · intro hwindow k hmk hkn
    have hstep := hwindow k (k + 1) hmk
      (Nat.lt_succ_self k) (by omega)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        0 <
          ∑ j in Finset.range ((k + 1) - k),
            (2 * τ (k + j) *
                (-(η (k + j)) *
                    ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                  coupling (k + j) *
                    (inner (D.codifferential (curvature (k + j)))
                      (source (k + j)) : ℝ)) +
              (τ (k + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (k + j))
                  (coupling (k + j)) (curvature (k + j))
                  (source (k + j)))‖ ^ 2) := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal a b hma hab hbn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D a b τ η coupling curvature source hupdate (Nat.le_of_lt hab)
    have hsum :
        0 <
          ∑ j in Finset.range (b - a),
            (2 * τ (a + j) *
                (-(η (a + j)) *
                    ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                  coupling (a + j) *
                    (inner (D.codifferential (curvature (a + j)))
                      (source (a + j)) : ℝ)) +
              (τ (a + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (a + j))
                  (coupling (a + j)) (curvature (a + j))
                  (source (a + j)))‖ ^ 2) := by
      apply Finset.sum_pos
      · intro j hj
        have hjlt : j < b - a := Finset.mem_range.mp hj
        apply hlocal
        · omega
        · omega
      · refine ⟨0, ?_⟩
        simp [Nat.sub_pos_of_lt hab]
    rw [hbalance]
    linarith


/-- On a fixed finite time window, curvature energy is strictly
decreasing between every pair of distinct times in that window if
and only if every one-step signed energy-ledger contribution inside
the window is strictly negative. This is the local-window criterion:
it excludes neutral and energy-injecting steps exactly, without
imposing conditions outside the chosen window.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and finite window endpoints m ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_strictly_decreasing_iff_each_step_balance_negative
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ a b, m ≤ a → a < b → b ≤ n →
      ‖curvature b‖ ^ 2 < ‖curvature a‖ ^ 2) ↔
      (∀ k, m ≤ k → k < n →
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k))
                  (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 < 0) := by
  constructor
  · intro hwindow k hmk hkn
    have hstep := hwindow k (k + 1) hmk
      (Nat.lt_succ_self k) (by omega)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        (∑ j in Finset.range ((k + 1) - k),
          (2 * τ (k + j) *
              (-(η (k + j)) *
                  ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                coupling (k + j) *
                  (inner (D.codifferential (curvature (k + j)))
                    (source (k + j)) : ℝ)) +
            (τ (k + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (k + j))
                (coupling (k + j)) (curvature (k + j))
                (source (k + j)))‖ ^ 2)) < 0 := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal a b hma hab hbn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D a b τ η coupling curvature source hupdate (Nat.le_of_lt hab)
    have hpositive :
        0 <
          ∑ j in Finset.range (b - a),
            -(2 * τ (a + j) *
                (-(η (a + j)) *
                    ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                  coupling (a + j) *
                    (inner (D.codifferential (curvature (a + j)))
                      (source (a + j)) : ℝ)) +
              (τ (a + j)) ^ 2 *
                ‖D.d (finiteConnectionVelocity D (η (a + j))
                  (coupling (a + j)) (curvature (a + j))
                  (source (a + j)))‖ ^ 2) := by
      apply Finset.sum_pos
      · intro j hj
        have hjlt : j < b - a := Finset.mem_range.mp hj
        exact neg_pos.mpr (hlocal (a + j) (by omega) (by omega))
      · refine ⟨0, ?_⟩
        simp [Nat.sub_pos_of_lt hab]
    have hneg :
        (∑ j in Finset.range (b - a),
          -(2 * τ (a + j) *
              (-(η (a + j)) *
                  ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                coupling (a + j) *
                  (inner (D.codifferential (curvature (a + j)))
                    (source (a + j)) : ℝ)) +
            (τ (a + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (a + j))
                (coupling (a + j)) (curvature (a + j))
                (source (a + j)))‖ ^ 2) =
        -(∑ j in Finset.range (b - a),
          (2 * τ (a + j) *
              (-(η (a + j)) *
                  ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                coupling (a + j) *
                  (inner (D.codifferential (curvature (a + j)))
                    (source (a + j)) : ℝ)) +
            (τ (a + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (a + j))
                (coupling (a + j)) (curvature (a + j))
                (source (a + j)))‖ ^ 2))) := by
      exact Finset.sum_neg_distrib
    rw [hneg] at hpositive
    rw [hbalance]
    linarith


/-- On a finite observation window, curvature energy is constant
between every pair of times in the window if and only if every
one-step signed energy-ledger contribution in that window vanishes.
Unlike a global conservation criterion, this imposes no condition on
updates before or after the selected window, and it rules out
cancellation between distinct steps inside the window.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and finite window endpoints m ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_constant_iff_each_step_balance_zero
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ a b, m ≤ a → a ≤ b → b ≤ n →
      ‖curvature a‖ ^ 2 = ‖curvature b‖ ^ 2) ↔
      (∀ k, m ≤ k → k < n →
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k))
                  (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 = 0) := by
  constructor
  · intro hwindow k hmk hkn
    have hstep := hwindow k (k + 1) hmk (Nat.le_succ k) (by omega)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
        D k (k + 1) τ η coupling curvature source hupdate (Nat.le_succ k)
    have hzero := hbalance.mp hstep.symm
    simpa [Nat.add_sub_cancel_left] using hzero
  · intro hlocal a b hma hab hbn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_balance_zero
        D a b τ η coupling curvature source hupdate hab
    refine Eq.symm (hbalance.mpr ?_)
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < b - a := Finset.mem_range.mp hj
    exact hlocal (a + j) (by omega) (by omega)



/-- An arbitrary time in a finite observation window is a global
minimum of the curvature energy on that window exactly when every
interval ending at that time has nonpositive signed energy balance
and every interval starting there has nonnegative signed energy
balance. This is a two-sided extremum criterion: individual steps may
have either sign, so cancellations are allowed separately on the
incoming and outgoing intervals.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; and ordered finite-window endpoints m ≤ k ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_minimum_iff_incoming_nonpositive_outgoing_nonnegative
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let balance (a b : ℕ) : ℝ :=
      ∑ j in Finset.range (b - a),
        (2 * τ (a + j) *
            (-(η (a + j)) *
                ‖D.codifferential (curvature (a + j))‖ ^ 2 +
              coupling (a + j) *
                (inner (D.codifferential (curvature (a + j)))
                  (source (a + j)) : ℝ)) +
          (τ (a + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (a + j))
              (coupling (a + j)) (curvature (a + j))
              (source (a + j)))‖ ^ 2)
      ; (∀ t, m ≤ t → t ≤ n →
          ‖curvature k‖ ^ 2 ≤ ‖curvature t‖ ^ 2) ↔
        ((∀ t, m ≤ t → t ≤ k → balance t k ≤ 0) ∧
          (∀ t, k ≤ t → t ≤ n → 0 ≤ balance k t))) := by
  dsimp only
  constructor
  · intro hminimum
    constructor
    · intro t hmt htk
      have henergy := hminimum t hmt (le_trans htk hkn)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate htk
      rw [hbalance] at henergy
      linarith
    · intro t hkt htn
      have henergy := hminimum t (le_trans hmk hkt) htn
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate hkt
      rw [hbalance] at henergy
      linarith
  · rintro ⟨hincoming, houtgoing⟩ t hmt htn
    by_cases htk : t ≤ k
    · have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate htk
      have hledger := hincoming t hmt htk
      rw [hbalance]
      linarith
    · have hkt : k ≤ t := by omega
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate hkt
      have hledger := houtgoing t hkt htn
      rw [hbalance]
      linarith


/-- A time in a finite observation window is a global maximum of
the curvature energy exactly when every interval ending at that time
has nonnegative signed energy balance and every interval starting
there has nonpositive signed energy balance. Individual steps may
have either sign; cancellations are allowed separately on incoming
and outgoing intervals.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; and ordered finite-window endpoints m ≤ k ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_maximum_iff_incoming_nonnegative_outgoing_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let balance (a b : ℕ) : ℝ :=
      ∑ j in Finset.range (b - a),
        (2 * τ (a + j) *
            (-(η (a + j)) *
                ‖D.codifferential (curvature (a + j))‖ ^ 2 +
              coupling (a + j) *
                (inner (D.codifferential (curvature (a + j)))
                  (source (a + j)) : ℝ)) +
          (τ (a + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (a + j))
              (coupling (a + j)) (curvature (a + j))
              (source (a + j)))‖ ^ 2)
      ; (∀ t, m ≤ t → t ≤ n →
          ‖curvature t‖ ^ 2 ≤ ‖curvature k‖ ^ 2) ↔
        ((∀ t, m ≤ t → t ≤ k → 0 ≤ balance t k) ∧
          (∀ t, k ≤ t → t ≤ n → balance k t ≤ 0))) := by
  dsimp only
  constructor
  · intro hmaximum
    constructor
    · intro t hmt htk
      have henergy := hmaximum t hmt (le_trans htk hkn)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate htk
      rw [hbalance] at henergy
      linarith
    · intro t hkt htn
      have henergy := hmaximum t (le_trans hmk hkt) htn
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate hkt
      rw [hbalance] at henergy
      linarith
  · rintro ⟨hincoming, houtgoing⟩ t hmt htn
    by_cases htk : t ≤ k
    · have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate htk
      have hledger := hincoming t hmt htk
      rw [hbalance]
      linarith
    · have hkt : k ≤ t := by omega
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate hkt
      have hledger := houtgoing t hkt htn
      rw [hbalance]
      linarith



/-- A time is the unique global minimum of a fully time-varying
finite explicit-Euler curvature trajectory on an observation window
if and only if every nonempty interval ending there has strictly
negative signed energy balance and every nonempty interval starting
there has strictly positive signed energy balance. Unlike the
nonstrict extremum criterion, this excludes ties while still allowing
arbitrary cancellations among the individual steps inside each
interval.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; and ordered finite-window endpoints m ≤ k ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_strict_minimum_iff_strict_incoming_outgoing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let balance (a b : ℕ) : ℝ :=
      ∑ j in Finset.range (b - a),
        (2 * τ (a + j) *
            (-(η (a + j)) *
                ‖D.codifferential (curvature (a + j))‖ ^ 2 +
              coupling (a + j) *
                (inner (D.codifferential (curvature (a + j)))
                  (source (a + j)) : ℝ)) +
          (τ (a + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (a + j))
              (coupling (a + j)) (curvature (a + j))
              (source (a + j)))‖ ^ 2)
      ; (∀ t, m ≤ t → t ≤ n → t ≠ k →
          ‖curvature k‖ ^ 2 < ‖curvature t‖ ^ 2) ↔
        ((∀ t, m ≤ t → t < k → balance t k < 0) ∧
          (∀ t, k < t → t ≤ n → 0 < balance k t))) := by
  dsimp only
  constructor
  · intro hstrict
    constructor
    · intro t hmt htk
      have henergy := hstrict t hmt (le_trans (Nat.le_of_lt htk) hkn)
        (by omega)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate (Nat.le_of_lt htk)
      rw [hbalance] at henergy
      linarith
    · intro t hkt htn
      have henergy := hstrict t (le_trans hmk (Nat.le_of_lt hkt)) htn
        (by omega)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate (Nat.le_of_lt hkt)
      rw [hbalance] at henergy
      linarith
  · rintro ⟨hincoming, houtgoing⟩ t hmt htn htk
    by_cases hleft : t < k
    · have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate (Nat.le_of_lt hleft)
      have hledger := hincoming t hmt hleft
      rw [hbalance]
      linarith
    · have hright : k < t := by omega
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate (Nat.le_of_lt hright)
      have hledger := houtgoing t hright htn
      rw [hbalance]
      linarith



/-- A time is the unique global maximum of a fully time-varying
finite explicit-Euler curvature trajectory on an observation window
if and only if every nonempty interval ending there has strictly
positive signed energy balance and every nonempty interval starting
there has strictly negative signed energy balance. This excludes ties
while allowing arbitrary cancellations among individual steps inside
each interval.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; and ordered finite-window endpoints m ≤ k ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_strict_maximum_iff_strict_incoming_outgoing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) = curvature j + τ j •
        D.d (finiteConnectionVelocity D (η j) (coupling j)
          (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let balance (a b : ℕ) : ℝ :=
      ∑ j in Finset.range (b - a),
        (2 * τ (a + j) *
            (-(η (a + j)) *
                ‖D.codifferential (curvature (a + j))‖ ^ 2 +
              coupling (a + j) *
                (inner (D.codifferential (curvature (a + j)))
                  (source (a + j)) : ℝ)) +
          (τ (a + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (a + j))
              (coupling (a + j)) (curvature (a + j))
              (source (a + j)))‖ ^ 2)
      ; (∀ t, m ≤ t → t ≤ n → t ≠ k →
          ‖curvature t‖ ^ 2 < ‖curvature k‖ ^ 2) ↔
        ((∀ t, m ≤ t → t < k → 0 < balance t k) ∧
          (∀ t, k < t → t ≤ n → balance k t < 0))) := by
  dsimp only
  constructor
  · intro hstrict
    constructor
    · intro t hmt htk
      have henergy := hstrict t hmt (le_trans (Nat.le_of_lt htk) hkn)
        (by omega)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate (Nat.le_of_lt htk)
      rw [hbalance] at henergy
      linarith
    · intro t hkt htn
      have henergy := hstrict t (le_trans hmk (Nat.le_of_lt hkt)) htn
        (by omega)
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate (Nat.le_of_lt hkt)
      rw [hbalance] at henergy
      linarith
  · rintro ⟨hincoming, houtgoing⟩ t hmt htn htk
    by_cases hleft : t < k
    · have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D t k τ η coupling curvature source hupdate (Nat.le_of_lt hleft)
      have hledger := hincoming t hmt hleft
      rw [hbalance]
      linarith
    · have hright : k < t := by omega
      have hbalance :=
        finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
          D k t τ η coupling curvature source hupdate (Nat.le_of_lt hright)
      have hledger := houtgoing t hright htn
      rw [hbalance]
      linarith


/-- Each physical contribution in the fully varying finite
curvature-energy budget is separately additive across an arbitrary
intermediate time: damping, source injection, and the quadratic
Euler correction obey three independent interval composition laws.
This is stronger than additivity of their combined energy change,
since it identifies the contribution of each mechanism on each
subinterval without cancellation between mechanisms.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction, an explicit-Euler trajectory,
arbitrary time-dependent real step sizes, damping parameters, and
source couplings, and ordered endpoints m ≤ k ≤ n. No sign,
positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_ledgers_additive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m k n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ j,
      curvature (j + 1) =
        curvature j + τ j •
          D.d (finiteConnectionVelocity D (η j) (coupling j)
            (curvature j) (source j)))
    (hmk : m ≤ k) (hkn : k ≤ n) :
    ((∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) =
      (∑ j in Finset.range (k - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) +
      (∑ j in Finset.range (n - k),
        (-2 * τ (k + j) * η (k + j)) *
          ‖D.codifferential (curvature (k + j))‖ ^ 2)) ∧
    ((∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) =
      (∑ j in Finset.range (k - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) +
      (∑ j in Finset.range (n - k),
        (2 * τ (k + j) * coupling (k + j)) *
          (inner (D.codifferential (curvature (k + j)))
            (source (k + j)) : ℝ))) ∧
    ((∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j)) (coupling (m + j))
            (curvature (m + j)) (source (m + j)))‖ ^ 2) =
      (∑ j in Finset.range (k - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j)) (coupling (m + j))
            (curvature (m + j)) (source (m + j)))‖ ^ 2) +
      (∑ j in Finset.range (n - k),
        (τ (k + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (k + j)) (coupling (k + j))
            (curvature (k + j)) (source (k + j)))‖ ^ 2)) := by
  have hsplit (f : ℕ → ℝ) :
      (∑ j in Finset.range (n - m), f (m + j)) =
        (∑ j in Finset.range (k - m), f (m + j)) +
          (∑ j in Finset.range (n - k), f (k + j)) := by
    have hlen : n - m = (k - m) + (n - k) := by omega
    rw [hlen, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact hsplit (fun j =>
      (-2 * τ j * η j) * ‖D.codifferential (curvature j)‖ ^ 2)
  · exact hsplit (fun j =>
      (2 * τ j * coupling j) *
        (inner (D.codifferential (curvature j)) (source j) : ℝ))
  · exact hsplit (fun j =>
      (τ j) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η j) (coupling j)
          (curvature j) (source j))‖ ^ 2)



/-- On a fixed finite time window, curvature energy is nonincreasing
between every pair of times in that window if and only if every
one-step signed energy-ledger contribution inside the window is
nonpositive. This is the decreasing counterpart of the local-window
growth criterion and imposes no condition outside the selected window.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an
explicit-Euler trajectory; and finite window endpoints m ≤ n.
No sign, positivity, spectral-gap, or small-step assumption is
imposed on the parameters. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_nonincreasing_iff_each_step_balance_nonpositive
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k))) :
    (∀ a b, m ≤ a → a ≤ b → b ≤ n →
      ‖curvature b‖ ^ 2 ≤ ‖curvature a‖ ^ 2) ↔
      (∀ k, m ≤ k → k < n →
        2 * τ k *
            (-(η k) * ‖D.codifferential (curvature k)‖ ^ 2 +
              coupling k *
                (inner (D.codifferential (curvature k))
                  (source k) : ℝ)) +
          (τ k) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η k) (coupling k)
              (curvature k) (source k))‖ ^ 2 ≤ 0) := by
  constructor
  · intro hwindow k hmk hkn
    have hstep := hwindow k (k + 1) hmk
      (Nat.le_succ k) (by omega)
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D k (k + 1) τ η coupling curvature source hupdate
        (Nat.le_succ k)
    have hlocal :
        (∑ j in Finset.range ((k + 1) - k),
          (2 * τ (k + j) *
              (-(η (k + j)) *
                  ‖D.codifferential (curvature (k + j))‖ ^ 2 +
                coupling (k + j) *
                  (inner (D.codifferential (curvature (k + j)))
                    (source (k + j)) : ℝ)) +
            (τ (k + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (k + j))
                (coupling (k + j)) (curvature (k + j))
                (source (k + j)))‖ ^ 2)) ≤ 0 := by
      rw [hbalance] at hstep
      linarith
    simpa using hlocal
  · intro hlocal a b hma hab hbn
    have hbalance :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
        D a b τ η coupling curvature source hupdate hab
    have hsum :
        (∑ j in Finset.range (b - a),
          (2 * τ (a + j) *
              (-(η (a + j)) *
                  ‖D.codifferential (curvature (a + j))‖ ^ 2 +
                coupling (a + j) *
                  (inner (D.codifferential (curvature (a + j)))
                    (source (a + j)) : ℝ)) +
            (τ (a + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (a + j))
                (coupling (a + j)) (curvature (a + j))
                (source (a + j)))‖ ^ 2)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      have hjlt : j < b - a := Finset.mem_range.mp hj
      exact hlocal (a + j) (by omega) (by omega)
    rw [hbalance]
    linarith


/-- Finite-window energy variation is controlled by the total absolute
local balance budget. Unlike monotonicity criteria, this estimate
allows positive and negative step contributions to alternate: no
cancellation in the accumulated energy change can exceed the sum of
the magnitudes of the individual curvature-dissipation, source, and
discrete-correction ledgers.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an explicit
Euler trajectory; and ordered finite-window endpoints m ≤ n. No
sign, positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_variation_bound
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    |‖curvature n‖ ^ 2 - ‖curvature m‖ ^ 2| ≤
      ∑ k in Finset.range (n - m),
        |(2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2)| := by
  have hbalance :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_exact_balance
      D m n τ η coupling curvature source hupdate hmn
  rw [hbalance]
  have hcancel : ∀ x y : ℝ, |(x + y) - x| = |y| := by
    intro x y
    congr 1
    ring
  rw [hcancel]
  exact Finset.abs_sum_le_sum_abs _ _


/-- The total variation of the finite curvature-energy trajectory on
an arbitrary observation window is exactly the sum of the absolute
one-step balance contributions. Unlike an endpoint estimate, this
identity records every intermediate energy excursion, including
oscillations that cancel in the net energy difference.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an explicit
Euler trajectory; and ordered finite-window endpoints m ≤ n. No
sign, positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_exact_balance
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    (∑ k in Finset.range (n - m),
      |‖curvature (m + k + 1)‖ ^ 2 -
        ‖curvature (m + k)‖ ^ 2|) =
    ∑ k in Finset.range (n - m),
      |(2 * τ (m + k) *
          (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
            coupling (m + k) *
              (inner (D.codifferential (curvature (m + k)))
                (source (m + k)) : ℝ)) +
        (τ (m + k)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + k))
            (coupling (m + k)) (curvature (m + k))
            (source (m + k)))‖ ^ 2)| := by
  apply Finset.sum_congr rfl
  intro k hk
  have hnext : curvature (m + k + 1) =
      curvature (m + k) + τ (m + k) •
        D.d (finiteConnectionVelocity D (η (m + k))
          (coupling (m + k)) (curvature (m + k))
          (source (m + k))) := by
    simpa [Nat.add_assoc] using hupdate (m + k)
  rw [hnext, finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance]
  congr 1
  ring


/--
The total variation of the explicit-Euler curvature energy is bounded
by the sum of three separate absolute budgets: dissipative loss,
external source work, and the quadratic time-discretization correction.
Taking absolute values before aggregation prevents cancellation between
these physically distinct ledgers.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an explicit
Euler trajectory; and ordered finite-window endpoints m ≤ n. No
sign, positivity, spectral-gap, or small-step assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_separated_ledger_bound
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    (∑ k in Finset.range (n - m),
      |‖curvature (m + k + 1)‖ ^ 2 -
        ‖curvature (m + k)‖ ^ 2|) ≤
    ∑ k in Finset.range (n - m),
      (|2 * τ (m + k) * (-(η (m + k)) *
          ‖D.codifferential (curvature (m + k))‖ ^ 2)| +
       |2 * τ (m + k) * (coupling (m + k) *
          (inner (D.codifferential (curvature (m + k)))
            (source (m + k)) : ℝ))| +
       |(τ (m + k)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + k))
            (coupling (m + k)) (curvature (m + k))
            (source (m + k)))‖ ^ 2|) := by
  apply Finset.sum_le_sum
  intro k hk
  have hnext : curvature (m + k + 1) =
      curvature (m + k) + τ (m + k) •
        D.d (finiteConnectionVelocity D (η (m + k))
          (coupling (m + k)) (curvature (m + k))
          (source (m + k))) := by
    simpa [Nat.add_assoc] using hupdate (m + k)
  rw [hnext, finiteCurvatureEnergy_explicitEuler_exact_dissipation_balance]
  let a : ℝ := 2 * τ (m + k) *
    (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2)
  let b : ℝ := 2 * τ (m + k) *
    (coupling (m + k) *
      (inner (D.codifferential (curvature (m + k)))
        (source (m + k)) : ℝ))
  let c : ℝ := (τ (m + k)) ^ 2 *
    ‖D.d (finiteConnectionVelocity D (η (m + k))
      (coupling (m + k)) (curvature (m + k))
      (source (m + k)))‖ ^ 2
  have hbound :
      |(2 * τ (m + k) *
          (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
            coupling (m + k) *
              (inner (D.codifferential (curvature (m + k)))
                (source (m + k)) : ℝ)) +
        (τ (m + k)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + k))
            (coupling (m + k)) (curvature (m + k))
            (source (m + k)))‖ ^ 2)| ≤ |a| + |b| + |c| := by
    have heq :
        (2 * τ (m + k) *
            (-(η (m + k)) * ‖D.codifferential (curvature (m + k))‖ ^ 2 +
              coupling (m + k) *
                (inner (D.codifferential (curvature (m + k)))
                  (source (m + k)) : ℝ)) +
          (τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2) = a + b + c := by
      simp [a, b, c]
      ring
    rw [heq]
    calc
      |a + b + c| = |(a + b) + c| := by congr 1 <;> ring
      _ ≤ |a + b| + |c| := abs_add _ _
      _ ≤ |a| + |b| + |c| := by
        have h := abs_add a b
        linarith
  have hcancel : ∀ x y z : ℝ, |(x + y + z) - x| = |y + z| := by
    intro x y z
    congr 1
    ring
  rw [hcancel]
  exact hbound


/-- The total variation of a finite curvature-energy trajectory is
additive under concatenation of adjacent observation windows. Thus
splitting a window at an arbitrary intermediate time loses no
variation: excursions in the first and second segments are counted
separately and their exact totals sum to the full-window total.

**Assumptions:** an arbitrary real-valued energy trajectory on the
natural-number time axis and ordered finite endpoints m ≤ k ≤ n.
No monotonicity, sign, or explicit-Euler assumption is needed for
this purely finite path-variation composition law. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_interval_additive
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      |(curvature (m + j + 1)) ^ 2 -
        (curvature (m + j)) ^ 2|) =
      (∑ j in Finset.range (k - m),
        |(curvature (m + j + 1)) ^ 2 -
          (curvature (m + j)) ^ 2|) +
      (∑ j in Finset.range (n - k),
        |(curvature (k + j + 1)) ^ 2 -
          (curvature (k + j)) ^ 2|) := by
  have hlen : n - m = (k - m) + (n - k) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : m + (k - m + j) = k + j := by omega
  rw [hidx]


/-- Total variation of squared-curvature energy cannot increase when
restricting a finite interval to a subinterval. The omitted prefix and
suffix contribute nonnegative variation, so the estimate is valid for
arbitrary oscillatory trajectories without an update law.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. -/
theorem finiteCurvatureEnergy_finite_interval_total_variation_subinterval_le
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (v - u),
      |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2|) ≤
    ∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
  have huvSplit :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_interval_additive
      curvature u v t huv hvt
  have hstSplit :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_interval_additive
      curvature s u t hsu (le_trans huv hvt)
  have htail :
      0 ≤ ∑ j in Finset.range (t - v),
        |curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2| :=
    Finset.sum_nonneg fun j hj => abs_nonneg _
  have hprefix :
      0 ≤ ∑ j in Finset.range (u - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| :=
    Finset.sum_nonneg fun j hj => abs_nonneg _
  calc
    (∑ j in Finset.range (v - u),
        |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2|) ≤
      ∑ j in Finset.range (t - u),
        |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| := by
          rw [huvSplit]
          linarith
    _ ≤
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
          rw [hstSplit]
          linarith


/-- Every intermediate squared-energy excursion from the beginning of
a finite observation window is bounded by the total variation budget
of the entire window. The estimate is pathwise: it requires neither
an Euler update law nor monotonicity, and therefore remains valid when
the trajectory oscillates and later returns toward its initial value.

**Assumptions:** an arbitrary real-valued trajectory on the natural
numbers and finite endpoints m ≤ t ≤ n. -/
theorem finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
    (curvature : ℕ → ℝ) (m t n : ℕ)
    (hmt : m ≤ t) (htn : t ≤ n) :
    |curvature t ^ 2 - curvature m ^ 2| ≤
      ∑ j in Finset.range (n - m),
        |curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| := by
  let f : ℕ → ℝ := fun j => curvature (m + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) = f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have htel' :
      (∑ j in Finset.range (t - m), (f (j + 1) - f j)) =
        curvature t ^ 2 - curvature m ^ 2 := by
    rw [htel]
    simp [f, Nat.add_sub_of_le hmt]
  have hprefix :
      (∑ j in Finset.range (t - m), |f (j + 1) - f j|) ≤
        ∑ j in Finset.range (n - m), |f (j + 1) - f j| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega))
    · intro j hj1 hj2
      exact abs_nonneg _
  calc
    |curvature t ^ 2 - curvature m ^ 2| =
        |∑ j in Finset.range (t - m), (f (j + 1) - f j)| := by
          rw [htel']
    _ ≤ ∑ j in Finset.range (t - m), |f (j + 1) - f j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j in Finset.range (n - m), |f (j + 1) - f j| :=
      hprefix
    _ = ∑ j in Finset.range (n - m),
          |curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| := by
        simp [f, Nat.add_assoc]


/-- The sum of all intermediate absolute energy excursions from the
start of a finite observation window is bounded by the window's total
variation budget repeated once for each observation time. This gives
an aggregate finite-horizon excursion estimate, not merely a
pointwise bound on one selected time.

**Assumptions:** an arbitrary real-valued trajectory and finite
endpoints m ≤ n; no update law or monotonicity is required. -/
theorem finiteCurvatureEnergy_finite_window_cumulative_excursion_budget
    (curvature : ℕ → ℝ) (m n : ℕ)
    (hmn : m ≤ n) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature m ^ 2|) ≤
    ∑ j in Finset.range (n - m + 1),
      (∑ i in Finset.range (n - m),
        |curvature (m + i + 1) ^ 2 - curvature (m + i) ^ 2|) := by
  apply Finset.sum_le_sum
  intro j hj
  have hjlt := Finset.mem_range.mp hj
  have hjle : j ≤ n - m := Nat.lt_succ_iff.mp hjlt
  exact finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
    curvature m (m + j) n (by omega) (by omega)


/-- Every intermediate energy excursion in a fully time-varying forced
Euler trajectory is controlled by the separated finite budgets for
curvature dissipation, source work, and the discrete quadratic
correction. This combines the pathwise total-variation excursion
estimate with the three-ledger Euler bound, so it controls an
intermediate state rather than only the final endpoint.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; arbitrary time-dependent real
step sizes, damping parameters, and source couplings; an explicit
Euler trajectory; and ordered finite-window times m ≤ t ≤ n. No
sign, positivity, spectral-gap, or small-step assumption is imposed. -/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_window_excursion_separated_ledger_bound
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m t n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmt : m ≤ t) (htn : t ≤ n) :
    |‖curvature t‖ ^ 2 - ‖curvature m‖ ^ 2| ≤
      ∑ k in Finset.range (n - m),
        (|2 * τ (m + k) * (-(η (m + k)) *
            ‖D.codifferential (curvature (m + k))‖ ^ 2)| +
         |2 * τ (m + k) * (coupling (m + k) *
            (inner (D.codifferential (curvature (m + k)))
              (source (m + k)) : ℝ))| +
         |(τ (m + k)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + k))
              (coupling (m + k)) (curvature (m + k))
              (source (m + k)))‖ ^ 2|) := by
  have hmn : m ≤ n := le_trans hmt htn
  calc
    |‖curvature t‖ ^ 2 - ‖curvature m‖ ^ 2| ≤
        ∑ k in Finset.range (n - m),
          |‖curvature (m + k + 1)‖ ^ 2 -
            ‖curvature (m + k)‖ ^ 2| := by
      exact finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
        (fun q => ‖curvature q‖) m t n hmt htn
    _ ≤
        ∑ k in Finset.range (n - m),
          (|2 * τ (m + k) * (-(η (m + k)) *
              ‖D.codifferential (curvature (m + k))‖ ^ 2)| +
           |2 * τ (m + k) * (coupling (m + k) *
              (inner (D.codifferential (curvature (m + k)))
                (source (m + k)) : ℝ))| +
           |(τ (m + k)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + k))
                (coupling (m + k)) (curvature (m + k))
                (source (m + k)))‖ ^ 2|) :=
      finiteCurvatureEnergy_explicitEuler_fullyVarying_total_variation_separated_ledger_bound
        D m n τ η coupling curvature source hupdate hmn



/-- The sum of squared energy excursions over every observation time
in a finite window is bounded by the window length times the square
of its total-variation budget. Unlike a single-time excursion bound,
this controls the aggregate quadratic deviation profile and allows
arbitrary oscillation and later return of the trajectory.

**Assumptions:** an arbitrary real-valued trajectory on the natural
numbers and finite endpoints m ≤ n. No update law, monotonicity, or
sign condition is required. -/
theorem finiteCurvatureEnergy_finite_window_cumulative_squared_excursion_budget
    (curvature : ℕ → ℝ) (m n : ℕ)
    (hmn : m ≤ n) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
    ∑ j in Finset.range (n - m + 1),
      (∑ i in Finset.range (n - m),
        |curvature (m + i + 1) ^ 2 -
          curvature (m + i) ^ 2|) ^ 2 := by
  let V : ℝ :=
    ∑ i in Finset.range (n - m),
      |curvature (m + i + 1) ^ 2 -
        curvature (m + i) ^ 2|
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hpoint : ∀ j ∈ Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2 ≤ V ^ 2 := by
    intro j hj
    have hjle : j ≤ n - m := by
      have := Finset.mem_range.mp hj
      omega
    have hbound :=
      finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
        curvature m (m + j) n (by omega) (by omega)
    have hnonneg :
        0 ≤ |curvature (m + j) ^ 2 - curvature m ^ 2| :=
      abs_nonneg _
    have hsq :
        |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2 ≤ V ^ 2 := by
      dsimp [V] at hbound ⊢
      nlinarith [
        mul_nonneg (sub_nonneg.mpr hbound)
          (add_nonneg hV hnonneg)]
    exact hsq
  calc
    (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
      ∑ j in Finset.range (n - m + 1), V ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpoint j hj
    _ = ∑ j in Finset.range (n - m + 1),
          (∑ i in Finset.range (n - m),
            |curvature (m + i + 1) ^ 2 -
              curvature (m + i) ^ 2|) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rfl



/-- The energy-profile oscillation between any two observation times
in a finite window is bounded by twice the window's total-variation
budget. This gives a uniform pairwise stability estimate, independent
of which time is chosen as a reference point, even when the trajectory
is nonmonotone.

**Assumptions:** an arbitrary real-valued trajectory and finite
endpoints m ≤ s,t ≤ n. No update law, monotonicity, or sign condition
is required. -/
theorem finiteCurvatureEnergy_finite_window_pairwise_oscillation_bound
    (curvature : ℕ → ℝ) (m s t n : ℕ)
    (hms : m ≤ s) (hsn : s ≤ n)
    (hmt : m ≤ t) (htn : t ≤ n) :
    |curvature s ^ 2 - curvature t ^ 2| ≤
      2 * (∑ j in Finset.range (n - m),
        |curvature (m + j + 1) ^ 2 -
          curvature (m + j) ^ 2|) := by
  let V : ℝ :=
    ∑ j in Finset.range (n - m),
      |curvature (m + j + 1) ^ 2 -
        curvature (m + j) ^ 2|
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun j hj => abs_nonneg _
  have hs := finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
    curvature m s n hms hsn
  have ht := finiteCurvatureEnergy_finite_window_excursion_bounded_by_total_variation
    curvature m t n hmt htn
  have ht' : |curvature m ^ 2 - curvature t ^ 2| ≤ V := by
    have h := ht
    rw [abs_sub_comm] at h
    simpa [V] using h
  have hs' : |curvature s ^ 2 - curvature m ^ 2| ≤ V := by
    simpa [V] using hs
  calc
    |curvature s ^ 2 - curvature t ^ 2| =
        |(curvature s ^ 2 - curvature m ^ 2) +
          (curvature m ^ 2 - curvature t ^ 2)| := by
            congr 1
            ring
    _ ≤ |curvature s ^ 2 - curvature m ^ 2| +
          |curvature m ^ 2 - curvature t ^ 2| := abs_add _ _
    _ ≤ V + V := add_le_add hs' ht'
    _ = 2 * V := by ring
    _ = 2 * (∑ j in Finset.range (n - m),
          |curvature (m + j + 1) ^ 2 -
            curvature (m + j) ^ 2|) := by rfl



/-- The energy difference between any two ordered endpoints is bounded
by the total variation accumulated only between those endpoints.
Unlike a whole-window estimate, this local bound excludes variation
outside the selected interval and therefore remains sharp when the
trajectory oscillates elsewhere in the observation window.

**Assumptions:** an arbitrary real-valued trajectory and ordered
natural-number endpoints s ≤ t. No update law, monotonicity, or sign
condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_pairwise_variation_bound
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    |curvature t ^ 2 - curvature s ^ 2| ≤
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) =
        f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have htel' :
      (∑ j in Finset.range (t - s), (f (j + 1) - f j)) =
        curvature t ^ 2 - curvature s ^ 2 := by
    rw [htel]
    simp [f, Nat.add_sub_of_le hst]
  calc
    |curvature t ^ 2 - curvature s ^ 2| =
        |∑ j in Finset.range (t - s), (f (j + 1) - f j)| := by
          rw [htel']
    _ ≤ ∑ j in Finset.range (t - s), |f (j + 1) - f j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
        simp [f, Nat.add_assoc]




/-- A finite interval has zero total variation of squared curvature
energy exactly when every adjacent energy increment in that interval
vanishes. This is a rigidity criterion: a zero aggregate variation
budget forces pointwise constancy at every step, with no update law
or monotonicity assumption.

**Assumptions:** an arbitrary real-valued trajectory and ordered
natural-number endpoints s ≤ t. -/
theorem finiteCurvatureEnergy_interval_total_variation_zero_iff_stepwise_energy_constant
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) = 0 ↔
      ∀ j ∈ Finset.range (t - s),
        curvature (s + j + 1) ^ 2 =
          curvature (s + j) ^ 2 := by
  constructor
  · intro hsum j hj
    have hterms :
        ∀ i ∈ Finset.range (t - s),
          |curvature (s + i + 1) ^ 2 -
            curvature (s + i) ^ 2| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => abs_nonneg _)).mp hsum
    exact sub_eq_zero.mp (abs_eq_zero.mp (hterms j hj))
  · intro hstep
    apply Finset.sum_eq_zero
    intro j hj
    simp [hstep j hj]


/-- A uniform bound on every one-step squared-energy increment controls
the quadratic variation of the energy profile by the same bound times
its total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory on
natural-number time, ordered finite endpoints s ≤ t, a nonnegative
constant B, and a pointwise bound B on every absolute squared-energy
increment in the interval. No update law or monotonicity is assumed. -/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_bound_of_uniform_step_bound
    (curvature : ℕ → ℝ) (s t : ℕ) (B : ℝ)
    (hst : s ≤ t) (hB : 0 ≤ B)
    (hstep : ∀ j ∈ Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ≤ B) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ^ 2) ≤
      B * (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2|) := by
  calc
    (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| ^ 2) ≤
      ∑ j in Finset.range (t - s),
        B * |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| := by
            apply Finset.sum_le_sum
            intro j hj
            have h := hstep j hj
            have habs : 0 ≤
                |curvature (s + j + 1) ^ 2 -
                  curvature (s + j) ^ 2| := abs_nonneg _
            nlinarith [mul_nonneg (sub_nonneg.mpr h) habs]
    _ = B * (∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 -
            curvature (s + j) ^ 2|) := by
          rw [Finset.mul_sum]


/-- Quadratic variation of the squared-curvature energy is additive
when a finite observation interval is split at an intermediate time.
The squared increments in the first and second subintervals are
counted independently, with no cross-term between the two blocks.

**Assumptions:** an arbitrary real-valued curvature trajectory on
natural-number time and ordered finite endpoints m ≤ k ≤ n. No update
law, monotonicity, or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      |curvature (m + j + 1) ^ 2 -
        curvature (m + j) ^ 2| ^ 2) =
      (∑ j in Finset.range (k - m),
        |curvature (m + j + 1) ^ 2 -
          curvature (m + j) ^ 2| ^ 2) +
      (∑ j in Finset.range (n - k),
        |curvature (k + j + 1) ^ 2 -
          curvature (k + j) ^ 2| ^ 2) := by
  have hlen : n - m = (k - m) + (n - k) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : m + (k - m + j) = k + j := by omega
  rw [hidx]


/-- The quadratic variation of squared-curvature energy on a finite
interval vanishes exactly when every adjacent energy increment
vanishes. Thus the quadratic variation detects the same stepwise
rigidity as total variation, while measuring increments quadratically.

**Assumptions:** an arbitrary real-valued curvature trajectory on
natural-number time and ordered finite endpoints s ≤ t. No update
law or monotonicity assumption is required. -/
theorem finiteCurvatureEnergy_interval_quadratic_variation_zero_iff_stepwise_energy_constant
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ^ 2) = 0 ↔
      ∀ j ∈ Finset.range (t - s),
        curvature (s + j + 1) ^ 2 =
          curvature (s + j) ^ 2 := by
  constructor
  · intro hsum j hj
    have hterms :
        ∀ i ∈ Finset.range (t - s),
          |curvature (s + i + 1) ^ 2 -
            curvature (s + i) ^ 2| ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => sq_nonneg _)).mp hsum
    have hzero :
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| = 0 := by
      nlinarith [hterms j hj]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · intro hstep
    apply Finset.sum_eq_zero
    intro j hj
    simp [hstep j hj]


/-- Quadratic variation of squared-curvature energy is monotone under
restriction to a subinterval. The contribution from any selected
subinterval cannot exceed the contribution from the containing
interval, because the omitted prefix and suffix contribute
nonnegative squared increments.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign condition is required. -/

theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_subinterval_le
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (v - u),
      |curvature (u + j + 1) ^ 2 -
        curvature (u + j) ^ 2| ^ 2) ≤
    ∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ^ 2 := by
  have huvSplit :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature u v t huv hvt
  have hstSplit :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have htail :
      0 ≤ ∑ j in Finset.range (t - v),
        |curvature (v + j + 1) ^ 2 -
          curvature (v + j) ^ 2| ^ 2 :=
    Finset.sum_nonneg fun j hj => sq_nonneg _
  have hprefix :
      0 ≤ ∑ j in Finset.range (u - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| ^ 2 :=
    Finset.sum_nonneg fun j hj => sq_nonneg _
  calc
    (∑ j in Finset.range (v - u),
        |curvature (u + j + 1) ^ 2 -
          curvature (u + j) ^ 2| ^ 2) ≤
      ∑ j in Finset.range (t - u),
        |curvature (u + j + 1) ^ 2 -
          curvature (u + j) ^ 2| ^ 2 := by
            rw [huvSplit]
            linarith
    _ ≤
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| ^ 2 := by
            rw [hstSplit]
            linarith




/-- The quadratic variation of squared-curvature energy on a finite
window vanishes exactly when the energy is constant at every observed
time relative to the initial time. This upgrades the adjacent-step
rigidity criterion to a window-wide statement and rules out any
intermediate energy excursion.

**Assumptions:** an arbitrary real-valued curvature trajectory on
natural-number time and ordered finite endpoints s ≤ t. No update
law or monotonicity assumption is required. -/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_zero_iff_energy_constant_on_window
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ^ 2) = 0 ↔
      ∀ j ∈ Finset.range (t - s + 1),
        curvature (s + j) ^ 2 = curvature s ^ 2 := by
  let E : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have hstep_iff :
      (∑ j in Finset.range (t - s),
        |E (j + 1) - E j| ^ 2) = 0 ↔
        ∀ j ∈ Finset.range (t - s), E (j + 1) = E j := by
    simpa [E, Nat.add_assoc] using
      (finiteCurvatureEnergy_interval_quadratic_variation_zero_iff_stepwise_energy_constant
        curvature s t hst)
  constructor
  · intro hzero
    have hstep := hstep_iff.mp (by simpa [E] using hzero)
    have hconstant : ∀ j, j ≤ t - s → E j = E 0 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
          have hjlt : j < t - s := by omega
          have hlocal := hstep j (Finset.mem_range.mpr hjlt)
          have hlocal' : E (j + 1) = E j := hlocal
          calc
            E (j + 1) = E j := hlocal'
            _ = E 0 := ih (by omega)
    intro j hj
    have hjlt : j < t - s + 1 := Finset.mem_range.mp hj
    have hval := hconstant j (by omega)
    simpa [E] using hval
  · intro hconstant
    have hstep : ∀ j ∈ Finset.range (t - s), E (j + 1) = E j := by
      intro j hj
      have hjlt : j < t - s := Finset.mem_range.mp hj
      have hleft := hconstant j (Finset.mem_range.mpr (by omega))
      have hright := hconstant (j + 1) (Finset.mem_range.mpr (by omega))
      calc
        E (j + 1) = E 0 := by simpa [E] using hright
        _ = E j := by simpa [E] using hleft.symm
    have hzero := hstep_iff.mpr hstep
    simpa [E] using hzero

/-- The quadratic variation of squared-curvature energy is bounded by
the square of its total variation on every finite interval. This
removes the need for an externally supplied uniform step bound:
each absolute increment is itself bounded by the full variation
budget, so the quadratic budget is controlled intrinsically.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or externally prescribed increment bound is required. -/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_le_total_variation_sq
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ^ 2) ≤
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) ^ 2 := by
  let V : ℝ :=
    ∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun j hj => abs_nonneg _
  have hstep : ∀ j ∈ Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2| ≤ V := by
    intro j hj
    dsimp [V]
    exact Finset.single_le_sum
      (fun i hi => abs_nonneg _)
      (f := fun j =>
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) hj
  have hbound :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_bound_of_uniform_step_bound
      curvature s t V hst hV hstep
  dsimp [V] at hbound ⊢
  simpa [pow_two] using hbound


/-- On a finite interval, the square of total variation is bounded
by the number of steps times the quadratic variation. Together with
the reverse estimate by the square of total variation, this gives a
two-sided comparison between the linear and quadratic variation
budgets, with the interval length as the sharp dimensional factor.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_total_variation_sq_le_length_mul_quadratic_variation
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) ^ 2 ≤
    (t - s : ℝ) *
      (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| ^ 2) := by
  let f : ℕ → ℝ := fun j =>
    |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
  have hgeneral : ∀ q : ℕ,
      (∑ j in Finset.range q, f j) ^ 2 ≤
        (q : ℝ) * (∑ j in Finset.range q, (f j) ^ 2) := by
    intro q
    have hcs :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q) f (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      using hcs
  simpa [f, Nat.cast_sub hst] using hgeneral (t - s)


/-- The aggregate squared excursion of the energy profile from the
initial time is bounded directly by the product of the observation
count, the interval length, and the quadratic variation budget. This
combines a pathwise excursion estimate with the finite
Cauchy--Schwarz comparison, yielding a bound that depends on quadratic
variation rather than the square of total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
finite natural-number endpoints m ≤ n. No update law, monotonicity,
or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_window_cumulative_squared_excursion_le_length_count_mul_quadratic_variation
    (curvature : ℕ → ℝ) (m n : ℕ)
    (hmn : m ≤ n) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
    ((n - m + 1 : ℝ) * (n - m : ℝ)) *
      (∑ i in Finset.range (n - m),
        |curvature (m + i + 1) ^ 2 - curvature (m + i) ^ 2| ^ 2) := by
  let V : ℝ :=
    ∑ i in Finset.range (n - m),
      |curvature (m + i + 1) ^ 2 - curvature (m + i) ^ 2|
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hbudget :=
    finiteCurvatureEnergy_finite_window_cumulative_squared_excursion_budget
      curvature m n hmn
  have hbudget' :
      (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
        (n - m + 1 : ℝ) * V ^ 2 := by
    calc
      (∑ j in Finset.range (n - m + 1),
          |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
        ∑ j in Finset.range (n - m + 1), V ^ 2 := by
          simpa [V] using hbudget
      _ = (n - m + 1 : ℝ) * V ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hmn]
  have hlength :=
    finiteCurvatureEnergy_finite_interval_total_variation_sq_le_length_mul_quadratic_variation
      curvature m n hmn
  have hlength' :
      V ^ 2 ≤ (n - m : ℝ) *
        (∑ i in Finset.range (n - m),
          |curvature (m + i + 1) ^ 2 - curvature (m + i) ^ 2| ^ 2) := by
    simpa [V] using hlength
  calc
    (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature m ^ 2| ^ 2) ≤
      (n - m + 1 : ℝ) * V ^ 2 := hbudget'
    _ ≤ ((n - m + 1 : ℝ) * (n - m : ℝ)) *
        (∑ i in Finset.range (n - m),
          |curvature (m + i + 1) ^ 2 - curvature (m + i) ^ 2| ^ 2) := by
        have hnonneg : 0 ≤ (n - m + 1 : ℝ) := by
          have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlength' hnonneg
        simpa [mul_assoc] using hmul



/-- The aggregate squared energy excursion from an arbitrary anchor
time inside a finite observation window is bounded by four times the
observation count, the window length, and the window quadratic
variation. Unlike an estimate anchored only at the initial endpoint,
this controls the entire profile relative to any selected reference
state, including interior reference times.

**Assumptions:** an arbitrary real-valued curvature trajectory,
finite endpoints m ≤ n, and an anchor r in [m,n]. No update law,
monotonicity, or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_window_arbitrary_anchor_cumulative_squared_excursion_le_four_length_count_quadratic_variation
    (curvature : ℕ → ℝ) (m n r : ℕ)
    (hmn : m ≤ n) (hmr : m ≤ r) (hrn : r ≤ n) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
    (4 * (n - m + 1 : ℝ) * (n - m : ℝ)) *
      (∑ i in Finset.range (n - m),
        |curvature (m + i + 1) ^ 2 -
          curvature (m + i) ^ 2| ^ 2) := by
  let V : ℝ :=
    ∑ i in Finset.range (n - m),
      |curvature (m + i + 1) ^ 2 -
        curvature (m + i) ^ 2|
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hpoint :
      ∀ j ∈ Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2 ≤
          (2 * V) ^ 2 := by
    intro j hj
    have hjle : j ≤ n - m := by
      have hj' := Finset.mem_range.mp hj
      omega
    have hosc :=
      finiteCurvatureEnergy_finite_window_pairwise_oscillation_bound
        curvature m (m + j) r n (by omega) (by omega) hmr hrn
    have hosc' :
        |curvature (m + j) ^ 2 - curvature r ^ 2| ≤ 2 * V := by
      simpa [V] using hosc
    have habs : 0 ≤ |curvature (m + j) ^ 2 - curvature r ^ 2| :=
      abs_nonneg _
    nlinarith
  have hbudget :
      (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
        (n - m + 1 : ℝ) * (2 * V) ^ 2 := by
    calc
      (∑ j in Finset.range (n - m + 1),
          |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
        ∑ j in Finset.range (n - m + 1), (2 * V) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact hpoint j hj
      _ = (n - m + 1 : ℝ) * (2 * V) ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_sub hmn]
  have hlength :=
    finiteCurvatureEnergy_finite_interval_total_variation_sq_le_length_mul_quadratic_variation
      curvature m n hmn
  have hlength' :
      V ^ 2 ≤ (n - m : ℝ) *
        (∑ i in Finset.range (n - m),
          |curvature (m + i + 1) ^ 2 -
            curvature (m + i) ^ 2| ^ 2) := by
    simpa [V] using hlength
  calc
    (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
      (n - m + 1 : ℝ) * (2 * V) ^ 2 := hbudget
    _ = (4 * (n - m + 1 : ℝ)) * V ^ 2 := by ring
    _ ≤ (4 * (n - m + 1 : ℝ)) *
        ((n - m : ℝ) *
          (∑ i in Finset.range (n - m),
            |curvature (m + i + 1) ^ 2 -
              curvature (m + i) ^ 2| ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hlength'
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
    _ = (4 * (n - m + 1 : ℝ) * (n - m : ℝ)) *
        (∑ i in Finset.range (n - m),
          |curvature (m + i + 1) ^ 2 -
            curvature (m + i) ^ 2| ^ 2) := by ring


/-- Total variation of the squared-curvature energy is additive when
a finite observation interval is split at an intermediate time.
The absolute energy increments in the two adjacent subintervals
partition the increments of the full interval exactly.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered finite endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_total_variation_additive
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      |curvature (m + j + 1) ^ 2 -
        curvature (m + j) ^ 2|) =
      (∑ j in Finset.range (k - m),
        |curvature (m + j + 1) ^ 2 -
          curvature (m + j) ^ 2|) +
      (∑ j in Finset.range (n - k),
        |curvature (k + j + 1) ^ 2 -
          curvature (k + j) ^ 2|) := by
  have hlen : n - m = (k - m) + (n - k) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : m + (k - m + j) = k + j := by omega
  rw [hidx]



/-- On a finite interval where squared curvature energy is
nondecreasing at every adjacent step, its total variation is exactly
the endpoint energy increase. Thus no intermediate oscillation
budget remains beyond the net change.

**Assumptions:** an arbitrary real-valued curvature trajectory,
natural-number endpoints s ≤ t, and pointwise nondecrease of squared
curvature energy at every step in the interval. No update law or
strict monotonicity is assumed. -/
theorem finiteCurvatureEnergy_finite_interval_monotone_total_variation_eq_endpoint_gap
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t)
    (hmono : ∀ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) =
      curvature t ^ 2 - curvature s ^ 2 := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) =
        f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  calc
    (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2|) =
      ∑ j in Finset.range (t - s), (f (j + 1) - f j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hstep := hmono j hj
        simp only [f]
        rw [abs_of_nonneg (sub_nonneg.mpr hstep)]
        congr 2
    _ = f (t - s) - f 0 := htel (t - s)
    _ = curvature t ^ 2 - curvature s ^ 2 := by
        simp [f, Nat.add_sub_of_le hst]


/-- On a finite interval where squared curvature energy is
nonincreasing at every adjacent step, its total variation is exactly
the absolute endpoint energy decrease. This is the decreasing
counterpart of the monotone total-variation identity and requires no
strictness or update-law assumption.

**Assumptions:** an arbitrary real-valued curvature trajectory,
natural-number endpoints s ≤ t, and pointwise nonincrease of squared
curvature energy at every step in the interval. -/
theorem finiteCurvatureEnergy_finite_interval_nonincreasing_total_variation_eq_endpoint_gap
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t)
    (hmono : ∀ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) =
      |curvature t ^ 2 - curvature s ^ 2| := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f j - f (j + 1))) =
        f 0 - f q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hdecrease : f (t - s) ≤ f 0 := by
    have hsum : 0 ≤
        ∑ j in Finset.range (t - s), (f j - f (j + 1)) := by
      apply Finset.sum_nonneg
      intro j hj
      exact sub_nonneg.mpr (hmono j hj)
    rw [htel] at hsum
    linarith
  calc
    (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2|) =
      ∑ j in Finset.range (t - s), (f j - f (j + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hstep := hmono j hj
        simp only [f]
        rw [abs_of_nonpos (sub_nonpos.mpr hstep)]
        ring
    _ = f 0 - f (t - s) := htel (t - s)
    _ = |curvature t ^ 2 - curvature s ^ 2| := by
      rw [abs_of_nonpos]
      · simp [f, Nat.add_sub_of_le hst]
      · have hstep : curvature t ^ 2 ≤ curvature s ^ 2 := by
          simpa [f, Nat.add_sub_of_le hst] using hdecrease
        exact sub_nonpos.mpr hstep


/-- The total variation of squared-curvature energy on a finite
interval dominates the absolute net energy change between its
endpoints. This is the finite path-length bound: intermediate
oscillations can increase total variation, but cannot reduce it below
the endpoint displacement.

**Assumptions:** an arbitrary real-valued curvature trajectory on
natural-number time and ordered endpoints s ≤ t. No update law,
monotonicity, or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    |curvature t ^ 2 - curvature s ^ 2| ≤
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) =
        f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  calc
    |curvature t ^ 2 - curvature s ^ 2| =
        |∑ j in Finset.range (t - s), (f (j + 1) - f j)| := by
          rw [htel]
          simp [f, Nat.add_sub_of_le hst]
    _ ≤ ∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 -
            curvature (s + j) ^ 2| := by
          simpa [f] using
            (Finset.abs_sum_le_sum_abs
              (fun j => f (j + 1) - f j) (Finset.range (t - s)))


/--
The energy difference between any two observation times in a finite
window is bounded by the total variation budget of the entire window.
Unlike an estimate anchored at the initial time, this controls the
full pairwise oscillation and is independent of the ordering of the
two selected times.

**Assumptions:** an arbitrary real-valued curvature trajectory and
finite endpoints satisfying s ≤ u ≤ t and s ≤ v ≤ t. No update law,
monotonicity, or sign condition is required.
-/
theorem finiteCurvatureEnergy_finite_window_pairwise_oscillation_le_global_total_variation
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (hsv : s ≤ v)
    (hut : u ≤ t) (hvt : v ≤ t) :
    |curvature v ^ 2 - curvature u ^ 2| ≤
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| := by
  by_cases huv : u ≤ v
  · have hgap :=
      finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
        curvature u v huv
    have hbudget :=
      finiteCurvatureEnergy_finite_interval_total_variation_subinterval_le
        curvature s u v t hsu huv hvt
    exact le_trans (by simpa [abs_sub_comm] using hgap) hbudget
  · have hvu : v ≤ u := by omega
    have hgap :=
      finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
        curvature v u hvu
    have hbudget :=
      finiteCurvatureEnergy_finite_interval_total_variation_subinterval_le
        curvature s v u t hsv hvu hut
    exact le_trans (by simpa [abs_sub_comm] using hgap) hbudget


/-- The squared endpoint energy displacement on a finite interval is
bounded by the interval length times the quadratic variation of the
squared-curvature energy. This is a direct endpoint stability estimate:
it combines the path-length lower bound with the finite
Cauchy--Schwarz bound, and is sharper than an estimate through the
square of total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_interval_endpoint_gap_sq_le_length_mul_quadratic_variation
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    |curvature t ^ 2 - curvature s ^ 2| ^ 2 ≤
      (t - s : ℝ) *
        (∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 -
            curvature (s + j) ^ 2| ^ 2) := by
  let gap : ℝ := |curvature t ^ 2 - curvature s ^ 2|
  let variation : ℝ :=
    ∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|
  have hgap_nonneg : 0 ≤ gap := by
    exact abs_nonneg _
  have hvariation_nonneg : 0 ≤ variation := by
    dsimp [variation]
    exact Finset.sum_nonneg fun j hj => abs_nonneg _
  have hgap_le : gap ≤ variation := by
    simpa [gap, variation] using
      finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
        curvature s t hst
  have hvariation_sq :
      variation ^ 2 ≤
        (t - s : ℝ) *
          (∑ j in Finset.range (t - s),
            |curvature (s + j + 1) ^ 2 -
              curvature (s + j) ^ 2| ^ 2) := by
    simpa [variation] using
      finiteCurvatureEnergy_finite_interval_total_variation_sq_le_length_mul_quadratic_variation
        curvature s t hst
  calc
    gap ^ 2 ≤ variation ^ 2 := by
      nlinarith
    _ ≤ (t - s : ℝ) *
          (∑ j in Finset.range (t - s),
            |curvature (s + j + 1) ^ 2 -
              curvature (s + j) ^ 2| ^ 2) := hvariation_sq


/-- On any finite window, the squared energy gap between two
interior times is bounded by the local interval length times the
quadratic variation budget of the entire window. Thus the full-window
budget controls every subinterval with its own sharp length factor,
rather than only controlling the two outer endpoints.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign condition is required. -/
theorem finiteCurvatureEnergy_finite_window_pairwise_endpoint_gap_sq_le_global_quadratic_variation
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    |curvature v ^ 2 - curvature u ^ 2| ^ 2 ≤
      (v - u : ℝ) *
        (∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 -
            curvature (s + j) ^ 2| ^ 2) := by
  have hlocal :=
    finiteCurvatureEnergy_finite_interval_endpoint_gap_sq_le_length_mul_quadratic_variation
      curvature u v huv
  have hsub :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_subinterval_le
      curvature s u v t hsu huv hvt
  have hlength : 0 ≤ (v - u : ℝ) := by
    exact_mod_cast Nat.zero_le (v - u)
  have hbudget := mul_le_mul_of_nonneg_left hsub hlength
  exact le_trans hlocal hbudget



/--
The total variation of squared-curvature energy on a finite interval
equals the absolute endpoint energy gap if and only if the energy
profile is monotone in one direction throughout the interval. This
characterizes exactly when the finite path-length lower bound is
saturated, allowing either nondecreasing or nonincreasing evolution.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law or sign
restriction on the curvature is required.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_eq_endpoint_gap_iff_monotone
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) =
      |curvature t ^ 2 - curvature s ^ 2| ↔
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) ∨
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) =
        f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hgap : f (t - s) - f 0 =
      curvature t ^ 2 - curvature s ^ 2 := by
    simp [f, Nat.add_sub_of_le hst]
  constructor
  · intro hvariation
    have hsign_gap := hgap
    by_cases hnonneg : 0 ≤ curvature t ^ 2 - curvature s ^ 2
    · left
      have hsign : 0 ≤ f (t - s) - f 0 := by
        rw [hgap]
        exact hnonneg
      have hvarf :
          (∑ j in Finset.range (t - s), |f (j + 1) - f j|) =
            |f (t - s) - f 0| := by
        simpa [f, Nat.add_assoc, Nat.add_sub_of_le hst] using hvariation
      have hzero :
          (∑ j in Finset.range (t - s),
            (|f (j + 1) - f j| - (f (j + 1) - f j))) = 0 := by
        rw [Finset.sum_sub_distrib, hvarf, htel,
          abs_of_nonneg hsign]
        ring
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => sub_nonneg.mpr (le_abs_self _))).mp hzero
      intro j hj
      have habs : |f (j + 1) - f j| = f (j + 1) - f j :=
        sub_eq_zero.mp (hterms j hj)
      have hstep : 0 ≤ f (j + 1) - f j := by
        simpa [habs] using abs_nonneg (f (j + 1) - f j)
      simpa [f, Nat.add_assoc] using hstep
    · right
      have hsign : f (t - s) - f 0 ≤ 0 := by
        rw [hgap]
        exact le_of_not_ge hnonneg
      have hvarf :
          (∑ j in Finset.range (t - s), |f (j + 1) - f j|) =
            |f (t - s) - f 0| := by
        simpa [f, Nat.add_assoc, Nat.add_sub_of_le hst] using hvariation
      have hzero :
          (∑ j in Finset.range (t - s),
            (|f (j + 1) - f j| + (f (j + 1) - f j))) = 0 := by
        rw [Finset.sum_add_distrib, hvarf, htel,
          abs_of_nonpos hsign]
        ring
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => by
            have h := neg_le_abs (f (j + 1) - f j)
            linarith)).mp hzero
      intro j hj
      have hstep :
          f (j + 1) - f j ≤ 0 := by
        have hterm := hterms j hj
        have habs :
            |f (j + 1) - f j| + (f (j + 1) - f j) = 0 := hterm
        have habs_nonneg := abs_nonneg (f (j + 1) - f j)
        linarith
      simpa [f, Nat.add_assoc] using hstep
  · intro hmono
    rcases hmono with hinc | hdec
    · have hidentity :=
        finiteCurvatureEnergy_finite_interval_monotone_total_variation_eq_endpoint_gap
          curvature s t hst hinc
      have hgap_nonneg : 0 ≤ curvature t ^ 2 - curvature s ^ 2 := by
        have hsum := Finset.sum_nonneg
          (fun j hj => sub_nonneg.mpr (hinc j hj))
        have hsumf :
            0 ≤ ∑ j in Finset.range (t - s), (f (j + 1) - f j) := by
          simpa [f, Nat.add_assoc] using hsum
        rw [htel] at hsumf
        simpa [f, Nat.add_sub_of_le hst] using hsumf
      calc
        (∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 -
            curvature (s + j) ^ 2|) =
          curvature t ^ 2 - curvature s ^ 2 := hidentity
        _ = |curvature t ^ 2 - curvature s ^ 2| :=
          (abs_of_nonneg hgap_nonneg).symm
    · exact
        finiteCurvatureEnergy_finite_interval_nonincreasing_total_variation_eq_endpoint_gap
          curvature s t hst hdec


/--
The aggregate squared excursion from any anchor in a finite window is
bounded directly by the window length times the window quadratic
variation, with no factor-four loss. The estimate follows by controlling
each anchor-to-time displacement with the sharp pairwise endpoint
bound before summing over the observation window.

**Assumptions:** an arbitrary real-valued curvature trajectory,
finite endpoints m ≤ n, and an anchor r in [m,n]. No update law,
monotonicity, or sign condition is required.
-/
theorem finiteCurvatureEnergy_finite_window_arbitrary_anchor_cumulative_squared_excursion_le_length_count_quadratic_variation
    (curvature : ℕ → ℝ) (m n r : ℕ)
    (hmn : m ≤ n) (hmr : m ≤ r) (hrn : r ≤ n) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
    ((n - m + 1 : ℝ) * (n - m : ℝ)) *
      (∑ i in Finset.range (n - m),
        |curvature (m + i + 1) ^ 2 -
          curvature (m + i) ^ 2| ^ 2) := by
  let Q : ℝ :=
    ∑ i in Finset.range (n - m),
      |curvature (m + i + 1) ^ 2 -
        curvature (m + i) ^ 2| ^ 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have hpoint :
      ∀ j ∈ Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2 ≤
          (n - m : ℝ) * Q := by
    intro j hj
    have hjle : j ≤ n - m := by
      have := Finset.mem_range.mp hj
      omega
    by_cases hleft : m + j ≤ r
    · have hpair :=
        finiteCurvatureEnergy_finite_window_pairwise_endpoint_gap_sq_le_global_quadratic_variation
          curvature m (m + j) r n (by omega) hleft hrn
      have hdist : (r - (m + j) : ℝ) ≤ (n - m : ℝ) := by
        exact_mod_cast (show r - (m + j) ≤ n - m by omega)
      have hscale := mul_le_mul_of_nonneg_right hdist hQ
      have hlocal :
          |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2 ≤
            (r - (m + j) : ℝ) * Q := by
        simpa [Q, abs_sub_comm] using hpair
      exact le_trans hlocal hscale
    · have hright : r ≤ m + j := by omega
      have hpair :=
        finiteCurvatureEnergy_finite_window_pairwise_endpoint_gap_sq_le_global_quadratic_variation
          curvature m r (m + j) n hmr hright (by omega)
      have hdist : (m + j - r : ℝ) ≤ (n - m : ℝ) := by
        exact_mod_cast (show m + j - r ≤ n - m by omega)
      have hscale := mul_le_mul_of_nonneg_right hdist hQ
      have hlocal :
          |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2 ≤
            (m + j - r : ℝ) * Q := by
        simpa [Q] using hpair
      exact le_trans hlocal hscale
  calc
    (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - curvature r ^ 2| ^ 2) ≤
      ∑ j in Finset.range (n - m + 1), ((n - m : ℝ) * Q) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpoint j hj
    _ = (n - m + 1 : ℝ) * ((n - m : ℝ) * Q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast [Nat.cast_sub hmn]
        ring
    _ = ((n - m + 1 : ℝ) * (n - m : ℝ)) * Q := by ring


/--
Changing the reference energy level on a finite observation window
obeys an exact quadratic translation law. The change in the aggregate
squared excursion is the sum of a linear cross term and a quadratic
offset term, so the dependence on the chosen anchor is completely
quantified rather than merely bounded.

**Assumptions:** an arbitrary real-valued curvature trajectory,
natural-number window endpoints m ≤ n, and two arbitrary real anchor
levels a and b. No update law, monotonicity, or sign condition is
required.
-/
theorem finiteCurvatureEnergy_finite_window_anchor_shift_squared_excursion_identity
    (curvature : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (a b : ℝ) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - a| ^ 2) =
      (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 - b| ^ 2) +
      2 * (b - a) *
        (∑ j in Finset.range (n - m + 1),
          (curvature (m + j) ^ 2 - b)) +
      (n - m + 1 : ℝ) * (b - a) ^ 2 := by
  classical
  let N := n - m + 1
  have hpoint :
      ∀ j ∈ Finset.range N,
        |curvature (m + j) ^ 2 - a| ^ 2 =
          |curvature (m + j) ^ 2 - b| ^ 2 +
            2 * (b - a) * (curvature (m + j) ^ 2 - b) +
            (b - a) ^ 2 := by
    intro j hj
    rw [sq_abs, sq_abs]
    ring
  calc
    (∑ j in Finset.range N,
        |curvature (m + j) ^ 2 - a| ^ 2) =
      ∑ j in Finset.range N,
        (|curvature (m + j) ^ 2 - b| ^ 2 +
          2 * (b - a) * (curvature (m + j) ^ 2 - b) +
          (b - a) ^ 2) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hpoint j hj
    _ =
      (∑ j in Finset.range N,
        |curvature (m + j) ^ 2 - b| ^ 2) +
      (∑ j in Finset.range N,
        2 * (b - a) * (curvature (m + j) ^ 2 - b)) +
      (∑ _j in Finset.range N, (b - a) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ =
      (∑ j in Finset.range N,
        |curvature (m + j) ^ 2 - b| ^ 2) +
      2 * (b - a) *
        (∑ j in Finset.range N,
          (curvature (m + j) ^ 2 - b)) +
      (n - m + 1 : ℝ) * (b - a) ^ 2 := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [N]
          push_cast [Nat.cast_sub hmn]
          ring


/--
The arithmetic mean of the squared-curvature energy samples is the
unique anchor minimizing the aggregate squared excursion on a finite
window. More precisely, the objective at any anchor equals its value
at the mean plus the window cardinality times the squared distance
from that anchor to the mean.

**Assumptions:** an arbitrary real-valued curvature trajectory and
finite natural-number endpoints m ≤ n. No evolution law,
monotonicity, or sign condition is required.
-/
theorem finiteCurvatureEnergy_finite_window_squared_excursion_minimized_iff_anchor_is_mean
    (curvature : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (a : ℝ) :
    (∑ j in Finset.range (n - m + 1),
      |curvature (m + j) ^ 2 - a| ^ 2) =
      (∑ j in Finset.range (n - m + 1),
        |curvature (m + j) ^ 2 -
          ((∑ j in Finset.range (n - m + 1),
              curvature (m + j) ^ 2) / (n - m + 1 : ℝ))| ^ 2) +
      (n - m + 1 : ℝ) *
        (a - (∑ j in Finset.range (n - m + 1),
          curvature (m + j) ^ 2) / (n - m + 1 : ℝ)) ^ 2 := by
  classical
  let N : ℝ := (n - m + 1 : ℝ)
  let μ : ℝ :=
    (∑ j in Finset.range (n - m + 1),
      curvature (m + j) ^ 2) / N
  have hN : N ≠ 0 := by
    have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp [N]
    linarith
  have hcenter :
      (∑ j in Finset.range (n - m + 1),
        (curvature (m + j) ^ 2 - μ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hconst :
        (∑ _j in Finset.range (n - m + 1), μ) = N * μ := by
      simp [N, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub hmn]
    rw [hconst]
    dsimp [μ]
    field_simp [hN]
  have hidentity :=
    finiteCurvatureEnergy_finite_window_anchor_shift_squared_excursion_identity
      curvature m n hmn a μ
  rw [hcenter] at hidentity
  have hsq : (μ - a) ^ 2 = (a - μ) ^ 2 := by ring
  simpa [N, μ, sq_abs, hsq] using hidentity


/--
The total variation of squared-curvature energy on a finite interval
splits exactly into its positive and negative increments. Each part is
also determined by the total variation and the signed endpoint energy
change: positive variation is half their sum, while negative variation
is half their difference.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
      ((∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) +
        (curvature t ^ 2 - curvature s ^ 2)) / 2 ∧
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
      ((∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) -
        (curvature t ^ 2 - curvature s ^ 2)) / 2 := by
  let f : ℕ → ℝ := fun j => curvature (s + j) ^ 2
  have htel : ∀ q : ℕ,
      (∑ j in Finset.range q, (f (j + 1) - f j)) = f q - f 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hnet :
      (∑ j in Finset.range (t - s),
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) =
        curvature t ^ 2 - curvature s ^ 2 := by
    simpa [f, Nat.add_assoc, Nat.add_sub_of_le hst] using htel (t - s)
  constructor
  · calc
      (∑ j in Finset.range (t - s),
          (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
        (∑ j in Finset.range (t - s),
          (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2))) / 2 := by
              rw [← Finset.sum_div]
      _ =
        ((∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) +
          (∑ j in Finset.range (t - s),
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2))) / 2 := by
              rw [Finset.sum_add_distrib]
      _ = _ := by rw [hnet]
  · calc
      (∑ j in Finset.range (t - s),
          (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
        (∑ j in Finset.range (t - s),
          (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2))) / 2 := by
              rw [← Finset.sum_div]
      _ =
        ((∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) -
          (∑ j in Finset.range (t - s),
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2))) / 2 := by
              rw [Finset.sum_sub_distrib]
      _ = _ := by rw [hnet]


/--
The smaller of the positive and negative squared-curvature variation
budgets is exactly half the excess of total variation over the
absolute endpoint energy displacement. This isolates the amount of
variation that must be paired with an opposite-direction increment.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    min
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2)
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
      ((∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) -
        |curvature t ^ 2 - curvature s ^ 2|) / 2 := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let total : ℝ := ∑ j in Finset.range (t - s),
    |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
  let net : ℝ := curvature t ^ 2 - curvature s ^ 2
  have hparts :
      positive = (total + net) / 2 ∧
        negative = (total - net) / 2 := by
    simpa [positive, negative, total, net] using
      finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
        curvature s t hst
  change min positive negative = (total - |net|) / 2
  rcases hparts with ⟨hpositive, hnegative⟩
  by_cases hnet : 0 ≤ net
  · have horder : negative ≤ positive := by
      rw [hpositive, hnegative]
      exact (div_le_div_right (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hnet])
    rw [min_eq_right horder, hnegative, abs_of_nonneg hnet]
  · have hnet' : net ≤ 0 := le_of_not_ge hnet
    have horder : positive ≤ negative := by
      rw [hpositive, hnegative]
      exact (div_le_div_right (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hnet'])
    rw [min_eq_left horder, hpositive, abs_of_nonpos hnet']
    ring



/--
The positive and negative parts of squared-curvature energy variation
are each additive under a split of a finite observation interval.
Thus the two directional variation ledgers compose independently,
without relying on cancellation between them.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered finite endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign condition is required.
-/
theorem finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| +
        (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) =
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| +
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) +
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| +
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) ∧
    (∑ j in Finset.range (n - m),
      (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| -
        (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) =
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| -
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) +
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| -
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) := by
  have hlen : n - m = (k - m) + (n - k) := by omega
  have hsplit (g : ℕ → ℝ) :
      (∑ j in Finset.range (n - m), g (m + j)) =
        (∑ j in Finset.range (k - m), g (m + j)) +
        (∑ j in Finset.range (n - k), g (k + j)) := by
    rw [hlen, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hidx : m + (k - m + j) = k + j := by omega
    rw [hidx]
  constructor
  · simpa [Nat.add_assoc] using
      hsplit (fun i =>
        (|curvature (i + 1) ^ 2 - curvature i ^ 2| +
          (curvature (i + 1) ^ 2 - curvature i ^ 2)) / 2)
  · simpa [Nat.add_assoc] using
      hsplit (fun i =>
        (|curvature (i + 1) ^ 2 - curvature i ^ 2| -
          (curvature (i + 1) ^ 2 - curvature i ^ 2)) / 2)


/--
The positive directional variation vanishes exactly when squared
curvature energy is nonincreasing at every step; the negative
directional variation vanishes exactly when it is nondecreasing.
This identifies the two one-sided variation ledgers separately,
rather than inferring monotonicity only from total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, strict
monotonicity, or sign restriction on curvature is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_zero_iff_opposite_monotonicity
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    ((∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) = 0 ↔
      ∀ j ∈ Finset.range (t - s),
        curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∧
    ((∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) = 0 ↔
      ∀ j ∈ Finset.range (t - s),
        curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) := by
  constructor
  · constructor
    · intro hzero j hj
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => by
            apply div_nonneg
            · have hd := neg_le_abs
                (curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2)
              linarith
            · norm_num)).mp hzero
      have hterm := hterms j hj
      have habs :
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2) = 0 := by
        linarith
      have hstep :
          curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2 ≤ 0 := by
        have hle := le_abs_self
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
        linarith
      linarith
    · intro hdecreasing
      apply Finset.sum_eq_zero
      intro j hj
      have hstep :
          curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2 ≤ 0 := by
        exact sub_nonpos.mpr (hdecreasing j hj)
      rw [abs_of_nonpos hstep]
      ring
  · constructor
    · intro hzero j hj
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => by
            apply div_nonneg
            · have hd := le_abs_self
                (curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2)
              linarith
            · norm_num)).mp hzero
      have hterm := hterms j hj
      have habs :
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
            (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2) = 0 := by
        linarith
      have hstep :
          0 ≤ curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2 := by
        have hle := neg_le_abs
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
        linarith
      linarith
    · intro hincreasing
      apply Finset.sum_eq_zero
      intro j hj
      have hstep :
          0 ≤ curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2 := by
        exact sub_nonneg.mpr (hincreasing j hj)
      rw [abs_of_nonneg hstep]
      ring


/--
The positive and negative directional variations of squared-curvature
energy form an exact signed-and-unsigned balance: their difference is
the endpoint energy change, while their sum is the total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign restriction on curvature is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_balance
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    let positiveVariation : ℝ :=
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
    let negativeVariation : ℝ :=
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
    let totalVariation : ℝ :=
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
    positiveVariation - negativeVariation =
        curvature t ^ 2 - curvature s ^ 2 ∧
      positiveVariation + negativeVariation = totalVariation := by
  dsimp
  have h :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
      curvature s t hst
  constructor <;> linarith [h.1, h.2]


/--
Both one-sided variation ledgers of squared-curvature energy are
monotone under restriction to a subinterval. In particular, neither
positive nor negative variation on a subwindow can exceed its value
on the containing window, even when the trajectory oscillates.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_le
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (v - u),
      (|curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| +
        (curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2)) / 2) ≤
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 ∧
    (∑ j in Finset.range (v - u),
      (|curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| -
        (curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2)) / 2) ≤
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 := by
  have hst :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature u v t huv hvt
  have hpos (a b : ℕ) :
      0 ≤ ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2 := by
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := neg_le_abs
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hneg (a b : ℕ) :
      0 ≤ ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2 := by
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := le_abs_self
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  constructor
  · rw [hst.1, hut.1]
    have hp := hpos s u
    have hsuf := hpos v t
    linarith
  · rw [hst.2, hut.2]
    have hp := hneg s u
    have hsuf := hneg v t
    linarith



/--
The positive and negative directional variations on a subinterval are
strictly smaller than their corresponding variations on the containing
interval exactly when the omitted prefix and suffix carry a positive
amount of that directional variation. This gives a precise criterion
for strictness in the subinterval monotonicity theorem, separately for
upward and downward energy changes.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_strict_iff_omitted_variation_positive
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    ((∑ j in Finset.range (v - u),
        (|curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| +
          (curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2)) / 2) <
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 ↔
      (∑ j in Finset.range (u - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) +
      (∑ j in Finset.range (t - v),
        (|curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2| +
          (curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2)) / 2) > 0) ∧
    ((∑ j in Finset.range (v - u),
        (|curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| -
          (curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2)) / 2) <
      ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 ↔
      (∑ j in Finset.range (u - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) +
      (∑ j in Finset.range (t - v),
        (|curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2| -
          (curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2)) / 2) > 0) := by
  have hst :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature u v t huv hvt
  constructor
  · rw [hst.1, hut.1]
    constructor <;> intro h <;> nlinarith
  · rw [hst.2, hut.2]
    constructor <;> intro h <;> nlinarith




/--
The total variation on a finite subinterval is strictly smaller than
the total variation on its containing interval exactly when the
omitted prefix and suffix together carry positive variation. This
gives a necessary-and-sufficient strictness criterion for restriction,
without requiring monotonicity or a sign condition.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_subinterval_strict_iff_omitted_variation_positive
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (v - u),
      |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2|) <
      (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) ↔
    (∑ j in Finset.range (u - s),
      |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) +
    (∑ j in Finset.range (t - v),
      |curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2|) > 0 := by
  let V : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2|
  change V u v < V s t ↔ V s u + V v t > 0
  have hst :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature u v t huv hvt
  have hdecomp : V s t = V s u + V u v + V v t := by
    dsimp [V] at hst hut ⊢
    rw [hst, hut]
    ring
  constructor
  · intro h
    have hp : 0 ≤ V s u :=
      Finset.sum_nonneg fun j hj => abs_nonneg _
    have hs : 0 ≤ V v t :=
      Finset.sum_nonneg fun j hj => abs_nonneg _
    linarith
  · intro h
    linarith



/--
Restriction of squared-curvature total variation preserves the full
interval value exactly when every omitted step has zero energy
increment. Thus equality is characterized pointwise on both the
omitted prefix and suffix, not merely by an aggregate cancellation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_subinterval_eq_iff_omitted_energy_steps_constant
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (v - u),
      |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2|) =
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| ↔
    (∀ j ∈ Finset.range (u - s),
      curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
    (∀ j ∈ Finset.range (t - v),
      curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2) := by
  let V : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2|
  change V u v = V s t ↔
    (∀ j ∈ Finset.range (u - s),
      curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
    (∀ j ∈ Finset.range (t - v),
      curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2)
  have hst :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature u v t huv hvt
  have hdecomp : V s t = V s u + V u v + V v t := by
    dsimp [V] at hst hut ⊢
    rw [hst, hut]
    ring
  have hprefix : 0 ≤ V s u := by
    dsimp [V]
    apply Finset.sum_nonneg
    intro j hj
    exact abs_nonneg _
  have hsuffix : 0 ≤ V v t := by
    dsimp [V]
    apply Finset.sum_nonneg
    intro j hj
    exact abs_nonneg _
  constructor
  · intro heq
    have hzero : V s u + V v t = 0 := by linarith [hdecomp]
    have hpzero : V s u = 0 := by linarith
    have hszero : V v t = 0 := by linarith
    constructor
    · intro j hj
      have hterms := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => abs_nonneg
          (curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2))).mp hpzero
      have habs := hterms j hj
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · intro j hj
      have hterms := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => abs_nonneg
          (curvature (v + i + 1) ^ 2 - curvature (v + i) ^ 2))).mp hszero
      have habs := hterms j hj
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro ⟨hprefixZero, hsuffixZero⟩
    have hpzero : V s u = 0 := by
      dsimp [V]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hprefixZero j hj]
      simp
    have hszero : V v t = 0 := by
      dsimp [V]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsuffixZero j hj]
      simp
    linarith [hdecomp]


/--
The positive and negative variation budgets are both nonzero precisely
when the finite energy trajectory contains, respectively, an increasing
step and a decreasing step. This detects genuine two-directional
oscillation from the two Jordan variation ledgers.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ t. No update law, monotonicity,
or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_positive_iff_opposite_step_exists
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    ((∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) > 0 ↔
      ∃ j ∈ Finset.range (t - s),
        curvature (s + j) ^ 2 < curvature (s + j + 1) ^ 2) ∧
    ((∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) > 0 ↔
      ∃ j ∈ Finset.range (t - s),
        curvature (s + j + 1) ^ 2 < curvature (s + j) ^ 2) := by
  have hzero :=
    finiteCurvatureEnergy_finite_interval_directional_variation_zero_iff_opposite_monotonicity
      curvature s t hst
  have hpos_nonneg :
      0 ≤ ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 := by
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hd := neg_le_abs
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hneg_nonneg :
      0 ≤ ∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2 := by
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hd := le_abs_self
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  constructor
  · constructor
    · intro hpositive
      by_contra hno
      push_neg at hno
      have hmono : ∀ j ∈ Finset.range (t - s),
          curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2 := by
        intro j hj
        exact hno j hj
      have hz := (hzero.1).2 hmono
      linarith
    · rintro ⟨j, hj, hstep⟩
      have hnonzero :
          (∑ i in Finset.range (t - s),
            (|curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2| +
              (curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2)) / 2) ≠ 0 := by
        intro hz
        have hmono := (hzero.1).1 hz
        have := hmono j hj
        nlinarith
      exact lt_of_le_of_ne hpos_nonneg (Ne.symm hnonzero)
  · constructor
    · intro hpositive
      by_contra hno
      push_neg at hno
      have hmono : ∀ j ∈ Finset.range (t - s),
          curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2 := by
        intro j hj
        exact hno j hj
      have hz := (hzero.2).2 hmono
      linarith
    · rintro ⟨j, hj, hstep⟩
      have hnonzero :
          (∑ i in Finset.range (t - s),
            (|curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2| -
              (curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2)) / 2) ≠ 0 := by
        intro hz
        have hmono := (hzero.2).1 hz
        have := hmono j hj
        nlinarith
      exact lt_of_le_of_ne hneg_nonneg (Ne.symm hnonzero)




/--
Restriction of the positive and negative directional variation
ledgers to a subinterval preserves each full-interval ledger exactly
iff the omitted prefix and suffix contribute zero to that same
directional budget. Unlike total-variation equality, the two
conditions distinguish the absence of upward and downward energy
changes separately.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_eq_iff_omitted_directional_budget_zero
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     (P u v = P s t ↔ P s u + P v t = 0) ∧
     (N u v = N s t ↔ N s u + N v t = 0)) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  change (P u v = P s t ↔ P s u + P v t = 0) ∧
    (N u v = N s t ↔ N s u + N v t = 0)
  have hst :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature u v t huv hvt
  have hdecompP : P s t = P s u + P u v + P v t := by
    dsimp [P] at hst hut ⊢
    rw [hst.1, hut.1]
    ring
  have hdecompN : N s t = N s u + N u v + N v t := by
    dsimp [N] at hst hut ⊢
    rw [hst.2, hut.2]
    ring
  constructor
  · constructor
    · intro heq
      have hzero : P s u + P v t = 0 := by
        linarith [hdecompP, heq]
      exact hzero
    · intro hzero
      rw [hdecompP]
      linarith
  · constructor
    · intro heq
      have hzero : N s u + N v t = 0 := by
        linarith [hdecompN, heq]
      exact hzero
    · intro hzero
      rw [hdecompN]
      linarith



/--
Quadratic variation of squared-curvature energy on a subinterval
equals that on its containing interval exactly when every omitted
prefix and suffix energy increment vanishes. The criterion is
pointwise: no cancellation between omitted steps is possible because
each quadratic contribution is nonnegative.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law or
monotonicity assumption is required.
-/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_subinterval_eq_iff_omitted_energy_steps_constant
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let Q : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        |curvature (a + j + 1) ^ 2 -
          curvature (a + j) ^ 2| ^ 2
     (Q u v = Q s t ↔
       (∀ j ∈ Finset.range (u - s),
          curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
       (∀ j ∈ Finset.range (t - v),
          curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2))) := by
  let Q : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 -
        curvature (a + j) ^ 2| ^ 2
  change Q u v = Q s t ↔
    (∀ j ∈ Finset.range (u - s),
      curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
    (∀ j ∈ Finset.range (t - v),
      curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2)
  have hst :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature u v t huv hvt
  have hdecomp : Q s t = Q s u + Q u v + Q v t := by
    dsimp [Q] at hst hut ⊢
    rw [hst, hut]
    ring
  have hprefix : 0 ≤ Q s u := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro j hj
    exact sq_nonneg _
  have hsuffix : 0 ≤ Q v t := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro j hj
    exact sq_nonneg _
  constructor
  · intro heq
    have hpzero : Q s u = 0 := by linarith [hdecomp]
    have hszero : Q v t = 0 := by linarith [hdecomp]
    constructor
    · intro j hj
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => sq_nonneg
            (|curvature (s + i + 1) ^ 2 -
              curvature (s + i) ^ 2|))).mp hpzero
      have hterm := hterms j hj
      have habs : |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2| = 0 := by
        nlinarith [hterm]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · intro j hj
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => sq_nonneg
            (|curvature (v + i + 1) ^ 2 -
              curvature (v + i) ^ 2|))).mp hszero
      have hterm := hterms j hj
      have habs : |curvature (v + j + 1) ^ 2 -
          curvature (v + j) ^ 2| = 0 := by
        nlinarith [hterm]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro ⟨hprefixZero, hsuffixZero⟩
    have hpzero : Q s u = 0 := by
      dsimp [Q]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hprefixZero j hj]
      simp
    have hszero : Q v t = 0 := by
      dsimp [Q]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsuffixZero j hj]
      simp
    linarith [hdecomp]


/--
Quadratic variation of squared-curvature energy on a subinterval is
strictly smaller than on its containing interval exactly when the
omitted prefix and suffix have a positive combined quadratic
variation. This gives a strictness criterion without requiring
monotonicity or a sign condition.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_quadratic_variation_subinterval_strict_iff_omitted_variation_positive
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let Q : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        |curvature (a + j + 1) ^ 2 -
          curvature (a + j) ^ 2| ^ 2
     Q u v < Q s t ↔ Q s u + Q v t > 0) := by
  let Q : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 -
        curvature (a + j) ^ 2| ^ 2
  change Q u v < Q s t ↔ Q s u + Q v t > 0
  have hst :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hut :=
    finiteCurvatureEnergy_finite_interval_quadratic_variation_additive
      curvature u v t huv hvt
  have hdecomp : Q s t = Q s u + Q u v + Q v t := by
    dsimp [Q] at hst hut ⊢
    rw [hst, hut]
    ring
  have hprefix : 0 ≤ Q s u := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro j hj
    exact sq_nonneg _
  have hsuffix : 0 ≤ Q v t := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro j hj
    exact sq_nonneg _
  constructor
  · intro h
    linarith [hdecomp]
  · intro h
    linarith [hdecomp]



/--
The total variation of squared-curvature energy on a finite interval
decomposes exactly into the contributions of a prefix, a middle
subinterval, and a suffix. The identity is independent of the signs
and ordering of the energy increments, so oscillations in distinct
blocks cannot cancel one another in the variation budget.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_three_block_decomposition
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 -
        curvature (s + j) ^ 2|) =
      (∑ j in Finset.range (u - s),
        |curvature (s + j + 1) ^ 2 -
          curvature (s + j) ^ 2|) +
      (∑ j in Finset.range (v - u),
        |curvature (u + j + 1) ^ 2 -
          curvature (u + j) ^ 2|) +
      (∑ j in Finset.range (t - v),
        |curvature (v + j + 1) ^ 2 -
          curvature (v + j) ^ 2|) := by
  have hleft :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hright :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature u v t huv hvt
  rw [hleft, hright]
  ring


/--
The positive and negative directional variation ledgers on a finite
subinterval equal their values on the containing interval exactly
when the corresponding omitted prefix and suffix budgets both vanish.
This separates the two directions: cancellation between positive and
negative energy increments cannot conceal omitted variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_eq_iff_omitted_directional_budgets_zero
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     (P u v = P s t ↔ P s u + P v t = 0) ∧
     (N u v = N s t ↔ N s u + N v t = 0)) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  change (P u v = P s t ↔ P s u + P v t = 0) ∧
    (N u v = N s t ↔ N s u + N v t = 0)
  have hP :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hN :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature u v t huv hvt
  have hPdecomp : P s t = P s u + P u v + P v t := by
    dsimp [P] at hP hN ⊢
    rw [hP.1, hN.1]
    ring
  have hNdecomp : N s t = N s u + N u v + N v t := by
    dsimp [N] at hP hN ⊢
    rw [hP.2, hN.2]
    ring
  have hPprefix : 0 ≤ P s u := by
    dsimp [P]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := neg_le_abs
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hPsuffix : 0 ≤ P v t := by
    dsimp [P]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := neg_le_abs
        (curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2)
      linarith
    · norm_num
  have hNprefix : 0 ≤ N s u := by
    dsimp [N]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := le_abs_self
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hNsuffix : 0 ≤ N v t := by
    dsimp [N]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := le_abs_self
        (curvature (v + j + 1) ^ 2 - curvature (v + j) ^ 2)
      linarith
    · norm_num
  constructor
  · constructor
    · intro heq
      linarith [hPdecomp]
    · intro h
      linarith [hPdecomp]
  · constructor
    · intro heq
      linarith [hNdecomp]
    · intro h
      linarith [hNdecomp]



/--
The positive and negative directional variation budgets on a containing
finite interval split exactly into the corresponding prefix, selected
subinterval, and suffix budgets. The identity keeps upward and downward
variation separate, so it records the full omitted budget rather than
only its vanishing criterion.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural-number endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_omitted_budget_decomposition
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     P s t = P s u + P u v + P v t) ∧
    (let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     N s t = N s u + N u v + N v t) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  change (P s t = P s u + P u v + P v t) ∧
    (N s t = N s u + N u v + N v t)
  have hleft :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature s u t hsu (le_trans huv hvt)
  have hright :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature u v t huv hvt
  have hleftP : P s t = P s u + P u t := by
    simpa [P] using hleft.1
  have hrightP : P u t = P u v + P v t := by
    simpa [P] using hright.1
  have hleftN : N s t = N s u + N u t := by
    simpa [N] using hleft.2
  have hrightN : N u t = N u v + N v t := by
    simpa [N] using hright.2
  constructor
  · rw [hleftP, hrightP]
    ring
  · rw [hleftN, hrightN]
    ring


/--
The product of the positive and negative directional variation
budgets of squared-curvature energy is exactly one quarter of the
difference between the squared total-variation budget and the squared
net energy change. Thus the two opposing variation channels are
jointly determined by the total variation and endpoint drift.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_identity
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
    ((∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) ^ 2 -
      (curvature t ^ 2 - curvature s ^ 2) ^ 2) / 4 := by
  have h :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
      curvature s t hst
  rcases h with ⟨hp, hn⟩
  rw [hp, hn]
  ring




/--
For a finite squared-curvature energy path, the product of upward
and downward variation is at most one quarter of the square of total
variation. This sharp bound is attained exactly when the net endpoint
energy change vanishes. It quantifies the maximal coexistence of
oppositely directed variation at fixed total variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is required.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_le_quarter_total_variation_sq_iff_zero_net_change
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) ≤
      (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) ^ 2 / 4 ∧
    ((∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
     (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
      (∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) ^ 2 / 4
      ↔ curvature t ^ 2 = curvature s ^ 2) := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let total : ℝ := ∑ j in Finset.range (t - s),
    |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
  let net : ℝ := curvature t ^ 2 - curvature s ^ 2
  have hproduct :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_identity
      curvature s t hst
  change positive * negative ≤ total ^ 2 / 4 ∧
    (positive * negative = total ^ 2 / 4 ↔
      curvature t ^ 2 = curvature s ^ 2)
  have hidentity :
      positive * negative = (total ^ 2 - net ^ 2) / 4 := by
    simpa [positive, negative, total, net] using hproduct
  constructor
  · nlinarith [sq_nonneg net]
  · constructor
    · intro heq
      nlinarith [sq_nonneg net]
    · intro hnet
      have hnet' : net = 0 := by
        dsimp [net]
        linarith
      rw [hnet'] at hidentity
      nlinarith



/-- Under componentwise nonpositivity of the damping, source-injection,
and quadratic-correction contributions at every step, exact energy
conservation on a finite interval is equivalent to the vanishing of
each of the three cumulative ledgers separately. Thus no cancellation
between distinct physical mechanisms can be hidden by the combined
energy balance.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; endpoints m ≤ n; and each of the three local
contributions is nonpositive on the interval. No spectral-gap or
small-step assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_eq_iff_separated_ledgers_zero_of_componentwise_nonpos
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hdamp : ∀ j ∈ Finset.range (n - m),
      (-2 * τ (m + j) * η (m + j)) *
        ‖D.codifferential (curvature (m + j))‖ ^ 2 ≤ 0)
    (hsource : ∀ j ∈ Finset.range (n - m),
      (2 * τ (m + j) * coupling (m + j)) *
        (inner (D.codifferential (curvature (m + j)))
          (source (m + j)) : ℝ) ≤ 0)
    (hquad : ∀ j ∈ Finset.range (n - m),
      (τ (m + j)) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η (m + j))
          (coupling (m + j)) (curvature (m + j))
          (source (m + j)))‖ ^ 2 ≤ 0) :
    ‖curvature n‖ ^ 2 = ‖curvature m‖ ^ 2 ↔
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) = 0 ∧
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) = 0 ∧
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) = 0 := by
  have hbudget :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
      D m n τ η coupling curvature source hupdate hmn
  have hdamp_sum :
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hdamp j hj
  have hsource_sum :
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hsource j hj
  have hquad_sum :
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hquad j hj
  constructor
  · intro heq
    have hsum :
        (∑ j in Finset.range (n - m),
          (-2 * τ (m + j) * η (m + j)) *
            ‖D.codifferential (curvature (m + j))‖ ^ 2) +
        (∑ j in Finset.range (n - m),
          (2 * τ (m + j) * coupling (m + j)) *
            (inner (D.codifferential (curvature (m + j)))
              (source (m + j)) : ℝ)) +
        (∑ j in Finset.range (n - m),
          (τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2) = 0 := by
      linarith
    constructor
    · linarith
    · constructor <;> linarith
  · rintro ⟨hd, hs, hq⟩
    rw [hd, hs, hq] at hbudget
    linarith




/-- Under componentwise nonpositivity of the damping, source-injection,
and quadratic-correction contributions at every step, strict energy
decrease over a finite interval occurs exactly when at least one of
the three cumulative mechanism-specific ledgers is strictly negative.
This identifies which separated contribution forces the net decrease,
without allowing compensation by a positive contribution.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; endpoints m ≤ n; and each local contribution is
nonpositive throughout the interval. No spectral-gap or small-step
assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_decrease_iff_one_separated_ledger_negative_of_componentwise_nonpos
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hdamp : ∀ j ∈ Finset.range (n - m),
      (-2 * τ (m + j) * η (m + j)) *
        ‖D.codifferential (curvature (m + j))‖ ^ 2 ≤ 0)
    (hsource : ∀ j ∈ Finset.range (n - m),
      (2 * τ (m + j) * coupling (m + j)) *
        (inner (D.codifferential (curvature (m + j)))
          (source (m + j)) : ℝ) ≤ 0)
    (hquad : ∀ j ∈ Finset.range (n - m),
      (τ (m + j)) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η (m + j))
          (coupling (m + j)) (curvature (m + j))
          (source (m + j)))‖ ^ 2 ≤ 0) :
    ‖curvature n‖ ^ 2 < ‖curvature m‖ ^ 2 ↔
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) < 0 ∨
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) < 0 ∨
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) < 0 := by
  have hbudget :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
      D m n τ η coupling curvature source hupdate hmn
  have hdamp_sum :
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hdamp j hj
  have hsource_sum :
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hsource j hj
  have hquad_sum :
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact hquad j hj
  constructor
  · intro hdec
    have hsum :
        (∑ j in Finset.range (n - m),
          (-2 * τ (m + j) * η (m + j)) *
            ‖D.codifferential (curvature (m + j))‖ ^ 2) +
        (∑ j in Finset.range (n - m),
          (2 * τ (m + j) * coupling (m + j)) *
            (inner (D.codifferential (curvature (m + j)))
              (source (m + j)) : ℝ)) +
        (∑ j in Finset.range (n - m),
          (τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2) < 0 := by
      linarith
    by_contra hnone
    push_neg at hnone
    rcases hnone with ⟨hD, hS, hQ⟩
    linarith
  · rintro (hD | hS | hQ)
    · linarith
    · linarith
    · linarith


/-- Bounds the absolute finite-interval energy change by the sum of
the absolute values of the three mechanism-specific cumulative
ledgers. This is an aggregate stability estimate: cancellation within
each mechanism is retained in its cumulative ledger, while cancellation
between damping, source injection, and discretization correction is
removed by the outer absolute-value budget.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-varying real step sizes, damping parameters, and source
couplings; and endpoints m ≤ n. No sign, positivity, spectral-gap,
or small-step assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_change_le_sum_abs_separated_ledgers
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    |‖curvature n‖ ^ 2 - ‖curvature m‖ ^ 2| ≤
      |∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2| +
      |∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)| +
      |∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2| := by
  have hbudget :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
      D m n τ η coupling curvature source hupdate hmn
  set damping : ℝ :=
    ∑ j in Finset.range (n - m),
      (-2 * τ (m + j) * η (m + j)) *
        ‖D.codifferential (curvature (m + j))‖ ^ 2
  set injection : ℝ :=
    ∑ j in Finset.range (n - m),
      (2 * τ (m + j) * coupling (m + j)) *
        (inner (D.codifferential (curvature (m + j)))
          (source (m + j)) : ℝ)
  set correction : ℝ :=
    ∑ j in Finset.range (n - m),
      (τ (m + j)) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η (m + j))
          (coupling (m + j)) (curvature (m + j))
          (source (m + j)))‖ ^ 2
  have hdiff :
      ‖curvature n‖ ^ 2 - ‖curvature m‖ ^ 2 =
        damping + injection + correction := by
    dsimp [damping, injection, correction]
    linarith [hbudget]
  rw [hdiff]
  calc
    |damping + injection + correction| =
        |(damping + injection) + correction| := by ring_nf
    _ ≤ |damping + injection| + |correction| :=
      abs_add_le _ _
    _ ≤ |damping| + |injection| + |correction| := by
      linarith [abs_add_le damping injection]


/-- Bounds the absolute energy change over a finite interval by the
sum of the absolute values of every individual damping, source-work,
and quadratic-correction contribution. Unlike a bound using the
absolute values of cumulative ledgers, this estimate also removes
cancellation between different time steps within each mechanism.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-varying real step sizes, damping parameters, and source
couplings; and endpoints m ≤ n. No sign, positivity, spectral-gap,
or small-step assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_change_le_sum_abs_stepwise_separated_contributions
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n) :
    |‖curvature n‖ ^ 2 - ‖curvature m‖ ^ 2| ≤
      ∑ j in Finset.range (n - m),
        (|(-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2| +
        |(2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)| +
        |(τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2|) := by
  have hbudget :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_separated_energy_budget
      D m n τ η coupling curvature source hupdate hmn
  let damping : ℕ → ℝ := fun j =>
    (-2 * τ (m + j) * η (m + j)) *
      ‖D.codifferential (curvature (m + j))‖ ^ 2
  let injection : ℕ → ℝ := fun j =>
    (2 * τ (m + j) * coupling (m + j)) *
      (inner (D.codifferential (curvature (m + j)))
        (source (m + j)) : ℝ)
  let correction : ℕ → ℝ := fun j =>
    (τ (m + j)) ^ 2 *
      ‖D.d (finiteConnectionVelocity D (η (m + j))
        (coupling (m + j)) (curvature (m + j))
        (source (m + j)))‖ ^ 2
  have hdiff :
      ‖curvature n‖ ^ 2 - ‖curvature m‖ ^ 2 =
        ∑ j in Finset.range (n - m),
          (damping j + injection j + correction j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp [damping, injection, correction]
    linarith [hbudget]
  rw [hdiff]
  calc
    |∑ j in Finset.range (n - m),
        (damping j + injection j + correction j)| ≤
      ∑ j in Finset.range (n - m),
        |damping j + injection j + correction j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j in Finset.range (n - m),
        (|damping j| + |injection j| + |correction j|) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        |damping j + injection j + correction j| =
            |(damping j + injection j) + correction j| := by ring_nf
        _ ≤ |damping j + injection j| + |correction j| :=
          abs_add_le _ _
        _ ≤ |damping j| + |injection j| + |correction j| := by
          linarith [abs_add_le (damping j) (injection j)]
    _ = ∑ j in Finset.range (n - m),
        (|-2 * τ (m + j) * η (m + j) *
            ‖D.codifferential (curvature (m + j))‖ ^ 2| +
          |2 * τ (m + j) * coupling (m + j) *
            (inner (D.codifferential (curvature (m + j)))
              (source (m + j)) : ℝ)| +
          |(τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2|) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [damping, injection, correction, mul_assoc]


/--
For a fully time-varying forced explicit-Euler curvature trajectory,
strict energy decrease across a finite interval occurs exactly when
at least one step has a strictly negative contribution from damping,
source work, or the quadratic correction, provided every individual
contribution in all three channels is nonpositive. This localizes the
strict-decrease witness to a concrete step and mechanism, rather than
only to a negative cumulative ledger.

**Assumptions:** real inner-product spaces with the specified
curvature/codifferential adjunction; an explicit-Euler trajectory;
arbitrary time-dependent real step sizes, damping parameters, and
source couplings; endpoints m ≤ n; and each of the three mechanism
contributions is nonpositive at every step in the interval. No
spectral-gap or small-step assumption is imposed.
-/
theorem finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_decrease_iff_some_step_has_negative_mechanism_contribution
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (m n : ℕ) (τ η coupling : ℕ → ℝ)
    (curvature : ℕ → F) (source : ℕ → A)
    (hupdate : ∀ k,
      curvature (k + 1) =
        curvature k + τ k •
          D.d (finiteConnectionVelocity D (η k) (coupling k)
            (curvature k) (source k)))
    (hmn : m ≤ n)
    (hdamp : ∀ j ∈ Finset.range (n - m),
      (-2 * τ (m + j) * η (m + j)) *
        ‖D.codifferential (curvature (m + j))‖ ^ 2 ≤ 0)
    (hsource : ∀ j ∈ Finset.range (n - m),
      (2 * τ (m + j) * coupling (m + j)) *
        (inner (D.codifferential (curvature (m + j)))
          (source (m + j)) : ℝ) ≤ 0)
    (hquad : ∀ j ∈ Finset.range (n - m),
      (τ (m + j)) ^ 2 *
        ‖D.d (finiteConnectionVelocity D (η (m + j))
          (coupling (m + j)) (curvature (m + j))
          (source (m + j)))‖ ^ 2 ≤ 0) :
    ‖curvature n‖ ^ 2 < ‖curvature m‖ ^ 2 ↔
      ∃ j ∈ Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
            ‖D.codifferential (curvature (m + j))‖ ^ 2 < 0 ∨
        (2 * τ (m + j) * coupling (m + j)) *
            (inner (D.codifferential (curvature (m + j)))
              (source (m + j)) : ℝ) < 0 ∨
        (τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2 < 0 := by
  have hbase :=
    finiteCurvatureEnergy_explicitEuler_fullyVarying_interval_energy_decrease_iff_one_separated_ledger_negative_of_componentwise_nonpos
      D m n τ η coupling curvature source hupdate hmn hdamp hsource hquad
  have hD :
      (∑ j in Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2) < 0 ↔
      ∃ j ∈ Finset.range (n - m),
        (-2 * τ (m + j) * η (m + j)) *
          ‖D.codifferential (curvature (m + j))‖ ^ 2 < 0 := by
    constructor
    · intro hneg
      by_contra hnone
      push_neg at hnone
      have hzero : ∀ j ∈ Finset.range (n - m),
          (-2 * τ (m + j) * η (m + j)) *
            ‖D.codifferential (curvature (m + j))‖ ^ 2 = 0 := by
        intro j hj
        have hle := hdamp j hj
        have hge := hnone j hj
        linarith
      have hsum :
          (∑ j in Finset.range (n - m),
            (-2 * τ (m + j) * η (m + j)) *
              ‖D.codifferential (curvature (m + j))‖ ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hzero j hj
      linarith
    · rintro ⟨j, hj, hjneg⟩
      have hsum :
          (∑ j in Finset.range (n - m),
            (-2 * τ (m + j) * η (m + j)) *
              ‖D.codifferential (curvature (m + j))‖ ^ 2) <
          ∑ j in Finset.range (n - m), (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact hdamp i hi
        · exact ⟨j, hj, hjneg⟩
      simpa using hsum
  have hS :
      (∑ j in Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ)) < 0 ↔
      ∃ j ∈ Finset.range (n - m),
        (2 * τ (m + j) * coupling (m + j)) *
          (inner (D.codifferential (curvature (m + j)))
            (source (m + j)) : ℝ) < 0 := by
    constructor
    · intro hneg
      by_contra hnone
      push_neg at hnone
      have hzero : ∀ j ∈ Finset.range (n - m),
          (2 * τ (m + j) * coupling (m + j)) *
            (inner (D.codifferential (curvature (m + j)))
              (source (m + j)) : ℝ) = 0 := by
        intro j hj
        have hle := hsource j hj
        have hge := hnone j hj
        linarith
      have hsum :
          (∑ j in Finset.range (n - m),
            (2 * τ (m + j) * coupling (m + j)) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hzero j hj
      linarith
    · rintro ⟨j, hj, hjneg⟩
      have hsum :
          (∑ j in Finset.range (n - m),
            (2 * τ (m + j) * coupling (m + j)) *
              (inner (D.codifferential (curvature (m + j)))
                (source (m + j)) : ℝ)) <
          ∑ j in Finset.range (n - m), (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact hsource i hi
        · exact ⟨j, hj, hjneg⟩
      simpa using hsum
  have hQ :
      (∑ j in Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2) < 0 ↔
      ∃ j ∈ Finset.range (n - m),
        (τ (m + j)) ^ 2 *
          ‖D.d (finiteConnectionVelocity D (η (m + j))
            (coupling (m + j)) (curvature (m + j))
            (source (m + j)))‖ ^ 2 < 0 := by
    constructor
    · intro hneg
      by_contra hnone
      push_neg at hnone
      have hzero : ∀ j ∈ Finset.range (n - m),
          (τ (m + j)) ^ 2 *
            ‖D.d (finiteConnectionVelocity D (η (m + j))
              (coupling (m + j)) (curvature (m + j))
              (source (m + j)))‖ ^ 2 = 0 := by
        intro j hj
        have hle := hquad j hj
        have hge := hnone j hj
        linarith
      have hsum :
          (∑ j in Finset.range (n - m),
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact hzero j hj
      linarith
    · rintro ⟨j, hj, hjneg⟩
      have hsum :
          (∑ j in Finset.range (n - m),
            (τ (m + j)) ^ 2 *
              ‖D.d (finiteConnectionVelocity D (η (m + j))
                (coupling (m + j)) (curvature (m + j))
                (source (m + j)))‖ ^ 2) <
          ∑ j in Finset.range (n - m), (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact hquad i hi
        · exact ⟨j, hj, hjneg⟩
      simpa using hsum
  rw [hbase, hD, hS, hQ]
  constructor
  · rintro (⟨j, hj, hDneg⟩ | ⟨j, hj, hSneg⟩ | ⟨j, hj, hQneg⟩)
    · exact ⟨j, hj, Or.inl hDneg⟩
    · exact ⟨j, hj, Or.inr (Or.inl hSneg)⟩
    · exact ⟨j, hj, Or.inr (Or.inr hQneg)⟩
  · rintro ⟨j, hj, hneg⟩
    rcases hneg with hDneg | hSneg | hQneg
    · exact Or.inl ⟨j, hj, hDneg⟩
    · exact Or.inr (Or.inl ⟨j, hj, hSneg⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hQneg⟩)


/--
The product of the positive and negative squared-curvature variation
budgets over a finite interval decomposes into the two within-block
products and the two cross-block interaction products when the interval
is split at an intermediate time. The cross terms quantify directional
variation interactions between the two subintervals.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_two_block_decomposition
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j in Finset.range (n - m),
      (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| +
        (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) *
    (∑ j in Finset.range (n - m),
      (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| -
        (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) =
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| +
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) *
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| -
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) +
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| +
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) *
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| -
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) +
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| +
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) *
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| -
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) +
      (∑ j in Finset.range (n - k),
        (|curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2| +
          (curvature (k + j + 1) ^ 2 - curvature (k + j) ^ 2)) / 2) *
      (∑ j in Finset.range (k - m),
        (|curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2| -
          (curvature (m + j + 1) ^ 2 - curvature (m + j) ^ 2)) / 2) := by
  let positive : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let negative : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  have hadd :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature m k n hmk hkn
  change positive m n * negative m n =
    positive m k * negative m k + positive k n * negative k n +
      positive m k * negative k n + positive k n * negative m k
  have hpos : positive m n = positive m k + positive k n := hadd.1
  have hneg : negative m n = negative m k + negative k n := hadd.2
  rw [hpos, hneg]
  ring




/--
The positive-negative directional-variation product over a finite
interval splits into all nine ordered block interactions when the
interval is divided into three consecutive subintervals. The identity
retains both within-block contributions and every cross-block
interaction, making the two-block composition law associative.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ l ≤ n. No update law,
monotonicity, or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_three_block_decomposition
    (curvature : ℕ → ℝ) (m k l n : ℕ)
    (hmk : m ≤ k) (hkl : k ≤ l) (hln : l ≤ n) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     P m n * N m n =
       (P m k + P k l + P l n) *
         (N m k + N k l + N l n)) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  have hmkln :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature m k n hmk (le_trans hkl hln)
  have hkln :=
    finiteCurvatureEnergy_finite_interval_positive_negative_variation_additive
      curvature k l n hkl hln
  have hp₁ : P m n = P m k + P k n := by
    simpa [P, N] using hmkln.1
  have hn₁ : N m n = N m k + N k n := by
    simpa [P, N] using hmkln.2
  have hp₂ : P k n = P k l + P l n := by
    simpa [P, N] using hkln.1
  have hn₂ : N k n = N k l + N l n := by
    simpa [P, N] using hkln.2
  change P m n * N m n =
    (P m k + P k l + P l n) * (N m k + N k l + N l n)
  rw [hp₁, hp₂, hn₁, hn₂]
  ring

/--
The three-block positive-negative variation product equals the sum of
the three within-block products exactly when every cross-block
positive-negative interaction vanishes. Since each directional
variation budget is nonnegative, no cancellation between distinct
cross interactions can conceal a nonzero coupling.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ l ≤ n. No update law,
monotonicity, or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_three_block_diagonal_equality_iff_all_cross_interactions_zero
    (curvature : ℕ → ℝ) (m k l n : ℕ)
    (hmk : m ≤ k) (hkl : k ≤ l) (hln : l ≤ n) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     P m n * N m n =
       P m k * N m k + P k l * N k l + P l n * N l n) ↔
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     P m k * N k l = 0 ∧
       P m k * N l n = 0 ∧
       P k l * N m k = 0 ∧
       P k l * N l n = 0 ∧
       P l n * N m k = 0 ∧
       P l n * N k l = 0) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  change (P m n * N m n =
      P m k * N m k + P k l * N k l + P l n * N l n) ↔
    (P m k * N k l = 0 ∧
      P m k * N l n = 0 ∧
      P k l * N m k = 0 ∧
      P k l * N l n = 0 ∧
      P l n * N m k = 0 ∧
      P l n * N k l = 0)
  have hdecomp :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_three_block_decomposition
      curvature m k l n hmk hkl hln
  change P m n * N m n =
    (P m k + P k l + P l n) * (N m k + N k l + N l n) at hdecomp
  have hP (a b : ℕ) : 0 ≤ P a b := by
    dsimp [P]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := neg_le_abs
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hN (a b : ℕ) : 0 ≤ N a b := by
    dsimp [N]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := le_abs_self
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hc₁ : 0 ≤ P m k * N k l := mul_nonneg (hP m k) (hN k l)
  have hc₂ : 0 ≤ P m k * N l n := mul_nonneg (hP m k) (hN l n)
  have hc₃ : 0 ≤ P k l * N m k := mul_nonneg (hP k l) (hN m k)
  have hc₄ : 0 ≤ P k l * N l n := mul_nonneg (hP k l) (hN l n)
  have hc₅ : 0 ≤ P l n * N m k := mul_nonneg (hP l n) (hN m k)
  have hc₆ : 0 ≤ P l n * N k l := mul_nonneg (hP l n) (hN k l)
  constructor
  · intro heq
    have hcross :
        P m k * N k l + P m k * N l n +
          P k l * N m k + P k l * N l n +
          P l n * N m k + P l n * N k l = 0 := by
      rw [hdecomp] at heq
      linear_combination heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [hcross, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆]
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [hdecomp]
    linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + h₆



/--
The product of the positive and negative directional variation budgets
vanishes exactly when squared-curvature energy is monotone on the finite
interval, in either the nonincreasing or nondecreasing direction. Thus
the product detects whether both directions of variation occur.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, strict monotonicity, or sign
restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_zero_iff_monotone
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) = 0 ↔
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∨
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  change positive * negative = 0 ↔ _
  have hmono :=
    finiteCurvatureEnergy_finite_interval_directional_variation_zero_iff_opposite_monotonicity
      curvature s t hst
  have hpos_nonneg : 0 ≤ positive := by
    dsimp [positive]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := neg_le_abs
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hneg_nonneg : 0 ≤ negative := by
    dsimp [negative]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := le_abs_self
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  constructor
  · intro hprod
    by_cases hp : positive = 0
    · exact Or.inl ((hmono.1).mp (by simpa [positive] using hp))
    · have hp_pos : 0 < positive :=
        lt_of_le_of_ne hpos_nonneg (Ne.symm hp)
      have hn : negative = 0 := by
        nlinarith
      exact Or.inr ((hmono.2).mp (by simpa [negative] using hn))
  · rintro (hdec | hinc)
    · have hp : positive = 0 :=
        (hmono.1).mpr hdec
      simp [hp]
    · have hn : negative = 0 :=
        (hmono.2).mpr hinc
      simp [hn]




/--
The total variation of squared-curvature energy equals the absolute
net endpoint change exactly when the trajectory is monotone on the
finite interval, either nonincreasing or nondecreasing. This is the
sharp equality case of the finite variation triangle inequality.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law or sign restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_eq_abs_net_iff_monotone
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|) =
      |curvature t ^ 2 - curvature s ^ 2| ↔
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∨
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let total : ℝ := ∑ j in Finset.range (t - s),
    |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
  let net : ℝ := curvature t ^ 2 - curvature s ^ 2
  change total = |net| ↔ _
  have hproduct :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_identity
      curvature s t hst
  have hidentity : positive * negative = (total ^ 2 - net ^ 2) / 4 := by
    simpa [positive, negative, total, net] using hproduct
  have htotal : 0 ≤ total := by
    dsimp [total]
    apply Finset.sum_nonneg
    intro j hj
    exact abs_nonneg _
  have hzero : total = |net| ↔ positive * negative = 0 := by
    constructor
    · intro heq
      rw [heq, sq_abs] at hidentity
      linear_combination hidentity
    · intro hz
      rw [hz] at hidentity
      have hsquares : total ^ 2 = |net| ^ 2 := by
        rw [sq_abs]
        linear_combination -4 * hidentity
      have habs := (sq_eq_sq_iff_abs_eq_abs total |net|).mp hsquares
      simpa [abs_of_nonneg htotal] using habs
  have hmono :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_zero_iff_monotone
      curvature s t hst
  exact hzero.trans hmono


/--
The total variation of squared-curvature energy strictly exceeds the
absolute endpoint energy gap exactly when the finite path contains
at least one strictly increasing step and at least one strictly
decreasing step. Thus strictness in the finite path-length inequality
is characterized by an explicit pair of oppositely directed steps.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_total_variation_strictly_exceeds_endpoint_gap_iff_bidirectional_energy_steps
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    |curvature t ^ 2 - curvature s ^ 2| <
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| ↔
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 < curvature (s + j + 1) ^ 2) ∧
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 < curvature (s + j) ^ 2) := by
  have hgap :=
    finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
      curvature s t hst
  have heqiff :=
    finiteCurvatureEnergy_finite_interval_total_variation_eq_abs_net_iff_monotone
      curvature s t hst
  constructor
  · intro hstrict
    have hnot :
        ¬ ((∀ j ∈ Finset.range (t - s),
              curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∨
            (∀ j ∈ Finset.range (t - s),
              curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2)) := by
      intro hmono
      have heq := heqiff.mpr hmono
      linarith
    have hdecreasing :
        ¬ ∀ j ∈ Finset.range (t - s),
          curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2 := by
      intro hdec
      exact hnot (Or.inl hdec)
    have hincreasing :
        ¬ ∀ j ∈ Finset.range (t - s),
          curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2 := by
      intro hinc
      exact hnot (Or.inr hinc)
    push_neg at hdecreasing hincreasing
    rcases hincreasing with ⟨j, hj, hjnot⟩
    rcases hdecreasing with ⟨k, hk, hknot⟩
    exact ⟨⟨k, hk, hknot⟩, ⟨j, hj, hjnot⟩⟩
  · rintro ⟨⟨j, hj, hup⟩, ⟨k, hk, hdown⟩⟩
    have hnot :
        ¬ ((∀ i ∈ Finset.range (t - s),
              curvature (s + i + 1) ^ 2 ≤ curvature (s + i) ^ 2) ∨
            (∀ i ∈ Finset.range (t - s),
              curvature (s + i) ^ 2 ≤ curvature (s + i + 1) ^ 2)) := by
      rintro (hdec | hinc)
      · have h := hdec j hj
        linarith
      · have h := hinc k hk
        linarith
    have hne :
        (∑ i in Finset.range (t - s),
          |curvature (s + i + 1) ^ 2 - curvature (s + i) ^ 2|) ≠
          |curvature t ^ 2 - curvature s ^ 2| := by
      intro heq
      apply hnot
      exact heqiff.mp heq
    exact lt_of_le_of_ne hgap (Ne.symm hne)



/--
The product of positive and negative squared-curvature variation is
additive across a finite interval split exactly when there is no
cross-directional interaction between the two subintervals. The
criterion separates the two possible cross terms: positive variation
before the split paired with negative variation after it, and
negative variation before the split paired with positive variation
after it.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_additive_iff_no_cross_directional_interaction
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
    let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
    positive m n * negative m n =
      positive m k * negative m k + positive k n * negative k n ↔
    positive m k * negative k n = 0 ∧
      positive k n * negative m k = 0 := by
  dsimp only
  let positive : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let negative : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  have hdecomp :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_two_block_decomposition
      curvature m k n hmk hkn
  have hdecomp' :
      positive m n * negative m n =
        positive m k * negative m k + positive k n * negative k n +
          positive m k * negative k n + positive k n * negative m k := by
    simpa [positive, negative] using hdecomp
  have hpos_nonneg (a b : ℕ) : 0 ≤ positive a b := by
    dsimp [positive]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := neg_le_abs
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hneg_nonneg (a b : ℕ) : 0 ≤ negative a b := by
    dsimp [negative]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := le_abs_self
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hcross₁ : 0 ≤ positive m k * negative k n :=
    mul_nonneg (hpos_nonneg m k) (hneg_nonneg k n)
  have hcross₂ : 0 ≤ positive k n * negative m k :=
    mul_nonneg (hpos_nonneg k n) (hneg_nonneg m k)
  constructor
  · intro heq
    have hsum :
        positive m k * negative k n +
          positive k n * negative m k = 0 := by
      rw [hdecomp'] at heq
      linarith
    constructor <;> nlinarith
  · rintro ⟨hcross₁zero, hcross₂zero⟩
    rw [hdecomp', hcross₁zero, hcross₂zero]
    ring


/--
The positive-negative variation product on a finite interval is
strictly larger than the sum of the two within-block products exactly
when at least one cross-directional interaction is strictly positive.
Equivalently, either positive variation before the split interacts
with negative variation after it, or positive variation after the split
interacts with negative variation before it.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_strictly_superadditive_iff_cross_interaction
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     positive m n * negative m n >
       positive m k * negative m k + positive k n * negative k n) ↔
    (let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     (0 < positive m k ∧ 0 < negative k n) ∨
       (0 < positive k n ∧ 0 < negative m k)) := by
  dsimp only
  let positive : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let negative : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  have hdecomp :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_two_block_decomposition
      curvature m k n hmk hkn
  have hdecomp' :
      positive m n * negative m n =
        positive m k * negative m k + positive k n * negative k n +
          positive m k * negative k n + positive k n * negative m k := by
    simpa [positive, negative] using hdecomp
  have hpos_nonneg (a b : ℕ) : 0 ≤ positive a b := by
    dsimp [positive]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := neg_le_abs
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hneg_nonneg (a b : ℕ) : 0 ≤ negative a b := by
    dsimp [negative]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have h := le_abs_self
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)
      linarith
    · norm_num
  have hcross₁ : 0 ≤ positive m k * negative k n :=
    mul_nonneg (hpos_nonneg m k) (hneg_nonneg k n)
  have hcross₂ : 0 ≤ positive k n * negative m k :=
    mul_nonneg (hpos_nonneg k n) (hneg_nonneg m k)
  constructor
  · intro hstrict
    have hsum : 0 < positive m k * negative k n +
        positive k n * negative m k := by
      rw [hdecomp'] at hstrict
      linarith
    have hcross : 0 < positive m k * negative k n ∨
        0 < positive k n * negative m k := by
      by_contra h
      push_neg at h
      have hle : positive m k * negative k n +
          positive k n * negative m k ≤ 0 := add_nonpos h.1 h.2
      linarith
    rcases hcross with hcross | hcross
    · left
      constructor
      · by_contra h
        have hle : positive m k ≤ 0 := le_of_not_gt h
        nlinarith [hcross, hpos_nonneg m k, hneg_nonneg k n]
      · by_contra h
        have hle : negative k n ≤ 0 := le_of_not_gt h
        nlinarith [hcross, hpos_nonneg m k, hneg_nonneg k n]
    · right
      constructor
      · by_contra h
        have hle : positive k n ≤ 0 := le_of_not_gt h
        nlinarith [hcross, hpos_nonneg k n, hneg_nonneg m k]
      · by_contra h
        have hle : negative m k ≤ 0 := le_of_not_gt h
        nlinarith [hcross, hpos_nonneg k n, hneg_nonneg m k]
  · rintro (⟨hpos, hneg⟩ | ⟨hpos, hneg⟩)
    · have hcross : 0 < positive m k * negative k n := mul_pos hpos hneg
      rw [hdecomp']
      nlinarith [hcross, hcross₂]
    · have hcross : 0 < positive k n * negative m k := mul_pos hpos hneg
      rw [hdecomp']
      nlinarith [hcross, hcross₁]


/--
The positive and negative directional-variation ledgers on a selected
subinterval both equal their values on the containing interval exactly
when every omitted prefix and suffix energy increment vanishes. The
joint condition is therefore equivalent to pointwise constancy of
squared-curvature energy on the omitted portions, not merely to
cancellation of their net change.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints s ≤ u ≤ v ≤ t. No update law,
monotonicity, or sign restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_pair_subinterval_eq_iff_omitted_steps_constant
    (curvature : ℕ → ℝ) (s u v t : ℕ)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    (let P : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let N : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     (P u v = P s t ∧ N u v = N s t) ↔
       (∀ j ∈ Finset.range (u - s),
          curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
       (∀ j ∈ Finset.range (t - v),
          curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2)) := by
  let P : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let N : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  change (P u v = P s t ∧ N u v = N s t) ↔
    (∀ j ∈ Finset.range (u - s),
      curvature (s + j + 1) ^ 2 = curvature (s + j) ^ 2) ∧
    (∀ j ∈ Finset.range (t - v),
      curvature (v + j + 1) ^ 2 = curvature (v + j) ^ 2)
  have hdir :=
    finiteCurvatureEnergy_finite_interval_directional_variation_subinterval_eq_iff_omitted_directional_budgets_zero
      curvature s u v t hsu huv hvt
  change (P u v = P s t ↔ P s u + P v t = 0) ∧
    (N u v = N s t ↔ N s u + N v t = 0) at hdir
  constructor
  · rintro ⟨hpeq, hneq⟩
    have hpzero : P s u + P v t = 0 := hdir.1.mp hpeq
    have hnzero : N s u + N v t = 0 := hdir.2.mp hneq
    have htotal :=
      finiteCurvatureEnergy_finite_interval_total_variation_subinterval_eq_iff_omitted_energy_steps_constant
        curvature s u v t hsu huv hvt
    have hsubTotal : P u v + N u v =
        ∑ j in Finset.range (v - u),
          |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2| := by
      dsimp [P, N]
      have h :=
        finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
          curvature u v huv
      linarith [h.1, h.2]
    have hwholeTotal : P s t + N s t =
        ∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
      dsimp [P, N]
      have h :=
        finiteCurvatureEnergy_finite_interval_positive_negative_variation_decomposition
          curvature s t (le_trans hsu (le_trans huv hvt))
      linarith [h.1, h.2]
    have htotalEq :
        (∑ j in Finset.range (v - u),
          |curvature (u + j + 1) ^ 2 - curvature (u + j) ^ 2|) =
        ∑ j in Finset.range (t - s),
          |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
      calc
        _ = P u v + N u v := hsubTotal.symm
        _ = P s t + N s t := by rw [hpeq, hneq]
        _ = _ := hwholeTotal
    exact htotal.mp htotalEq
  · rintro ⟨hprefix, hsuffix⟩
    have hpref : P s u = 0 := by
      dsimp [P]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hprefix j hj]
      simp
    have hsuff : P v t = 0 := by
      dsimp [P]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsuffix j hj]
      simp
    have npref : N s u = 0 := by
      dsimp [N]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hprefix j hj]
      simp
    have nsuff : N v t = 0 := by
      dsimp [N]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsuffix j hj]
      simp
    exact ⟨hdir.1.mpr (by linarith), hdir.2.mpr (by linarith)⟩


/-- Strict superadditivity of the positive-negative variation product
across a finite cut is equivalent to observing opposite-direction
energy steps on opposite sides of the cut.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No Euler update law,
monotonicity, or sign restriction is imposed. -/
theorem finiteCurvatureEnergy_finite_interval_directional_product_strict_iff_opposing_step_witnesses
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     positive m n * negative m n >
       positive m k * negative m k + positive k n * negative k n) ↔
    ((∃ j ∈ Finset.range (k - m),
        curvature (m + j) ^ 2 < curvature (m + j + 1) ^ 2) ∧
      (∃ j ∈ Finset.range (n - k),
        curvature (k + j + 1) ^ 2 < curvature (k + j) ^ 2)) ∨
    ((∃ j ∈ Finset.range (k - m),
        curvature (m + j + 1) ^ 2 < curvature (m + j) ^ 2) ∧
      (∃ j ∈ Finset.range (n - k),
        curvature (k + j) ^ 2 < curvature (k + j + 1) ^ 2)) := by
  have hcut :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_strictly_superadditive_iff_cross_interaction
      curvature m k n hmk hkn
  have hleft :=
    finiteCurvatureEnergy_finite_interval_directional_variation_positive_iff_opposite_step_exists
      curvature m k hmk
  have hright :=
    finiteCurvatureEnergy_finite_interval_directional_variation_positive_iff_opposite_step_exists
      curvature k n hkn
  constructor
  · intro h
    have hc := hcut.mp h
    rcases hc with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · left
      exact ⟨hleft.1.mp hp, hright.2.mp hn⟩
    · right
      exact ⟨hleft.2.mp hn, hright.1.mp hp⟩
  · intro h
    apply hcut.mpr
    rcases h with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · left
      exact ⟨hleft.1.mpr hp, hright.2.mpr hn⟩
    · right
      exact ⟨hright.1.mpr hn, hleft.2.mpr hp⟩



/--
The product of the positive and negative squared-curvature variation
budgets is strictly positive exactly when the finite interval contains
at least one strictly increasing energy step and at least one strictly
decreasing energy step. This gives a direct witness characterization
of mixed-direction energy variation.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is assumed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_variation_product_pos_iff_bidirectional_energy_steps
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) > 0 ↔
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 < curvature (s + j + 1) ^ 2) ∧
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 < curvature (s + j) ^ 2) := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  change 0 < positive * negative ↔ _
  have hzero :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_zero_iff_monotone
      curvature s t hst
  change positive * negative = 0 ↔
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∨
    (∀ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2) at hzero
  have hpositive : 0 ≤ positive := by
    dsimp [positive]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := neg_le_abs
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hnegative : 0 ≤ negative := by
    dsimp [negative]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := le_abs_self
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hproduct : 0 ≤ positive * negative :=
    mul_nonneg hpositive hnegative
  constructor
  · intro hprod
    have hnot :
        ¬ ((∀ j ∈ Finset.range (t - s),
              curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2) ∨
            (∀ j ∈ Finset.range (t - s),
              curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2)) := by
      intro hmono
      have hz := hzero.mpr hmono
      linarith
    have hdecreasing :
        ¬ ∀ j ∈ Finset.range (t - s),
          curvature (s + j + 1) ^ 2 ≤ curvature (s + j) ^ 2 := by
      intro hdec
      exact hnot (Or.inl hdec)
    have hincreasing :
        ¬ ∀ j ∈ Finset.range (t - s),
          curvature (s + j) ^ 2 ≤ curvature (s + j + 1) ^ 2 := by
      intro hinc
      exact hnot (Or.inr hinc)
    push_neg at hdecreasing hincreasing
    rcases hincreasing with ⟨j, hj, hjlt⟩
    rcases hdecreasing with ⟨k, hk, hklt⟩
    exact ⟨⟨k, hk, by linarith⟩, ⟨j, hj, by linarith⟩⟩
  · rintro ⟨⟨j, hj, hup⟩, ⟨k, hk, hdown⟩⟩
    have hnot :
        ¬ ((∀ i ∈ Finset.range (t - s),
              curvature (s + i + 1) ^ 2 ≤ curvature (s + i) ^ 2) ∨
            (∀ i ∈ Finset.range (t - s),
              curvature (s + i) ^ 2 ≤ curvature (s + i + 1) ^ 2)) := by
      rintro (hdec | hinc)
      · have h := hdec j hj
        linarith
      · have h := hinc k hk
        linarith
    have hne : positive * negative ≠ 0 := by
      intro hz
      exact hnot (hzero.mp hz)
    exact lt_of_le_of_ne hproduct (Ne.symm hne)





/--
The product of positive and negative squared-curvature variation is
strictly positive exactly when total variation strictly exceeds the
absolute net endpoint energy change. This identifies mixed-direction
variation with strictness in the finite path-length inequality.

**Assumptions:** an arbitrary real-valued curvature trajectory and
natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_directional_product_pos_iff_strict_total_variation_gap
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) > 0 ↔
    |curvature t ^ 2 - curvature s ^ 2| <
      ∑ j in Finset.range (t - s),
        |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| := by
  let total : ℝ := ∑ j in Finset.range (t - s),
    |curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2|
  let net : ℝ := curvature t ^ 2 - curvature s ^ 2
  change
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
    (∑ j in Finset.range (t - s),
      (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) > 0 ↔
      |net| < total
  have hproduct :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_identity
      curvature s t hst
  have hproduct' :
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) *
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) =
      (total ^ 2 - net ^ 2) / 4 := by
    simpa [total, net] using hproduct
  have htotal : 0 ≤ total := by
    dsimp [total]
    apply Finset.sum_nonneg
    intro j hj
    exact abs_nonneg _
  have hgap :
      |net| ≤ total := by
    simpa [total, net] using
      (finiteCurvatureEnergy_finite_interval_endpoint_gap_le_total_variation
        curvature s t hst)
  constructor
  · intro hpos
    have hsquares : net ^ 2 < total ^ 2 := by
      rw [hproduct'] at hpos
      have hpos' : 0 < (total ^ 2 - net ^ 2) / 4 := hpos
      have hdiff : 0 < total ^ 2 - net ^ 2 := by
        exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp hpos'
      linarith [hdiff]
    refine lt_of_le_of_ne hgap ?_
    intro heq
    have hsq : |net| ^ 2 = total ^ 2 := congrArg (fun x : ℝ => x ^ 2) heq
    rw [sq_abs] at hsq
    linarith [hsquares, hsq]
  · intro hstrict
    have hsquares : net ^ 2 < total ^ 2 := by
      have habs : |net| ^ 2 = net ^ 2 := sq_abs net
      have hsq : |net| * |net| < total * total :=
        mul_self_lt_mul_self (abs_nonneg net) hstrict
      nlinarith [habs, hsq]
    rw [hproduct']
    show 0 < (total ^ 2 - net ^ 2) / 4
    apply (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr
    linarith [hsquares]


/--
The smaller directional-variation budget is strictly positive exactly
when the finite interval contains both an increasing and a decreasing
squared-curvature energy step. Thus the residual opposing-variation
quantity is positive precisely when neither directional ledger
vanishes.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints s ≤ t. No update law, monotonicity, or sign
restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_min_opposing_variation_positive_iff_bidirectional_energy_steps
    (curvature : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    0 < min
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2)
      (∑ j in Finset.range (t - s),
        (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
          (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2) ↔
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j) ^ 2 < curvature (s + j + 1) ^ 2) ∧
    (∃ j ∈ Finset.range (t - s),
      curvature (s + j + 1) ^ 2 < curvature (s + j) ^ 2) := by
  let positive : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| +
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  let negative : ℝ := ∑ j in Finset.range (t - s),
    (|curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2| -
      (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)) / 2
  change 0 < min positive negative ↔ _
  have hpositive : 0 ≤ positive := by
    dsimp [positive]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := neg_le_abs
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hnegative : 0 ≤ negative := by
    dsimp [negative]
    apply Finset.sum_nonneg
    intro j hj
    apply div_nonneg
    · have hx := le_abs_self
        (curvature (s + j + 1) ^ 2 - curvature (s + j) ^ 2)
      linarith
    · norm_num
  have hproduct :=
    finiteCurvatureEnergy_finite_interval_directional_variation_product_pos_iff_bidirectional_energy_steps
      curvature s t hst
  change 0 < positive * negative ↔ _ at hproduct
  constructor
  · intro hmin
    have hp : 0 < positive :=
      lt_of_lt_of_le hmin (min_le_left _ _)
    have hn : 0 < negative :=
      lt_of_lt_of_le hmin (min_le_right _ _)
    exact hproduct.mp (mul_pos hp hn)
  · intro hwitness
    have hprod : 0 < positive * negative := hproduct.mpr hwitness
    have hp : 0 < positive :=
      lt_of_le_of_ne hpositive (Ne.symm (fun hz => by
        rw [hz, zero_mul] at hprod
        exact lt_irrefl 0 hprod))
    have hn : 0 < negative :=
      lt_of_le_of_ne hnegative (Ne.symm (fun hz => by
        rw [hz, mul_zero] at hprod
        exact lt_irrefl 0 hprod))
    by_cases horder : positive ≤ negative
    · rw [min_eq_left horder]
      exact hp
    · rw [min_eq_right (le_of_not_ge horder)]
      exact hn


/--
The residual opposing-variation budget is superadditive under a
finite interval cut: the minimum of the two directional ledgers on
the whole interval is at least the sum of the corresponding minima
on the two subintervals.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_min_opposing_variation_superadditive
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     min (positive m n) (negative m n) ≥
       min (positive m k) (negative m k) +
         min (positive k n) (negative k n)) := by
  let positive : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let negative : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let total : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2|
  let net : ℕ → ℕ → ℝ := fun a b => curvature b ^ 2 - curvature a ^ 2
  change min (positive m n) (negative m n) ≥
    min (positive m k) (negative m k) +
      min (positive k n) (negative k n)
  have hwhole :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature m n (le_trans hmk hkn)
  have hleft :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature m k hmk
  have hright :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature k n hkn
  change min (positive m n) (negative m n) =
    (total m n - |net m n|) / 2 at hwhole
  change min (positive m k) (negative m k) =
    (total m k - |net m k|) / 2 at hleft
  change min (positive k n) (negative k n) =
    (total k n - |net k n|) / 2 at hright
  have htotal :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature m k n hmk hkn
  change total m n = total m k + total k n at htotal
  have hnet : net m n = net m k + net k n := by
    dsimp [net]
    ring
  have habs : |net m k + net k n| ≤ |net m k| + |net k n| :=
    abs_add (net m k) (net k n)
  rw [hwhole, hleft, hright, htotal, hnet]
  linarith



/--
The superadditivity gap of the minimum opposing-variation budget
under a finite interval cut is exactly half the triangle-inequality
defect of the two endpoint energy changes. This quantifies precisely
how much additional opposing variation is created by joining the
subintervals.

**Assumptions:** an arbitrary real-valued curvature trajectory and
ordered natural endpoints m ≤ k ≤ n. No update law, monotonicity,
or sign restriction is imposed.
-/
theorem finiteCurvatureEnergy_finite_interval_min_opposing_variation_superadditivity_defect_identity
    (curvature : ℕ → ℝ) (m k n : ℕ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (let positive : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     let negative : ℕ → ℕ → ℝ := fun a b =>
      ∑ j in Finset.range (b - a),
        (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
          (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
     min (positive m n) (negative m n) =
       min (positive m k) (negative m k) +
         min (positive k n) (negative k n) +
         (|(curvature k ^ 2 - curvature m ^ 2)| +
           |(curvature n ^ 2 - curvature k ^ 2)| -
           |(curvature n ^ 2 - curvature m ^ 2)|) / 2) := by
  let positive : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| +
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let negative : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      (|curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2| -
        (curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2)) / 2
  let total : ℕ → ℕ → ℝ := fun a b =>
    ∑ j in Finset.range (b - a),
      |curvature (a + j + 1) ^ 2 - curvature (a + j) ^ 2|
  let net : ℕ → ℕ → ℝ := fun a b => curvature b ^ 2 - curvature a ^ 2
  change min (positive m n) (negative m n) =
    min (positive m k) (negative m k) +
      min (positive k n) (negative k n) +
      (|net m k| + |net k n| - |net m n|) / 2
  have hwhole :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature m n (le_trans hmk hkn)
  have hleft :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature m k hmk
  have hright :=
    finiteCurvatureEnergy_finite_interval_min_opposing_variation_eq_half_total_variation_gap
      curvature k n hkn
  change min (positive m n) (negative m n) =
    (total m n - |net m n|) / 2 at hwhole
  change min (positive m k) (negative m k) =
    (total m k - |net m k|) / 2 at hleft
  change min (positive k n) (negative k n) =
    (total k n - |net k n|) / 2 at hright
  have htotal :=
    finiteCurvatureEnergy_finite_interval_total_variation_additive
      curvature m k n hmk hkn
  change total m n = total m k + total k n at htotal
  have hnet : net m n = net m k + net k n := by
    dsimp [net]
    ring
  rw [hwhole, hleft, hright, htotal, hnet]
  ring


end CRPCRD
