import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite transverse density–phase shear identity

A pointwise three-coordinate specialization of Theorem 22.7 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The shear vector is (m/(2ℏ)) times the cross product of the density
gradient and gauge-invariant phase velocity. Equivalently it is
(m/(2ℏ)) times the cross product of the logarithmic density gradient
and probability current. It is orthogonal to both factors. This is
the finite Euclidean algebraic identity; exterior calculus, Hodge
theory on a manifold, and the curl/vorticity decomposition remain
outside this module.
-/

namespace CRPCRD

noncomputable section

open SpatialClosure

/-- Finite pointwise probability current j = ρv. -/
def finitePhaseCurrent (ρ : ℝ) (v : Vec3) : Vec3 :=
  ρ • v

/-- Finite logarithmic density gradient ∇logρ = (1/ρ)∇ρ. -/
def finiteLogDensityGradient (ρ : ℝ) (gradρ : Vec3) : Vec3 :=
  (ρ⁻¹) • gradρ

/-- Pointwise transverse shear C = (m/(2ℏ)) ∇ρ × v,
where v is the gauge-invariant phase velocity. -/
def finiteTransverseShear
    (m ℏ : ℝ) (gradρ v : Vec3) : Vec3 :=
  (m / (2 * ℏ)) • cross3 gradρ v

/-- Scalar linearity of the coordinate inner product in its
second argument. -/
private theorem finiteDot3_smul_right
    (r : ℝ) (a b : Vec3) :
    dot3 a (r • b) = r * dot3 a b := by
  simp [dot3]
  ring

/-- The transverse shear is orthogonal to the density gradient. -/
theorem finiteTransverseShear_orthogonal_density
    (m ℏ : ℝ) (gradρ v : Vec3) :
    dot3 gradρ (finiteTransverseShear m ℏ gradρ v) = 0 := by
  unfold finiteTransverseShear
  rw [finiteDot3_smul_right]
  have hx : dot3 gradρ (cross3 gradρ v) = 0 := by
    have h := dot3_cross3_swap_first_two gradρ gradρ v
    linarith
  rw [hx]
  ring

/-- The transverse shear is orthogonal to the phase velocity. -/
theorem finiteTransverseShear_orthogonal_velocity
    (m ℏ : ℝ) (gradρ v : Vec3) :
    dot3 v (finiteTransverseShear m ℏ gradρ v) = 0 := by
  unfold finiteTransverseShear
  rw [finiteDot3_smul_right]
  rw [dot3_cross3_cyclic, cross3_self]
  simp [dot3]

/-- The logarithmic-density/current expression reproduces the
density-gradient/velocity shear whenever ρ is nonzero. -/
theorem finiteTransverseShear_log_current
    (m ℏ ρ : ℝ) (hρ : ρ ≠ 0) (gradρ v : Vec3) :
    finiteTransverseShear m ℏ gradρ v =
      (m / (2 * ℏ)) •
        cross3 (finiteLogDensityGradient ρ gradρ)
          (finitePhaseCurrent ρ v) := by
  unfold finiteTransverseShear finiteLogDensityGradient
    finitePhaseCurrent
  rw [cross3_smul_left, cross3_smul_right]
  simp only [smul_smul]
  simp [inv_mul_cancel₀ hρ]

/-- For a nonzero physical prefactor, vanishing transverse shear
is equivalent to equality in the three-dimensional
Cauchy–Schwarz inequality, hence to degeneracy of the two input
directions. -/
theorem finiteTransverseShear_degenerate_iff_cs_equality
    (m ℏ : ℝ) (hscale : m / (2 * ℏ) ≠ 0)
    (gradρ v : Vec3) :
    finiteTransverseShear m ℏ gradρ v = 0 ↔
      (dot3 gradρ v) ^ 2 = normSq3 gradρ * normSq3 v := by
  constructor
  · intro hzero
    have hcross : cross3 gradρ v = 0 := by
      have hmul := smul_eq_zero.mp (show
          (m / (2 * ℏ)) • cross3 gradρ v = 0 from hzero)
      rcases hmul with hcoeff | hcross
      · exact (hscale hcoeff).elim
      · exact hcross
    exact (dot3_cauchy_schwarz_eq_iff_cross3_eq_zero
      gradρ v).2 hcross
  · intro heq
    have hcross :=
      (dot3_cauchy_schwarz_eq_iff_cross3_eq_zero
        gradρ v).1 heq
    simp [finiteTransverseShear, hcross]

/-- For a nonzero prefactor, the transverse shear vanishes exactly
when the density gradient and phase velocity are linearly dependent,
the coordinate form of Proposition 22.8. -/
theorem finiteTransverseShear_zero_iff_parallel
    (m ℏ : ℝ) (hscale : m / (2 * ℏ) ≠ 0)
    (gradρ v : Vec3) :
    finiteTransverseShear m ℏ gradρ v = 0 ↔
      gradρ = 0 ∨ ∃ c : ℝ, v = c • gradρ := by
  constructor
  · intro hzero
    have hcross : cross3 gradρ v = 0 := by
      have hmul := smul_eq_zero.mp (show
          (m / (2 * ℏ)) • cross3 gradρ v = 0 from hzero)
      rcases hmul with hcoeff | hcross
      · exact (hscale hcoeff).elim
      · exact hcross
    exact (cross3_eq_zero_iff_parallel gradρ v).mp hcross
  · intro hparallel
    have hcross :=
      (cross3_eq_zero_iff_parallel gradρ v).mpr hparallel
    simp [finiteTransverseShear, hcross]

/-- Parallel density gradient and phase velocity produce zero
transverse shear. -/
theorem finiteTransverseShear_eq_zero_of_parallel
    (m ℏ c : ℝ) (gradρ : Vec3) :
    finiteTransverseShear m ℏ gradρ (c • gradρ) = 0 := by
  simp [finiteTransverseShear, cross3_smul_right, cross3_self]

/-- Exact squared-magnitude formula for the transverse shear. The
shear magnitude is the Gram determinant of the density-gradient and
phase-velocity pair, multiplied by the square of the physical prefactor.
No nonzero or normalization assumptions on the inputs or parameters
are needed. -/
theorem finiteTransverseShear_normSq_lagrange
    (m ℏ : ℝ) (gradρ v : Vec3) :
    normSq3 (finiteTransverseShear m ℏ gradρ v) =
      (m / (2 * ℏ)) ^ 2 *
        (normSq3 gradρ * normSq3 v - (dot3 gradρ v) ^ 2) := by
  change normSq3 ((m / (2 * ℏ)) • cross3 gradρ v) = _
  have hscale :
      normSq3 ((m / (2 * ℏ)) • cross3 gradρ v) =
        (m / (2 * ℏ)) ^ 2 * normSq3 (cross3 gradρ v) := by
    simp [normSq3, dot3]
    ring
  rw [hscale, normSq3_cross3]
  ring

end

end CRPCRD
