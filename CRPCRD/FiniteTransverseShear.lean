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
  simp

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
  rw [← mul_assoc, inv_mul_cancel₀ hρ, mul_one]

/-- Parallel density gradient and phase velocity produce zero
transverse shear. -/
theorem finiteTransverseShear_eq_zero_of_parallel
    (m ℏ c : ℝ) (gradρ : Vec3) :
    finiteTransverseShear m ℏ gradρ (c • gradρ) = 0 := by
  simp [finiteTransverseShear, cross3_smul_right, cross3_self]

end CRPCRD
