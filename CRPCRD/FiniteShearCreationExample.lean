import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite transverse-shear creation example

A pointwise coordinate specialization of the algebraic creation
mechanism in Proposition 22.11 of "Complementary Relational Dynamics
and Three-Dimensional Closure".

The source evaluates the shear-generation rate at a point where the
Gaussian density gradient is along the x direction and the potential
gradient λ dy is along y. Their cross product gives a nonzero z
component λ/(ℏ e). This module verifies that finite coordinate
calculation only; it does not derive the Schrödinger/Madelung
evolution equation or the time derivative formula from a PDE.
-/

namespace CRPCRD

open SpatialClosure

/-- Density gradient of the Gaussian example at (1,0,0). -/
def finiteGaussianDensityGradient : Vec3 :=
  ![-2 / Real.exp 1, 0, 0]

/-- Transverse potential gradient for V(x,y,z)=λxy at (1,0,0). -/
def finiteTransversePotentialGradient (λ : ℝ) : Vec3 :=
  ![0, λ, 0]

/-- Pointwise shear-generation rate given by
−(1/(2ℏ)) ∇ρ × ∇V in the source calculation. -/
def finiteShearCreationRate (ℏ λ : ℝ) : Vec3 :=
  -(1 / (2 * ℏ)) •
    cross3 finiteGaussianDensityGradient
      (finiteTransversePotentialGradient λ)

/-- The pointwise creation rate is exactly λ/(ℏe) in the z direction. -/
theorem finiteShearCreationRate_eq
    (ℏ λ : ℝ) (hℏ : ℏ ≠ 0) :
    finiteShearCreationRate ℏ λ =
      ![0, 0, λ / (ℏ * Real.exp 1)] := by
  ext i
  fin_cases i <;>
    simp [finiteShearCreationRate, finiteGaussianDensityGradient,
      finiteTransversePotentialGradient, cross3] <;>
    field_simp [hℏ, ne_of_gt (Real.exp_pos 1)] <;>
    ring

/-- A nonzero transverse potential gradient creates a nonzero
pointwise shear-generation rate when ℏ is nonzero. -/
theorem finiteShearCreationRate_ne_zero
    (ℏ λ : ℝ) (hℏ : ℏ ≠ 0) (hλ : λ ≠ 0) :
    finiteShearCreationRate ℏ λ ≠ 0 := by
  intro hzero
  have hcomponent := congrFun hzero 2
  rw [finiteShearCreationRate_eq ℏ λ hℏ] at hcomponent
  have hden : ℏ * Real.exp 1 ≠ 0 :=
    mul_ne_zero hℏ (ne_of_gt (Real.exp_pos 1))
  have hvalue : λ / (ℏ * Real.exp 1) ≠ 0 :=
    div_ne_zero hλ hden
  simp at hcomponent
  exact hvalue hcomponent

end CRPCRD
