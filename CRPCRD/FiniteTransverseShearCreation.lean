import Mathlib
import CRPCRD.CrossProduct

/-!
# Explicit finite transverse-shear creation source

A pointwise coordinate formalization of the algebraic evaluation in
Proposition 22.11, equations (234)--(239), of
"Complementary Relational Dynamics and Three-Dimensional Closure".

At the selected point, the Gaussian density gradient and the
transverse potential gradient have a nonzero cross product. The
result isolates the nonzero source term; it does not formalize the
Schrödinger evolution or the derivation of the Madelung equation.
-/

namespace CRPCRD.SpatialClosure

/-- Density gradient at (1,0,0) for the Gaussian
exp(-(x²+y²+z²)), with e standing for exp(1). -/
def gaussianDensityGradientAtPoint (e : ℝ) : Vec3 :=
  ![-2 / e, 0, 0]

/-- Gradient of the potential λxy at (1,0,0). -/
def transversePotentialGradientAtPoint (λ : ℝ) : Vec3 :=
  ![0, λ, 0]

/-- Initial shear source -⋆(dρ ∧ dV)/(2ℏ), represented by the
oriented coordinate cross product. -/
def gaussianTransverseShearSource
    (e ℏ λ : ℝ) : Vec3 :=
  -(1 / (2 * ℏ)) •
    cross3 (gaussianDensityGradientAtPoint e)
      (transversePotentialGradientAtPoint λ)

/-- Exact coordinate evaluation of the source in Proposition 22.11. -/
theorem gaussianTransverseShearSource_exact
    (e ℏ λ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    gaussianTransverseShearSource e ℏ λ =
      ![0, 0, λ / (ℏ * e)] := by
  ext i
  fin_cases i <;>
    simp [gaussianTransverseShearSource,
      gaussianDensityGradientAtPoint,
      transversePotentialGradientAtPoint, cross3] <;>
    field_simp <;> ring

/-- A nonzero transverse potential coefficient produces a nonzero
initial shear source at the selected point. -/
theorem gaussianTransverseShearSource_ne_zero
    (e ℏ λ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0)
    (hλ : λ ≠ 0) :
    gaussianTransverseShearSource e ℏ λ ≠ 0 := by
  rw [gaussianTransverseShearSource_exact e ℏ λ he hℏ]
  intro hzero
  have hlast := congrArg (fun v : Vec3 => v 2) hzero
  simp at hlast
  exact hλ (div_eq_zero_iff.mp hlast |>.resolve_right
    (mul_ne_zero hℏ he))

end CRPCRD.SpatialClosure
