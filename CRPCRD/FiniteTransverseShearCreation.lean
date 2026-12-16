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

noncomputable section

/-- Density gradient at (1,0,0) for the Gaussian
exp(-(x²+y²+z²)), with e standing for exp(1). -/
def gaussianDensityGradientAtPoint (e : ℝ) : Vec3 :=
  ![-2 / e, 0, 0]

/-- Gradient of the potential lamxy at (1,0,0). -/
def transversePotentialGradientAtPoint (lam : ℝ) : Vec3 :=
  ![0, lam, 0]

/-- Initial shear source -⋆(dρ ∧ dV)/(2ℏ), represented by the
oriented coordinate cross product. -/
def gaussianTransverseShearSource
    (e ℏ lam : ℝ) : Vec3 :=
  -(1 / (2 * ℏ)) •
    cross3 (gaussianDensityGradientAtPoint e)
      (transversePotentialGradientAtPoint lam)

/-- Exact coordinate evaluation of the source in Proposition 22.11. -/
theorem gaussianTransverseShearSource_exact
    (e ℏ lam : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    gaussianTransverseShearSource e ℏ lam =
      ![0, 0, lam / (ℏ * e)] := by
  ext i
  fin_cases i <;>
    simp [gaussianTransverseShearSource,
      gaussianDensityGradientAtPoint,
      transversePotentialGradientAtPoint, cross3] <;>
    field_simp [he, hℏ] <;> ring

/-- A nonzero transverse potential coefficient produces a nonzero
initial shear source at the selected point. -/
theorem gaussianTransverseShearSource_ne_zero
    (e ℏ lam : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0)
    (hlam : lam ≠ 0) :
    gaussianTransverseShearSource e ℏ lam ≠ 0 := by
  rw [gaussianTransverseShearSource_exact e ℏ lam he hℏ]
  intro hzero
  have hlast := congrArg (fun v : Vec3 => v 2) hzero
  simp at hlast
  apply hlam
  field_simp [hℏ, he] at hlast
  exact hlast

end

end CRPCRD.SpatialClosure
