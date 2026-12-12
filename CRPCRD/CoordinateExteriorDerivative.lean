import Mathlib

/-!
# Coordinate exterior derivative of a real one-form

This file formalizes the antisymmetrized Fréchet derivative of a
real one-form on a real normed space. For a one-form A, its exterior
derivative on tangent vectors u and v is represented by

  (D A(x)[u])(v) - (D A(x)[v])(u).

The construction is coordinate-free at the level of real normed
spaces and uses the Fréchet derivative. The file proves its
antisymmetry, vanishing on repeated arguments, and linearity in each
tangent argument, together with the vanishing for constant one-forms.

This is the pointwise first-derivative formula for dA. It does not
yet establish the second-derivative identities needed for d(dχ)=0,
nor the naturality of d under arbitrary nonlinear pullbacks, Stokes'
theorem, or the identification with the curvature of a connection
on a general bundle.
-/

namespace CRPCRD.Omnidirectional

/-- A real one-form represented by a field of continuous linear maps. -/
abbrev CoordinateRealOneForm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] ℝ

/-- The coordinate-free antisymmetrized derivative of a real
one-form, evaluated on two tangent vectors. -/
def coordinateExteriorDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x u v : E) : ℝ :=
  (fderiv ℝ A x u) v - (fderiv ℝ A x v) u

/-- The exterior derivative is antisymmetric in its tangent vectors. -/
theorem coordinateExteriorDerivative_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x u v : E) :
    coordinateExteriorDerivative A x u v =
      -coordinateExteriorDerivative A x v u := by
  simp [coordinateExteriorDerivative]
  ring

/-- The exterior derivative vanishes when its two tangent arguments
coincide, as required of an alternating two-form. -/
theorem coordinateExteriorDerivative_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x u : E) :
    coordinateExteriorDerivative A x u u = 0 := by
  simp [coordinateExteriorDerivative]

/-- Additivity in the first tangent argument. -/
theorem coordinateExteriorDerivative_add_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x u v w : E) :
    coordinateExteriorDerivative A x (u + v) w =
      coordinateExteriorDerivative A x u w +
        coordinateExteriorDerivative A x v w := by
  simp [coordinateExteriorDerivative, map_add]
  ring

/-- Additivity in the second tangent argument. -/
theorem coordinateExteriorDerivative_add_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x u v w : E) :
    coordinateExteriorDerivative A x u (v + w) =
      coordinateExteriorDerivative A x u v +
        coordinateExteriorDerivative A x u w := by
  simp [coordinateExteriorDerivative, map_add]
  ring

/-- Real homogeneity in the first tangent argument. -/
theorem coordinateExteriorDerivative_smul_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x : E) (r : ℝ) (u v : E) :
    coordinateExteriorDerivative A x (r • u) v =
      r * coordinateExteriorDerivative A x u v := by
  simp [coordinateExteriorDerivative, map_smul]
  ring

/-- Real homogeneity in the second tangent argument. -/
theorem coordinateExteriorDerivative_smul_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (x : E) (r : ℝ) (u v : E) :
    coordinateExteriorDerivative A x u (r • v) =
      r * coordinateExteriorDerivative A x u v := by
  simp [coordinateExteriorDerivative, map_smul]
  ring

/-- A constant one-form has zero exterior derivative. -/
theorem coordinateExteriorDerivative_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₀ : E →L[ℝ] ℝ) (x u v : E) :
    coordinateExteriorDerivative (fun _ : E => A₀) x u v = 0 := by
  simp [coordinateExteriorDerivative]

end CRPCRD.Omnidirectional
