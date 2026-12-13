import Mathlib
import CRPCRD.CoordinateExteriorDerivative

/-!
# Local abelian curvature of a real connection potential

This module packages the antisymmetrized Fréchet derivative from
CoordinateExteriorDerivative as the local curvature of an abelian
connection potential. It proves additivity in the potential,
vanishing for exact and constant potentials, and invariance under
a C² exact gauge shift.

The result is local on real normed vector spaces. It proves
curvature naturality for affine pullbacks, including continuous
linear maps, and closedness of pulled-back exact one-forms under the
stated regularity assumptions. It is not a construction of a
principal-bundle connection; general nonlinear curvature naturality,
Stokes' theorem, and holonomy by integration remain outside this module.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- A real abelian connection potential represented by a one-form. -/
abbrev CoordinateAbelianConnection (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  CoordinateRealOneForm E

/-- The local curvature of an abelian connection potential,
represented by the antisymmetrized Fréchet derivative. -/
def coordinateAbelianCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u v : E) : ℝ :=
  coordinateExteriorDerivative A x u v


/-- Curvature is alternating in its tangent arguments. -/
theorem coordinateAbelianCurvature_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u v : E) :
    coordinateAbelianCurvature A x u v =
      -coordinateAbelianCurvature A x v u := by
  exact coordinateExteriorDerivative_swap A x u v

/-- Curvature vanishes on repeated tangent arguments. -/
theorem coordinateAbelianCurvature_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u : E) :
    coordinateAbelianCurvature A x u u = 0 := by
  exact coordinateExteriorDerivative_self A x u

/-- Curvature is additive in its first tangent argument. -/
theorem coordinateAbelianCurvature_add_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u v w : E) :
    coordinateAbelianCurvature A x (u + v) w =
      coordinateAbelianCurvature A x u w +
        coordinateAbelianCurvature A x v w := by
  exact coordinateExteriorDerivative_add_left A x u v w

/-- Curvature is additive in its second tangent argument. -/
theorem coordinateAbelianCurvature_add_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u v w : E) :
    coordinateAbelianCurvature A x u (v + w) =
      coordinateAbelianCurvature A x u v +
        coordinateAbelianCurvature A x u w := by
  exact coordinateExteriorDerivative_add_right A x u v w

/-- Curvature is homogeneous in its first tangent argument. -/
theorem coordinateAbelianCurvature_smul_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x : E) (r : ℝ) (u v : E) :
    coordinateAbelianCurvature A x (r • u) v =
      r * coordinateAbelianCurvature A x u v := by
  exact coordinateExteriorDerivative_smul_left A x r u v

/-- Curvature is homogeneous in its second tangent argument. -/
theorem coordinateAbelianCurvature_smul_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x : E) (r : ℝ) (u v : E) :
    coordinateAbelianCurvature A x u (r • v) =
      r * coordinateAbelianCurvature A x u v := by
  exact coordinateExteriorDerivative_smul_right A x r u v

/-- Curvature is additive in the abelian connection potential. -/
theorem coordinateAbelianCurvature_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : CoordinateAbelianConnection E) (x u v : E)
    (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) :
    coordinateAbelianCurvature (fun y => A y + B y) x u v =
      coordinateAbelianCurvature A x u v +
        coordinateAbelianCurvature B x u v := by
  simp only [coordinateAbelianCurvature, coordinateExteriorDerivative,
    fderiv_add hA hB, ContinuousLinearMap.add_apply]
  ring

/-- Pulling back an exact connection potential along a
differentiable map yields zero local abelian curvature whenever
the composed potential is C² at the point. -/
theorem coordinateAbelianCurvature_pullback_exact_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (χ : F → ℝ) (x u v : E)
    (hχ : Differentiable ℝ χ)
    (hq : Differentiable ℝ q)
    (hcomp : ContDiffAt ℝ 2 (χ ∘ q) x) :
    coordinateAbelianCurvature
        (pullbackOneForm q (exactRealOneForm χ)) x u v = 0 := by
  exact coordinateExteriorDerivative_pullback_exact_zero
    q χ x u v hχ hq hcomp

/-- A C² exact gauge shift leaves the local abelian curvature
unchanged. -/
theorem coordinateAbelianCurvature_gauge_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (χ : E → ℝ)
    (x u v : E)
    (hA : DifferentiableAt ℝ A x)
    (hExact : DifferentiableAt ℝ (exactRealOneForm χ) x)
    (hχ : ContDiffAt ℝ 2 χ x) :
    coordinateAbelianCurvature
        (fun y => A y + exactRealOneForm χ y) x u v =
      coordinateAbelianCurvature A x u v := by
  exact coordinateExteriorDerivative_add_exact_eq
    A χ x u v hA hExact hχ

/-- The curvature of an exact C² connection potential vanishes. -/
theorem coordinateAbelianCurvature_exact_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (x u v : E)
    (hχ : ContDiffAt ℝ 2 χ x) :
    coordinateAbelianCurvature (exactRealOneForm χ) x u v = 0 := by
  exact coordinateExteriorDerivative_exact_zero χ x u v hχ

/-- The local abelian curvature obeys pullback naturality along
affine maps between real normed spaces. -/
theorem coordinateAbelianCurvature_pullback_affine
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b)
    (A : CoordinateAbelianConnection F) (x u v : E)
    (hA : DifferentiableAt ℝ A (q x)) :
    coordinateAbelianCurvature (pullbackOneForm q A) x u v =
      coordinateAbelianCurvature A (q x) (L u) (L v) := by
  exact coordinateExteriorDerivative_pullback_affine q L b hq A x u v hA

/-- The local abelian curvature obeys pullback naturality along
continuous linear maps. This is the curvature form of the chain-rule
identity for the coordinate exterior derivative. -/
theorem coordinateAbelianCurvature_pullback_linear
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E →L[ℝ] F) (A : CoordinateAbelianConnection F)
    (x u v : E)
    (hA : DifferentiableAt ℝ A (q x)) :
    coordinateAbelianCurvature
        (pullbackOneForm (fun y : E => q y) A) x u v =
      coordinateAbelianCurvature A (q x) (q u) (q v) := by
  exact coordinateExteriorDerivative_pullback_linear q A x u v hA

/-- Constant abelian connection potentials have zero local curvature. -/
theorem coordinateAbelianCurvature_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₀ : E →L[ℝ] ℝ) (x u v : E) :
    coordinateAbelianCurvature (fun _ : E => A₀) x u v = 0 := by
  exact coordinateExteriorDerivative_const A₀ x u v


/-- Negating an abelian connection potential negates its local
curvature. No differentiability hypothesis is needed for this
identity, since the Fréchet derivative is defined at every point. -/
theorem coordinateAbelianCurvature_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x u v : E) :
    coordinateAbelianCurvature (fun y => -A y) x u v =
      -coordinateAbelianCurvature A x u v := by
  simp [coordinateAbelianCurvature, coordinateExteriorDerivative,
    fderiv_neg]
  ring

/-- Scaling an abelian connection potential by a real scalar
scales its local curvature by the same scalar. Differentiability
at the point is the hypothesis needed for the Fréchet derivative
to respect this scalar multiplication. -/
theorem coordinateAbelianCurvature_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateAbelianConnection E) (x : E) (r : ℝ)
    (u v : E) (hA : DifferentiableAt ℝ A x) :
    coordinateAbelianCurvature (fun y => r • A y) x u v =
      r * coordinateAbelianCurvature A x u v := by
  simp [coordinateAbelianCurvature, coordinateExteriorDerivative,
    fderiv_const_smul hA r]
  ring

/-- Subtraction of connection potentials induces subtraction of
their local abelian curvatures. This follows from additivity and
the negation law. -/
theorem coordinateAbelianCurvature_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : CoordinateAbelianConnection E) (x u v : E)
    (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) :
    coordinateAbelianCurvature (fun y => A y - B y) x u v =
      coordinateAbelianCurvature A x u v -
        coordinateAbelianCurvature B x u v := by
  have hNeg : DifferentiableAt ℝ (fun y => -B y) x := hB.neg
  have hAdd := coordinateAbelianCurvature_add
    A (fun y => -B y) x u v hA hNeg
  rw [coordinateAbelianCurvature_neg B x u v] at hAdd
  simpa [sub_eq_add_neg] using hAdd

end

end CRPCRD.Omnidirectional
