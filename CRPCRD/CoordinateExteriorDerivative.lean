import Mathlib
import CRPCRD.GeneralOneFormPullback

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

This is the pointwise first-derivative formula for dA. Under a C²
assumption, the module proves that the exterior derivative of an exact
one-form vanishes. Pullback naturality is established for affine maps,
and pulled-back exact forms are closed under the stated regularity
conditions. General nonlinear pullback naturality, Stokes' theorem,
and exterior differentiation on general bundles remain outside this file.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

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

/-- Naturality of the exterior derivative under a continuous
linear pullback. Since the derivative of the linear map is the map
itself, no second-derivative term occurs. The one-form is assumed
differentiable at the image point. -/
theorem coordinateExteriorDerivative_pullback_linear
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E →L[ℝ] F) (A : CoordinateRealOneForm F)
    (x u v : E)
    (hA : DifferentiableAt ℝ A (q x)) :
    coordinateExteriorDerivative
        (pullbackOneForm (fun y : E => q y) A) x u v =
      coordinateExteriorDerivative A (q x) (q u) (q v) := by
  let C : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ E F ℝ) q
  have hqderiv (y : E) : fderiv ℝ (fun z : E => q z) y = q :=
    q.hasFDerivAt.fderiv
  have hpb : pullbackOneForm (fun y : E => q y) A =
      fun y => C (A (q y)) := by
    funext y
    simp [pullbackOneForm, C, hqderiv y,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have hC : DifferentiableAt ℝ C (A (q x)) := C.differentiableAt
  have hCA : DifferentiableAt ℝ (fun z : F => C (A z)) (q x) :=
    hC.comp (q x) hA
  have hderiv (w z : E) :
      (fderiv ℝ (fun y : E => C (A (q y))) x w) z =
        fderiv ℝ A (q x) (q w) (q z) := by
    calc
      (fderiv ℝ (fun y : E => C (A (q y))) x w) z =
          (((fderiv ℝ (fun y : F => C (A y)) (q x)).comp q) w) z := by
            rw [show (fun y : E => C (A (q y))) = (fun z : F => C (A z)) ∘ q by rfl,
              fderiv_comp x hCA q.differentiableAt]
      _ = fderiv ℝ A (q x) (q w) (q z) := by
            rw [show (fun z : F => C (A z)) = C ∘ A by rfl,
              fderiv_comp (q x) hC hA]
            simp [C, ContinuousLinearMap.flip_apply,
              ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rw [hpb]
  change
    (fderiv ℝ (fun y : E => C (A (q y))) x u) v -
      (fderiv ℝ (fun y : E => C (A (q y))) x v) u =
        coordinateExteriorDerivative A (q x) (q u) (q v)
  rw [hderiv u v, hderiv v u]
  simp [Function.comp_def, ContinuousLinearMap.comp_apply]

/-- Naturality of the coordinate exterior derivative under an
affine pullback. The map has the form q(y) = L(y) + b, so its
Fréchet derivative is the fixed continuous linear map L. -/
theorem coordinateExteriorDerivative_pullback_affine
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b)
    (A : CoordinateRealOneForm F) (x u v : E)
    (hA : DifferentiableAt ℝ A (q x)) :
    coordinateExteriorDerivative (pullbackOneForm q A) x u v =
      coordinateExteriorDerivative A (q x) (L u) (L v) := by
  let C : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ E F ℝ) L
  have hqEq : q = fun y => L y + b := funext hq
  have hqdiff : DifferentiableAt ℝ q x := by
    rw [hqEq]
    exact L.differentiableAt.add (differentiableAt_const b)
  have hqderiv (y : E) : fderiv ℝ q y = L := by
    rw [hqEq, fderiv_add L.differentiableAt (differentiableAt_const b)]
    simp
  have hpb : pullbackOneForm q A = fun y => C (A (q y)) := by
    funext y
    simp [pullbackOneForm, C, hqderiv y,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have hC : DifferentiableAt ℝ C (A (q x)) := C.differentiableAt
  have hCA : DifferentiableAt ℝ (fun z : F => C (A z)) (q x) :=
    hC.comp (q x) hA
  have hderiv (w z : E) :
      (fderiv ℝ (fun y : E => C (A (q y))) x w) z =
        fderiv ℝ A (q x) (L w) (L z) := by
    calc
      (fderiv ℝ (fun y : E => C (A (q y))) x w) z =
          (((fderiv ℝ (fun y : F => C (A y)) (q x)).comp L) w) z := by
            rw [show (fun y : E => C (A (q y))) = (fun z : F => C (A z)) ∘ q by rfl,
              fderiv_comp x hCA hqdiff, hqderiv x]
      _ = fderiv ℝ A (q x) (L w) (L z) := by
            rw [show (fun z : F => C (A z)) = C ∘ A by rfl,
              fderiv_comp (q x) hC hA]
            simp [C, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
              ContinuousLinearMap.comp_apply]
  rw [hpb]
  change
    (fderiv ℝ (fun y : E => C (A (q y))) x u) v -
      (fderiv ℝ (fun y : E => C (A (q y))) x v) u =
        coordinateExteriorDerivative A (q x) (L u) (L v)
  rw [hderiv u v, hderiv v u]
  rfl

/-- The exterior derivative of an exact one-form vanishes for a C²
potential. This is the local identity d(dχ) = 0, obtained from
symmetry of the second Fréchet derivative. -/
theorem coordinateExteriorDerivative_exact_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (x u v : E)
    (hχ : ContDiffAt ℝ 2 χ x) :
    coordinateExteriorDerivative (exactRealOneForm χ) x u v = 0 := by
  have hs : IsSymmSndFDerivAt ℝ χ x :=
    hχ.isSymmSndFDerivAt (by simp [minSmoothness])
  have hsymm :
      (fderiv ℝ (exactRealOneForm χ) x u) v =
        (fderiv ℝ (exactRealOneForm χ) x v) u := by
    simpa [exactRealOneForm] using hs u v
  change
    (fderiv ℝ (exactRealOneForm χ) x u) v -
      (fderiv ℝ (exactRealOneForm χ) x v) u = 0
  exact sub_eq_zero.mpr hsymm

/-- The pullback of an exact one-form is closed for any
differentiable map whose composed potential is C² at the point.
This combines the chain rule for exact one-forms with d(dχ) = 0. -/
theorem coordinateExteriorDerivative_pullback_exact_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (χ : F → ℝ) (x u v : E)
    (hχ : Differentiable ℝ χ)
    (hq : Differentiable ℝ q)
    (hcomp : ContDiffAt ℝ 2 (χ ∘ q) x) :
    coordinateExteriorDerivative
        (pullbackOneForm q (exactRealOneForm χ)) x u v = 0 := by
  rw [pullbackOneForm_exact_fun q χ hχ hq]
  exact coordinateExteriorDerivative_exact_zero (χ ∘ q) x u v hcomp

/-- Adding an exact one-form leaves the exterior derivative unchanged
under a C² potential and differentiability of the original one-form.
This is the local abelian gauge-invariance identity for curvature. -/
theorem coordinateExteriorDerivative_add_exact_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CoordinateRealOneForm E) (χ : E → ℝ)
    (x u v : E)
    (hA : DifferentiableAt ℝ A x)
    (hExact : DifferentiableAt ℝ (exactRealOneForm χ) x)
    (hχ : ContDiffAt ℝ 2 χ x) :
    coordinateExteriorDerivative
        (fun y => A y + exactRealOneForm χ y) x u v =
      coordinateExteriorDerivative A x u v := by
  have hs : IsSymmSndFDerivAt ℝ χ x :=
    hχ.isSymmSndFDerivAt (by simp [minSmoothness])
  rw [coordinateExteriorDerivative, fderiv_add hA hExact]
  simp only [ContinuousLinearMap.add_apply]
  have hsymm :
      (fderiv ℝ (exactRealOneForm χ) x u) v =
        (fderiv ℝ (exactRealOneForm χ) x v) u := by
    simpa [exactRealOneForm] using hs u v
  rw [hsymm]
  simp [coordinateExteriorDerivative]
  ring

/-- A constant one-form has zero exterior derivative. -/
theorem coordinateExteriorDerivative_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₀ : E →L[ℝ] ℝ) (x u v : E) :
    coordinateExteriorDerivative (fun _ : E => A₀) x u v = 0 := by
  simp [coordinateExteriorDerivative]

end

end CRPCRD.Omnidirectional
