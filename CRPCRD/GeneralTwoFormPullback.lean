import Mathlib

/-!
# Pullback of continuous real two-forms

A continuous-calculus formalization of the two-form pullback operation
used in the curvature part of Proposition 11.2, equation (118), of
"Omnidirectional Complementary Relational Dynamics".

A real two-form is represented as a continuous alternating bilinear
map. Its pullback along a differentiable map is obtained by
precomposing both arguments with the Fréchet derivative. The module
proves the evaluation formula and functoriality under composition.

This module defines pullback of a two-form as an independent
differential-geometric operation. It does not define the exterior
derivative of a one-form, does not prove that curvature is dA, and
does not establish the curvature identity q*F = F_M from the paper
without that missing construction. It also does not define loop
holonomy or integration.
-/

namespace CRPCRD.Omnidirectional

/-- A continuous real two-form on a real normed vector space. -/
abbrev RealTwoForm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℝ

/-- Pull back a continuous two-form by applying the Fréchet derivative
to each of its two vector arguments. -/
def pullbackTwoForm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Fcurv : RealTwoForm F) : RealTwoForm E :=
  fun x => Fcurv.compContinuousLinearMap (fderiv ℝ q x)

/-- Evaluation of the pulled-back two-form on two tangent vectors. -/
theorem pullbackTwoForm_apply
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Fcurv : RealTwoForm F) (x : E)
    (v : Fin 2 → E) :
    pullbackTwoForm q Fcurv x v =
      Fcurv (fun i => fderiv ℝ q x (v i)) := by
  rfl

/-- Pullback of a continuous two-form is functorial under composition.
The differentiability assumptions are local at the points where the
Fréchet chain rule is applied. -/
theorem pullbackTwoForm_comp
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) (Ω : RealTwoForm G) (x : E)
    (hq : DifferentiableAt ℝ q (r x))
    (hr : DifferentiableAt ℝ r x) :
    pullbackTwoForm r (pullbackTwoForm q Ω) x =
      pullbackTwoForm (q ∘ r) Ω x := by
  ext v
  simp only [pullbackTwoForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [fderiv_comp x hq hr]

/-- Pullback of a two-form is additive in the form. -/
theorem pullbackTwoForm_add
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Ω Ψ : RealTwoForm F) (x : E) :
    pullbackTwoForm q (Ω + Ψ) x =
      pullbackTwoForm q Ω x + pullbackTwoForm q Ψ x := by
  ext v
  simp [pullbackTwoForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

end CRPCRD.Omnidirectional
