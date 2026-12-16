import Mathlib

/-!
# Pullback of real one-forms and exact gauge shifts

A Fréchet-calculus formalization of the chain-rule part of
Proposition 11.2, equations (117)--(118), in
"Omnidirectional Complementary Relational Dynamics".

A real one-form on a normed real vector space is represented
pointwise by a continuous linear functional. Its pullback is
defined by precomposition with the Fréchet derivative. The module
proves functoriality of pullback and compatibility with exact
gauge shifts dχ. These are genuine Fréchet-derivative identities,
not merely finite-graph cochain identities.

The module does not impose base-point regularity on arbitrary one-form
fields and does not define the exterior derivative of a general one-form, curvature, integration over loops or surfaces, principal
bundles, or a Stokes theorem. In particular, it formalizes the
chain-rule content of (118), not the full curvature and holonomy
claims of (118)--(119).
-/

namespace CRPCRD.Omnidirectional

/-- A real one-form on a real normed vector space, represented
as a pointwise continuous linear functional. -/
abbrev RealOneForm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] ℝ

/-- Pullback of a real one-form along a differentiable map,
defined using the Fréchet derivative at each point. -/
def pullbackOneForm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (A : RealOneForm F) : RealOneForm E :=
  fun x => (A (q x)).comp (fderiv ℝ q x)

/-- The exact one-form dχ associated with a scalar potential χ. -/
def exactRealOneForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) : RealOneForm E :=
  fun x => fderiv ℝ χ x

/-- An exact gauge shift A ↦ A + dχ of a real one-form. -/
def addExactGaugeTerm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealOneForm E) (χ : E → ℝ) : RealOneForm E :=
  fun x => A x + exactRealOneForm χ x


/-- For an affine map y ↦ L y + b, the pullback of a one-form
at x is the one-form at L x + b precomposed with L. -/
theorem pullbackOneForm_affine
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b)
    (A : RealOneForm F) (x : E) :
    pullbackOneForm q A x = (A (L x + b)).comp L := by
  have hqEq : q = fun y => L y + b := funext hq
  have hqderiv : fderiv ℝ q x = L := by
    rw [hqEq, fderiv_add L.differentiableAt
      (differentiableAt_const b)]
    simp
  simp [pullbackOneForm, hq x, hqderiv]


/-- Pullback is additive in the one-form. -/
theorem pullbackOneForm_add
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (A B : RealOneForm F) (x : E) :
    pullbackOneForm q (fun y => A y + B y) x =
      pullbackOneForm q A x + pullbackOneForm q B x := by
  ext v
  simp [pullbackOneForm, ContinuousLinearMap.comp_apply]

/-- Pullback of an exact one-form is the exact one-form of the
composed potential. This is the Fréchet chain rule in one-form form. -/
theorem pullbackOneForm_exact
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (χ : F → ℝ) (x : E)
    (hχ : DifferentiableAt ℝ χ (q x))
    (hq : DifferentiableAt ℝ q x) :
    pullbackOneForm q (exactRealOneForm χ) x =
      exactRealOneForm (χ ∘ q) x := by
  ext v
  simp only [pullbackOneForm, exactRealOneForm,
    ContinuousLinearMap.comp_apply]
  rw [fderiv_comp x hχ hq]
  rfl

/-- Pullback commutes with exact gauge shifts:
q* (A + dχ) = q*A + d(χ ∘ q).
This proves the differential-calculus content of the gauge
covariance formula in equation (118). -/
theorem pullbackOneForm_gauge_shift
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (A : RealOneForm F) (χ : F → ℝ) (x : E)
    (hχ : DifferentiableAt ℝ χ (q x))
    (hq : DifferentiableAt ℝ q x) :
    pullbackOneForm q (addExactGaugeTerm A χ) x =
      addExactGaugeTerm (pullbackOneForm q A) (χ ∘ q) x := by
  change pullbackOneForm q
    (fun y => A y + exactRealOneForm χ y) x = _
  rw [pullbackOneForm_add, pullbackOneForm_exact q χ x hχ hq]
  rfl

/-- Pullback is functorial under composition:
(r followed by q)*A = r*(q*A).
The differentiability assumptions are local at the points
where the Fréchet chain rule is applied. -/
theorem pullbackOneForm_comp
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) (A : RealOneForm G) (x : E)
    (hq : DifferentiableAt ℝ q (r x))
    (hr : DifferentiableAt ℝ r x) :
    pullbackOneForm r (pullbackOneForm q A) x =
      pullbackOneForm (q ∘ r) A x := by
  ext v
  simp only [pullbackOneForm, ContinuousLinearMap.comp_apply]
  rw [fderiv_comp x hq hr]
  simp [Function.comp_def]


/-- Pullback of a one-form commutes with real scalar multiplication
in the one-form argument. -/
theorem pullbackOneForm_smul
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (r : ℝ) (A : RealOneForm F) (x : E) :
    pullbackOneForm q (fun y => r • A y) x =
      r • pullbackOneForm q A x := by
  ext v
  simp [pullbackOneForm, ContinuousLinearMap.comp_apply]

/-- The pullback of the zero one-form is zero. -/
theorem pullbackOneForm_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (x : E) :
    pullbackOneForm q (fun _ : F => (0 : F →L[ℝ] ℝ)) x = 0 := by
  ext v
  simp [pullbackOneForm]


/-- Pullback along the identity map leaves a one-form unchanged. -/
theorem pullbackOneForm_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealOneForm E) (x : E) :
    pullbackOneForm (fun y : E => y) A x = A x := by
  ext v
  simp [pullbackOneForm]

/-- Pullback of a one-form along a constant map is zero. -/
theorem pullbackOneForm_const
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    (A : RealOneForm F) (x : E) :
    pullbackOneForm q A x = 0 := by
  have hqEq : q = fun _ : E => c := funext hq
  subst q
  ext v
  simp [pullbackOneForm]


/-- Under global differentiability assumptions, the pointwise
composition law assembles into equality of one-form fields. -/
theorem pullbackOneForm_comp_fun
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) (A : RealOneForm G)
    (hq : Differentiable ℝ q) (hr : Differentiable ℝ r) :
    pullbackOneForm r (pullbackOneForm q A) =
      pullbackOneForm (q ∘ r) A := by
  funext x
  exact pullbackOneForm_comp q r A x (hq (r x)) (hr x)


/-- For globally differentiable q and χ, pullback of the exact
one-form is an equality of complete one-form fields. -/
theorem pullbackOneForm_exact_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (χ : F → ℝ)
    (hχ : Differentiable ℝ χ) (hq : Differentiable ℝ q) :
    pullbackOneForm q (exactRealOneForm χ) =
      exactRealOneForm (χ ∘ q) := by
  funext x
  exact pullbackOneForm_exact q χ x (hχ (q x)) (hq x)

/-- The exact-gauge pullback law holds as an equality of complete
one-form fields under global differentiability assumptions. -/
theorem pullbackOneForm_gauge_shift_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (A : RealOneForm F) (χ : F → ℝ)
    (hχ : Differentiable ℝ χ) (hq : Differentiable ℝ q) :
    pullbackOneForm q (addExactGaugeTerm A χ) =
      addExactGaugeTerm (pullbackOneForm q A) (χ ∘ q) := by
  funext x
  exact pullbackOneForm_gauge_shift q A χ x
    (hχ (q x)) (hq x)


/-- The affine one-form pullback formula holds as an equality of
complete one-form fields. -/
theorem pullbackOneForm_affine_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b) (A : RealOneForm F) :
    pullbackOneForm q A = fun x => (A (L x + b)).comp L := by
  funext x
  exact pullbackOneForm_affine q L b hq A x


/-- Additivity of pullback as an equality of complete one-form fields. -/
theorem pullbackOneForm_add_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (A B : RealOneForm F) :
    pullbackOneForm q (fun y => A y + B y) =
      fun x => pullbackOneForm q A x + pullbackOneForm q B x := by
  funext x
  exact pullbackOneForm_add q A B x

/-- Scalar homogeneity of pullback as an equality of complete
one-form fields. -/
theorem pullbackOneForm_smul_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (r : ℝ) (A : RealOneForm F) :
    pullbackOneForm q (fun y => r • A y) =
      fun x => r • pullbackOneForm q A x := by
  funext x
  exact pullbackOneForm_smul q r A x

/-- The zero one-form pulls back to the zero field. -/
theorem pullbackOneForm_zero_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) :
    pullbackOneForm q (fun _ : F => (0 : F →L[ℝ] ℝ)) =
      fun _ => 0 := by
  funext x
  exact pullbackOneForm_zero q x


/-- Identity pullback as an equality of complete one-form fields. -/
theorem pullbackOneForm_id_fun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealOneForm E) :
    pullbackOneForm (fun y : E => y) A = A := by
  funext x
  exact pullbackOneForm_id A x

/-- Constant-map pullback as an equality of complete one-form fields. -/
theorem pullbackOneForm_const_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    (A : RealOneForm F) :
    pullbackOneForm q A = fun _ => 0 := by
  funext x
  exact pullbackOneForm_const q c hq A x

end CRPCRD.Omnidirectional
