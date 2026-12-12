import Mathlib

/-!
# Pullback of pointwise continuous real differential forms

A continuous-calculus formalization of the two-form pullback operation
used in the curvature part of Proposition 11.2, equation (118), of
"Omnidirectional Complementary Relational Dynamics".

Forms of arbitrary finite degree are represented as continuous
alternating multilinear maps. Pullback is obtained by precomposing
every argument with the Fréchet derivative. The module proves the
evaluation formula, additivity, and functoriality under composition;
the degree-two interface is retained as a specialization.

This module defines pullback of a two-form as an independent
pointwise differential-geometric operation. The word continuous refers
to the multilinear map in tangent arguments, not to dependence on the
base point. It does not define the exterior
derivative of a one-form, does not prove that curvature is dA, and
does not establish the curvature identity q*F = F_M from the paper
without that missing construction. It also does not define loop
holonomy or integration.
-/

namespace CRPCRD.Omnidirectional

/-- Continuous real differential forms of arbitrary finite degree. -/
abbrev RealDifferentialForm (E : Type*) (k : ℕ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E [⋀^Fin k]→L[ℝ] ℝ

/-- Pullback of a continuous differential form of arbitrary degree.
The Fréchet derivative is applied to every vector argument. -/
def pullbackDifferentialForm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (ω : RealDifferentialForm F k) :
    RealDifferentialForm E k :=
  fun x => (ω (q x)).compContinuousLinearMap (fderiv ℝ q x)

/-- Pointwise evaluation formula for arbitrary-degree form pullback. -/
theorem pullbackDifferentialForm_apply
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (ω : RealDifferentialForm F k)
    (x : E) (v : Fin k → E) :
    pullbackDifferentialForm q ω x v =
      ω (q x) (fun i => fderiv ℝ q x (v i)) := by
  rfl

/-- Pullback of forms of every finite degree is functorial under
composition, by the Fréchet chain rule. -/
theorem pullbackDifferentialForm_comp
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) {k : ℕ}
    (ω : RealDifferentialForm G k) (x : E)
    (hq : DifferentiableAt ℝ q (r x))
    (hr : DifferentiableAt ℝ r x) :
    pullbackDifferentialForm r (pullbackDifferentialForm q ω) x =
      pullbackDifferentialForm (q ∘ r) ω x := by
  ext v
  simp only [pullbackDifferentialForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [fderiv_comp x hq hr]
  simp [Function.comp_def, ContinuousLinearMap.comp_apply]

/-- Pullback of arbitrary-degree forms is additive in the form. -/
theorem pullbackDifferentialForm_add
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ}
    (ω η : RealDifferentialForm F k) (x : E) :
    pullbackDifferentialForm q (ω + η) x =
      pullbackDifferentialForm q ω x + pullbackDifferentialForm q η x := by
  ext v
  simp [pullbackDifferentialForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]


/-- Pullback of an arbitrary-degree form commutes with real scalar
multiplication in the form argument. -/
theorem pullbackDifferentialForm_smul
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (r : ℝ)
    (ω : RealDifferentialForm F k) (x : E) :
    pullbackDifferentialForm q (r • ω) x =
      r • pullbackDifferentialForm q ω x := by
  ext v
  simp [pullbackDifferentialForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- The pullback of the zero differential form is zero. -/
theorem pullbackDifferentialForm_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (x : E) :
    pullbackDifferentialForm q (0 : RealDifferentialForm F k) x = 0 := by
  ext v
  simp [pullbackDifferentialForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]



/-- For an affine map y ↦ L y + b, pullback of a differential
form is composition with the fixed linear part L. The translation
does not act on tangent vectors. -/
theorem pullbackDifferentialForm_affine
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b)
    {k : ℕ} (ω : RealDifferentialForm F k) (x : E) :
    pullbackDifferentialForm q ω x =
      (ω (q x)).compContinuousLinearMap L := by
  have hqEq : q = fun y => L y + b := funext hq
  have hqderiv : fderiv ℝ q x = L := by
    rw [hqEq, fderiv_add L.differentiableAt
      (differentiableAt_const b)]
    simp
  ext v
  simp [pullbackDifferentialForm, hqderiv,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]


/-- Pullback along the identity map leaves every differential form
of finite degree unchanged. -/
theorem pullbackDifferentialForm_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (ω : RealDifferentialForm E k) (x : E) :
    pullbackDifferentialForm (fun y : E => y) ω x = ω x := by
  ext v
  classical
  let i : Fin k := ⟨0, hk⟩
  have hω : (ω c) (fun _ : Fin k => (0 : F)) = 0 := by
    have h := (ω c).map_update_smul'
      (fun _ : Fin k => (0 : F)) i (0 : ℝ) (0 : F)
    simpa using h
  simp [pullbackDifferentialForm, hω]


/-- Under global differentiability assumptions, pullback functoriality
holds as an equality of differential-form fields. -/
theorem pullbackDifferentialForm_comp_fun
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) {k : ℕ}
    (ω : RealDifferentialForm G k)
    (hq : Differentiable ℝ q) (hr : Differentiable ℝ r) :
    pullbackDifferentialForm r (pullbackDifferentialForm q ω) =
      pullbackDifferentialForm (q ∘ r) ω := by
  funext x
  exact pullbackDifferentialForm_comp q r ω x (hq (r x)) (hr x)


/-- The affine pullback formula for arbitrary-degree forms holds
as an equality of complete differential-form fields. -/
theorem pullbackDifferentialForm_affine_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b) {k : ℕ}
    (ω : RealDifferentialForm F k) :
    pullbackDifferentialForm q ω =
      fun x => (ω (q x)).compContinuousLinearMap L := by
  funext x
  exact pullbackDifferentialForm_affine q L b hq ω x


/-- Additivity of arbitrary-degree pullback as an equality of
complete differential-form fields. -/
theorem pullbackDifferentialForm_add_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (ω η : RealDifferentialForm F k) :
    pullbackDifferentialForm q (ω + η) =
      fun x => pullbackDifferentialForm q ω x +
        pullbackDifferentialForm q η x := by
  funext x
  exact pullbackDifferentialForm_add q ω η x

/-- Scalar homogeneity of arbitrary-degree pullback as an equality
of complete differential-form fields. -/
theorem pullbackDifferentialForm_smul_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} (r : ℝ) (ω : RealDifferentialForm F k) :
    pullbackDifferentialForm q (r • ω) =
      fun x => r • pullbackDifferentialForm q ω x := by
  funext x
  exact pullbackDifferentialForm_smul q r ω x

/-- The zero arbitrary-degree form pulls back to the zero field. -/
theorem pullbackDifferentialForm_zero_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) {k : ℕ} :
    pullbackDifferentialForm q (0 : RealDifferentialForm F k) =
      fun _ => 0 := by
  funext x
  exact pullbackDifferentialForm_zero q x


/-- A continuous real two-form on a real normed vector space. -/
abbrev RealTwoForm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E [⋀^Fin 2]→L[ℝ] ℝ

/-- Pull back a continuous two-form by applying the Fréchet derivative
to each of its two vector arguments. -/
def pullbackTwoForm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Fcurv : RealTwoForm F) : RealTwoForm E :=
  fun x => (Fcurv (q x)).compContinuousLinearMap (fderiv ℝ q x)

/-- Evaluation of the pulled-back two-form on two tangent vectors. -/
theorem pullbackTwoForm_apply
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Fcurv : RealTwoForm F) (x : E)
    (v : Fin 2 → E) :
    pullbackTwoForm q Fcurv x v =
      Fcurv (q x) (fun i => fderiv ℝ q x (v i)) := by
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


/-- Affine pullback formula for the degree-two curvature interface. -/
theorem pullbackTwoForm_affine
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b)
    (Ω : RealTwoForm F) (x : E) :
    pullbackTwoForm q Ω x = (Ω (q x)).compContinuousLinearMap L := by
  exact pullbackDifferentialForm_affine q L b hq Ω x

/-- Scalar homogeneity for the degree-two curvature pullback. -/
theorem pullbackTwoForm_smul
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (r : ℝ) (Ω : RealTwoForm F) (x : E) :
    pullbackTwoForm q (r • Ω) x =
      r • pullbackTwoForm q Ω x := by
  exact pullbackDifferentialForm_smul q r Ω x

/-- The pullback of the zero two-form is zero. -/
theorem pullbackTwoForm_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (x : E) :
    pullbackTwoForm q (0 : RealTwoForm F) x = 0 := by
  exact pullbackDifferentialForm_zero q x


/-- The degree-two pullback composition law as an equality of
complete two-form fields. -/
theorem pullbackTwoForm_comp_fun
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : F → G) (r : E → F) (Ω : RealTwoForm G)
    (hq : Differentiable ℝ q) (hr : Differentiable ℝ r) :
    pullbackTwoForm r (pullbackTwoForm q Ω) =
      pullbackTwoForm (q ∘ r) Ω := by
  funext x
  exact pullbackTwoForm_comp q r Ω x (hq (r x)) (hr x)

/-- Additivity of the degree-two pullback as an equality of fields. -/
theorem pullbackTwoForm_add_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (Ω Ψ : RealTwoForm F) :
    pullbackTwoForm q (Ω + Ψ) =
      fun x => pullbackTwoForm q Ω x + pullbackTwoForm q Ψ x := by
  funext x
  exact pullbackTwoForm_add q Ω Ψ x

/-- Scalar homogeneity of the degree-two pullback as an equality
of complete fields. -/
theorem pullbackTwoForm_smul_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (r : ℝ) (Ω : RealTwoForm F) :
    pullbackTwoForm q (r • Ω) =
      fun x => r • pullbackTwoForm q Ω x := by
  funext x
  exact pullbackTwoForm_smul q r Ω x

/-- Zero preservation of degree-two pullback as an equality of fields. -/
theorem pullbackTwoForm_zero_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) :
    pullbackTwoForm q (0 : RealTwoForm F) = fun _ => 0 := by
  funext x
  exact pullbackTwoForm_zero q x

/-- Identity pullback of a two-form as an equality of fields. -/
theorem pullbackTwoForm_id_fun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : RealTwoForm E) :
    pullbackTwoForm (fun y : E => y) Ω = Ω := by
  funext x
  exact pullbackDifferentialForm_id Ω x


/-- The affine degree-two pullback formula as an equality of
complete two-form fields. -/
theorem pullbackTwoForm_affine_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (L : E →L[ℝ] F) (b : F)
    (hq : ∀ y, q y = L y + b) (Ω : RealTwoForm F) :
    pullbackTwoForm q Ω = fun x => (Ω (q x)).compContinuousLinearMap L := by
  funext x
  exact pullbackTwoForm_affine q L b hq Ω x


/-- Pullback of an arbitrary-degree form along a constant map is
zero, since the derivative of the map vanishes. -/
theorem pullbackDifferentialForm_const
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    {k : ℕ} (hk : 0 < k) (ω : RealDifferentialForm F k) (x : E) :
    pullbackDifferentialForm q ω x = 0 := by
  have hqEq : q = fun _ : E => c := funext hq
  subst q
  ext v
  classical
  let i : Fin k := ⟨0, hk⟩
  have hω : (ω c) (fun _ : Fin k => (0 : F)) = 0 := by
    have h := (ω c).map_update_smul'
      (fun _ : Fin k => (0 : F)) i (0 : ℝ) (0 : F)
    simpa using h
  simp [pullbackDifferentialForm, hq, fderiv_const, hω]

/-- The identity pullback law for arbitrary-degree forms as an
equality of complete fields. -/
theorem pullbackDifferentialForm_id_fun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (ω : RealDifferentialForm E k) :
    pullbackDifferentialForm (fun y : E => y) ω = ω := by
  funext x
  exact pullbackDifferentialForm_id ω x

/-- Constant-map pullback for arbitrary-degree forms as an equality
of complete fields. -/
theorem pullbackDifferentialForm_const_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    {k : ℕ} (ω : RealDifferentialForm F k) :
    pullbackDifferentialForm q ω = fun _ => 0 := by
  funext x
  exact pullbackDifferentialForm_const q c hq ω x


/-- The degree-two pullback identity law, stated pointwise. -/
theorem pullbackTwoForm_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : RealTwoForm E) (x : E) :
    pullbackTwoForm (fun y : E => y) Ω x = Ω x := by
  exact pullbackDifferentialForm_id Ω x

/-- Pullback of a two-form along a constant map is zero. -/
theorem pullbackTwoForm_const
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    (Ω : RealTwoForm F) (x : E) :
    pullbackTwoForm q Ω x = 0 := by
  exact pullbackDifferentialForm_const q c hq Ω x

/-- Constant-map pullback for two-forms as an equality of fields. -/
theorem pullbackTwoForm_const_fun
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E → F) (c : F) (hq : ∀ y, q y = c)
    (Ω : RealTwoForm F) :
    pullbackTwoForm q Ω = fun _ => 0 := by
  funext x
  exact pullbackTwoForm_const q c hq Ω x


end CRPCRD.Omnidirectional
