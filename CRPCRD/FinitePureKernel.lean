import Mathlib

/-!
# Finite real pure-kernel model

A finite-dimensional, real-scalar specialization of the factorized
pure relation kernel in Section 4.1, especially Proposition 4.2, of
"Omnidirectional Relational Dynamics".

The source writes Gamma_Psi(Ω,Ω') = Psi(Ω) * conj(Psi(Ω')) and
uses the Hermitian quadratic form. This file formalizes the finite
real-valued specialization directly. It also contains a separate
diagnostic counterexample for the different, hypothetical product
Psi(Ω) * Psi(Ω') without conjugation; that hypothetical product is
not the source paper's displayed kernel.

No continuum integration, complex bundle, or trace-class operator
claim is made here.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

variable {n : ℕ}

/-- The finite real pure kernel Γ(i,j) = ψ(i) ψ(j). -/
def pureKernel (ψ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ψ i * ψ j

/--
Finite kernel quadratic form in its factorized form.
For real-valued ψ and f, this is the square of the scalar pairing.
The equality of this definition with the explicit double sum built
from pureKernel is proved below.
-/
def pureKernelQuadratic (ψ f : Fin n → ℝ) : ℝ :=
  (∑ i, ψ i * f i) ^ 2

/-- Explicit double-sum form of the finite real kernel quadratic form. -/
def pureKernelQuadraticExplicit (ψ f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, f i * pureKernel ψ i j * f j

/-- The factorized quadratic form equals the explicit kernel double sum. -/
theorem pureKernelQuadratic_eq_explicit (ψ f : Fin n → ℝ) :
    pureKernelQuadratic ψ f = pureKernelQuadraticExplicit ψ f := by
  unfold pureKernelQuadratic pureKernelQuadraticExplicit pureKernel
  rw [pow_two]
  calc
    (∑ i, ψ i * f i) * (∑ j, ψ j * f j) =
        ∑ i, ∑ j, (ψ i * f i) * (ψ j * f j) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, f i * (ψ i * ψ j) * f j := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring

/-- The finite real pure kernel is symmetric in its sample indices. -/
theorem pureKernel_symmetric (ψ : Fin n → ℝ) (i j : Fin n) :
    pureKernel ψ i j = pureKernel ψ j i := by
  simp [pureKernel, mul_comm]

/--
Finite-sampling positivity: the quadratic form of the sampled pure
kernel is nonnegative for every real coefficient vector.
-/
theorem pureKernelQuadraticExplicit_nonneg (ψ f : Fin n → ℝ) :
    0 ≤ pureKernelQuadraticExplicit ψ f := by
  rw [← pureKernelQuadratic_eq_explicit]
  exact sq_nonneg _

/-- Positivity of the finite real pure-kernel quadratic form. -/
theorem pureKernelQuadratic_nonneg (ψ f : Fin n → ℝ) :
    0 ≤ pureKernelQuadratic ψ f := by
  exact sq_nonneg _

/-- The integral-operator analogue: the output is a scalar multiple of ψ. -/
def pureKernelOperator (ψ f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ψ i * (∑ j, ψ j * f j)

/-!
The following identity connects the quadratic form to the action of
the finite kernel operator. It is a finite real statement; it makes
no claim about complex-valued or continuum operators.
-/

/-- Quadratic pairing of f with the finite kernel-operator output. -/
def pureKernelOperatorQuadratic (ψ f : Fin n → ℝ) : ℝ :=
  ∑ i, f i * pureKernelOperator ψ f i

/-- The operator quadratic pairing equals the factorized square form. -/
theorem pureKernelOperatorQuadratic_eq (ψ f : Fin n → ℝ) :
    pureKernelOperatorQuadratic ψ f = pureKernelQuadratic ψ f := by
  unfold pureKernelOperatorQuadratic pureKernelOperator
    pureKernelQuadratic
  calc
    (∑ i, f i * (ψ i * (∑ j, ψ j * f j))) =
        ∑ i, (ψ i * f i) * (∑ j, ψ j * f j) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, ψ i * f i) * (∑ j, ψ j * f j) := by
          rw [← Finset.sum_mul]
    _ = (∑ i, ψ i * f i) ^ 2 := by ring

/-- The finite real kernel operator has a nonnegative quadratic pairing. -/
theorem pureKernelOperatorQuadratic_nonneg (ψ f : Fin n → ℝ) :
    0 ≤ pureKernelOperatorQuadratic ψ f := by
  rw [pureKernelOperatorQuadratic_eq]
  exact pureKernelQuadratic_nonneg ψ f

/-- The operator output lies in the one-dimensional span of ψ. -/
theorem pureKernelOperator_mem_span (ψ f : Fin n → ℝ) :
    pureKernelOperator ψ f ∈
      Submodule.span ℝ ({ψ} : Set (Fin n → ℝ)) := by
  have hψ : ψ ∈ Submodule.span ℝ ({ψ} : Set (Fin n → ℝ)) :=
    Submodule.subset_span (by simp)
  have hm := Submodule.smul_mem
    (Submodule.span ℝ ({ψ} : Set (Fin n → ℝ)))
    (∑ j, ψ j * f j) hψ
  have hEq :
      pureKernelOperator ψ f =
        (∑ j, ψ j * f j) • ψ := by
    ext i
    simp [pureKernelOperator, mul_comm]
  rw [hEq]
  exact hm


/--
Pointwise factorization of the finite rank-one operator: every output
is the scalar pairing with ψ multiplied by ψ itself.
-/
theorem pureKernelOperator_factorization (ψ f : Fin n → ℝ) :
    pureKernelOperator ψ f =
      (∑ j, ψ j * f j) • ψ := by
  ext i
  simp [pureKernelOperator, mul_comm]

/--
Pairing the operator output with its defining state ψ multiplies
the original scalar pairing by the squared norm of ψ (in coordinates).
-/
theorem pureKernelOperator_state_pairing_eq
    (ψ f : Fin n → ℝ) :
    (∑ i, ψ i * pureKernelOperator ψ f i) =
      (∑ i, ψ i ^ 2) * (∑ j, ψ j * f j) := by
  unfold pureKernelOperator
  calc
    (∑ i, ψ i * (ψ i * (∑ j, ψ j * f j))) =
        ∑ i, (ψ i ^ 2) * (∑ j, ψ j * f j) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, ψ i ^ 2) * (∑ j, ψ j * f j) := by
          rw [Finset.sum_mul]

/-- Every output of the finite pure-kernel operator lies in span{ψ}. -/
theorem pureKernelOperator_range_in_span (ψ : Fin n → ℝ) :
    ∀ f, pureKernelOperator ψ f ∈
      Submodule.span ℝ ({ψ} : Set (Fin n → ℝ)) :=
  fun f => pureKernelOperator_mem_span ψ f


/--
For a nonzero state vector ψ, the finite rank-one kernel operator
annihilates f exactly when the scalar pairing of ψ with f is zero.
Equivalently, its kernel is the orthogonal hyperplane to ψ.
-/
theorem pureKernelOperator_eq_zero_iff
    (ψ f : Fin n → ℝ) (hψ : ψ ≠ 0) :
    pureKernelOperator ψ f = 0 ↔
      (∑ j, ψ j * f j) = 0 := by
  constructor
  · intro h
    have hcoord : ∀ i, ψ i * (∑ j, ψ j * f j) = 0 := by
      intro i
      have hi := congrFun h i
      simpa [pureKernelOperator] using hi
    have hex : ∃ i, ψ i ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      apply hψ
      funext i
      exact hnot i
    obtain ⟨i, hi⟩ := hex
    exact (mul_eq_zero.mp (hcoord i)).resolve_left hi
  · intro hsum
    ext i
    simp [pureKernelOperator, hsum]


/--
The finite real pure-kernel operator is self-adjoint with respect
to the standard finite-sum pairing. This is the mixed-pairing
identity underlying symmetry of the rank-one operator.
-/
theorem pureKernelOperator_pairing_symmetric
    (ψ f g : Fin n → ℝ) :
    (∑ i, g i * pureKernelOperator ψ f i) =
      (∑ i, f i * pureKernelOperator ψ g i) := by
  unfold pureKernelOperator
  calc
    (∑ i, g i * (ψ i * (∑ j, ψ j * f j))) =
        ∑ i, (ψ i * g i) * (∑ j, ψ j * f j) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, ψ i * g i) * (∑ j, ψ j * f j) := by
          rw [← Finset.sum_mul]
    _ = (∑ i, ψ i * f i) * (∑ j, ψ j * g j) := by
          rw [mul_comm]
    _ = ∑ i, (ψ i * f i) * (∑ j, ψ j * g j) := by
          rw [Finset.sum_mul]
    _ = ∑ i, f i * (ψ i * (∑ j, ψ j * g j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring

/--
Applying the finite pure-kernel operator to the zero vector gives
the zero vector, independently of the state vector ψ.
-/
theorem pureKernelOperator_zero_right (ψ : Fin n → ℝ) :
    pureKernelOperator ψ 0 = 0 := by
  ext i
  simp [pureKernelOperator]

/--
Composing the finite rank-one kernel operator with itself multiplies
its output by the coordinate squared norm of ψ.
This is the finite real rank-one operator identity Kψ² = ||ψ||² Kψ.
-/
theorem pureKernelOperator_comp_self
    (ψ f : Fin n → ℝ) :
    pureKernelOperator ψ (pureKernelOperator ψ f) =
      (∑ i, ψ i ^ 2) • pureKernelOperator ψ f := by
  calc
    pureKernelOperator ψ (pureKernelOperator ψ f) =
        (∑ j, ψ j * pureKernelOperator ψ f j) • ψ := by
          exact pureKernelOperator_factorization ψ
            (pureKernelOperator ψ f)
    _ = ((∑ j, ψ j ^ 2) * (∑ j, ψ j * f j)) • ψ := by
          rw [pureKernelOperator_state_pairing_eq]
    _ = (∑ j, ψ j ^ 2) • pureKernelOperator ψ f := by
          rw [pureKernelOperator_factorization]
          simp [mul_smul]

/--
When ψ has coordinate squared norm one, its finite pure-kernel
operator is idempotent.
-/
theorem pureKernelOperator_idempotent_of_unit
    (ψ : Fin n → ℝ)
    (hunit : (∑ i, ψ i ^ 2) = 1) :
    ∀ f, pureKernelOperator ψ (pureKernelOperator ψ f) =
      pureKernelOperator ψ f := by
  intro f
  rw [pureKernelOperator_comp_self, hunit]
  simp

/--
The defining vector ψ is an eigenvector of its finite pure-kernel
operator, with eigenvalue equal to its coordinate squared norm.
-/
theorem pureKernelOperator_apply_state
    (ψ : Fin n → ℝ) :
    pureKernelOperator ψ ψ =
      (∑ i, ψ i ^ 2) • ψ := by
  rw [pureKernelOperator_factorization]
  congr 1
  simp [pow_two]

/--
For a normalized state vector, the pure-kernel operator fixes that
state vector as well as being idempotent on the whole finite space.
-/
theorem pureKernelOperator_fixes_unit_state
    (ψ : Fin n → ℝ)
    (hunit : (∑ i, ψ i ^ 2) = 1) :
    pureKernelOperator ψ ψ = ψ := by
  rw [pureKernelOperator_apply_state, hunit]
  simp

/--
For a unit state vector ψ, subtracting the rank-one operator output
from f leaves a vector orthogonal to ψ under the finite real pairing.
This is the residual orthogonality property of the rank-one projector.
-/
theorem pureKernelOperator_residual_orthogonal_of_unit
    (ψ f : Fin n → ℝ)
    (hunit : (∑ i, ψ i ^ 2) = 1) :
    (∑ i, ψ i * (f i - pureKernelOperator ψ f i)) = 0 := by
  calc
    (∑ i, ψ i * (f i - pureKernelOperator ψ f i)) =
        ∑ i, (ψ i * f i - ψ i * pureKernelOperator ψ f i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, ψ i * f i) -
          ∑ i, ψ i * pureKernelOperator ψ f i := by
            rw [Finset.sum_sub_distrib]
    _ = (∑ i, ψ i * f i) -
          (∑ i, ψ i ^ 2) * (∑ i, ψ i * f i) := by
            rw [pureKernelOperator_state_pairing_eq]
    _ = 0 := by rw [hunit]; ring

/-- A hypothetical complex product kernel without conjugation; this is not the source kernel. -/
def complexPrintedPureKernel (ψ : Fin n → ℂ) (i j : Fin n) : ℂ :=
  ψ i * ψ j

/-- The source-compatible complex kernel with conjugation on the second factor. -/
def complexConjugatePureKernel (ψ : Fin n → ℂ) (i j : Fin n) : ℂ :=
  ψ i * star (ψ j)

/--
Under a common complex phase c, the hypothetical unconjugated product
scales by c² rather than remaining invariant.
-/
theorem complexPrintedPureKernel_phase_scales
    (ψ : Fin n → ℂ) (c : ℂ) (i j : Fin n) :
    complexPrintedPureKernel (fun k => c * ψ k) i j =
      c ^ 2 * complexPrintedPureKernel ψ i j := by
  simp [complexPrintedPureKernel]
  ring

/--
The source-compatible kernel is invariant under a common phase c
satisfying c * conj(c) = 1.
-/
theorem complexConjugatePureKernel_phase_invariant
    (ψ : Fin n → ℂ) (c : ℂ)
    (hc : c * star c = 1) (i j : Fin n) :
    complexConjugatePureKernel (fun k => c * ψ k) i j =
      complexConjugatePureKernel ψ i j := by
  simp [complexConjugatePureKernel, star_mul]
  calc
    c * ψ i * (star (ψ j) * star c) =
        (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hc]; ring

/--
For the phase i, the hypothetical unconjugated product changes sign.
Thus it is not invariant under all unit-modulus global phases.
-/
theorem complexPrintedPureKernel_i_phase_negates
    (ψ : Fin n → ℂ) (i j : Fin n) :
    complexPrintedPureKernel (fun k => Complex.I * ψ k) i j =
      -complexPrintedPureKernel ψ i j := by
  rw [complexPrintedPureKernel_phase_scales]
  norm_num [complexPrintedPureKernel, Complex.I_mul_I]

/-- The scalar square associated with the hypothetical unconjugated product. -/
def complexPrintedQuadratic (ψ f : Fin n → ℂ) : ℂ :=
  (∑ i, ψ i * f i) ^ 2

/-- The source-compatible absolute-square form. -/
def complexConjugateQuadratic (ψ f : Fin n → ℂ) : ℝ :=
  (Complex.abs (∑ i, star (ψ i) * f i)) ^ 2

/-- The conjugate-factor finite complex quadratic form is nonnegative. -/
theorem complexConjugateQuadratic_nonneg
    (ψ f : Fin n → ℂ) :
    0 ≤ complexConjugateQuadratic ψ f := by
  exact sq_nonneg _

/--
The hypothetical unconjugated complex square can be negative real: for a
one-point sample with ψ = 1 and f = i, its value is -1.
-/
theorem complexPrintedQuadratic_can_be_negative :
    complexPrintedQuadratic
      (fun _ : Fin 1 => (1 : ℂ))
      (fun _ : Fin 1 => Complex.I) = -1 := by
  simp [complexPrintedQuadratic, Complex.I_mul_I]

/--
For nonzero ψ, the span of all outputs of the finite pure-kernel
operator is exactly span{ψ}. Thus the generated operator range is
one-dimensional at the level of its linear span.
-/
theorem pureKernelOperator_generated_range_eq_span_of_nonzero
    (ψ : Fin n → ℝ) (hψ : ψ ≠ 0) :
    Submodule.span ℝ (Set.range (pureKernelOperator ψ)) =
      Submodule.span ℝ ({ψ} : Set (Fin n → ℝ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨f, rfl⟩
    exact pureKernelOperator_mem_span ψ f
  · apply Submodule.span_le.mpr
    intro y hy
    have hyEq : y = ψ := by simpa using hy
    rw [hyEq]
    have hex : ∃ i, ψ i ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      apply hψ
      funext i
      exact hnot i
    obtain ⟨i, hi⟩ := hex
    let f : Fin n → ℝ := fun j => if j = i then (ψ i)⁻¹ else 0
    have hpair : (∑ j, ψ j * f j) = 1 := by
      simp [f, hi]
    have hout : pureKernelOperator ψ f = ψ := by
      rw [pureKernelOperator_factorization, hpair]
      simp
    exact Submodule.subset_span ⟨f, hout⟩

end

end CRPCRD.Omnidirectional
