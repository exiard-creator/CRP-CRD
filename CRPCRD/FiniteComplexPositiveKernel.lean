import Mathlib

/-!
# Finite complex positive kernels with nonnegative sampling weights

A finite complex-valued specialization of Proposition 4.3 in
"Omnidirectional Complementary Relational Dynamics".

The quadratic form uses the Hermitian (sesquilinear) convention
  sum_i sum_j conj(c_i) * K(i,j) * c_j.
For nonnegative sampling weights w_i, the sampled kernel is
  sqrt(w_i) * K(i,j) * sqrt(w_j).
Its quadratic form is exactly the original kernel quadratic form
evaluated at the weighted coefficients sqrt(w_i) * c_i.

The source paper's formulas (34) and (36) use conjugation on the
first coefficient/function. This module follows that displayed
Hermitian sesquilinear convention exactly.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- The Hermitian quadratic form associated with a finite complex kernel. -/
def finiteComplexKernelQuadratic {N : ℕ}
    (K : Fin N → Fin N → ℂ) (c : Fin N → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * K i j * c j

/-- The sesquilinear pairing associated with a finite complex kernel,
with conjugate-linearity in the first coefficient vector. -/
def finiteComplexKernelSesquilinear {N : ℕ}
    (K : Fin N → Fin N → ℂ) (c d : Fin N → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * K i j * d j

/-- A finite Hermitian positive kernel, using the sesquilinear convention. -/
structure FiniteComplexPositiveKernel (N : ℕ) where
  kernel : Fin N → Fin N → ℂ
  hermitian : ∀ i j, kernel j i = star (kernel i j)
  positive : ∀ c,
    0 ≤ (finiteComplexKernelQuadratic kernel c).re ∧
      (finiteComplexKernelQuadratic kernel c).im = 0


/-- Every diagonal entry of a finite Hermitian positive kernel is
real and nonnegative. This follows by testing positivity on the
coordinate vector supported at the selected sample. -/
theorem finiteComplexPositiveKernel_diagonal_nonneg {N : ℕ}
    (K : FiniteComplexPositiveKernel N) (i : Fin N) :
    0 ≤ (K.kernel i i).re ∧ (K.kernel i i).im = 0 := by
  classical
  let e : Fin N → ℂ := fun j => if j = i then 1 else 0
  have hq : finiteComplexKernelQuadratic K.kernel e =
      K.kernel i i := by
    simp [finiteComplexKernelQuadratic, e]
  rw [← hq]
  exact K.positive e

/-- Hermiticity also forces every diagonal entry to equal its own
complex conjugate. -/
theorem finiteComplexPositiveKernel_diagonal_conj {N : ℕ}
    (K : FiniteComplexPositiveKernel N) (i : Fin N) :
    K.kernel i i = star (K.kernel i i) :=
  K.hermitian i i



/-- Nonnegative sampling weights on a finite set. -/
structure FiniteNonnegativeWeights (N : ℕ) where
  value : Fin N → ℝ
  nonneg : ∀ i, 0 ≤ value i

/-- The real trace of a finite Hermitian positive kernel. -/
def finiteComplexPositiveKernelTrace {N : ℕ}
    (K : FiniteComplexPositiveKernel N) : ℝ :=
  ∑ i, (K.kernel i i).re

/-- The weighted trace associated with nonnegative finite sampling. -/
def finiteWeightedPositiveKernelTrace {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) : ℝ :=
  ∑ i, w.value i * (K.kernel i i).re

/-- The trace of a finite positive kernel is nonnegative. -/
theorem finiteComplexPositiveKernelTrace_nonneg {N : ℕ}
    (K : FiniteComplexPositiveKernel N) :
    0 ≤ finiteComplexPositiveKernelTrace K := by
  unfold finiteComplexPositiveKernelTrace
  apply Finset.sum_nonneg
  intro i hi
  exact (finiteComplexPositiveKernel_diagonal_nonneg K i).1

/-- The weighted trace of a finite positive kernel is nonnegative. -/
theorem finiteWeightedPositiveKernelTrace_nonneg {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) :
    0 ≤ finiteWeightedPositiveKernelTrace K w := by
  unfold finiteWeightedPositiveKernelTrace
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (w.nonneg i)
    (finiteComplexPositiveKernel_diagonal_nonneg K i).1

/-- If all sampling weights are bounded by B, the weighted trace
is bounded by B times the original positive-kernel trace. -/
theorem finiteWeightedPositiveKernelTrace_le {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (B : ℝ)
    (hweight : ∀ i, w.value i ≤ B) :
    finiteWeightedPositiveKernelTrace K w ≤
      B * finiteComplexPositiveKernelTrace K := by
  unfold finiteWeightedPositiveKernelTrace finiteComplexPositiveKernelTrace
  calc
    (∑ i, w.value i * (K.kernel i i).re) ≤
        ∑ i, B * (K.kernel i i).re := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hweight i)
            (finiteComplexPositiveKernel_diagonal_nonneg K i).1
    _ = B * (∑ i, (K.kernel i i).re) := by
          rw [Finset.mul_sum]



/-- The weighted finite sample of a complex kernel. -/
def finiteWeightedSampleKernel {N : ℕ}
    (K : Fin N → Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) : Fin N → Fin N → ℂ :=
  fun i j =>
    (Real.sqrt (w.value i) : ℂ) * K i j *
      (Real.sqrt (w.value j) : ℂ)


/-- The diagonal real part of the weighted sampled matrix is the
original diagonal population multiplied by its sampling weight. -/
theorem finiteWeightedSampleKernel_diagonal_re {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i : Fin N) :
    (finiteWeightedSampleKernel K.kernel w i i).re =
      w.value i * (K.kernel i i).re := by
  have hdiag := finiteComplexPositiveKernel_diagonal_nonneg K i
  have hK : K.kernel i i = (K.kernel i i).re := by
    apply Complex.ext
    · rfl
    · exact hdiag.2
  have hsqrt :
      Real.sqrt (w.value i) * Real.sqrt (w.value i) =
        w.value i := by
    simpa [pow_two] using Real.sq_sqrt (w.nonneg i)
  rw [finiteWeightedSampleKernel, hK]
  change
    (Complex.ofReal (Real.sqrt (w.value i)) *
      Complex.ofReal ((K.kernel i i).re) *
      Complex.ofReal (Real.sqrt (w.value i))).re =
        w.value i * (K.kernel i i).re
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hsqrt, mul_assoc, mul_comm, mul_left_comm]

/-- The trace of the actual weighted sampled matrix equals the
weighted diagonal trace defined from the original kernel. -/
def finiteWeightedSampleKernelTrace {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) : ℝ :=
  ∑ i, (finiteWeightedSampleKernel K.kernel w i i).re

theorem finiteWeightedSampleKernelTrace_eq {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) :
    finiteWeightedSampleKernelTrace K w =
      finiteWeightedPositiveKernelTrace K w := by
  unfold finiteWeightedSampleKernelTrace finiteWeightedPositiveKernelTrace
  apply Finset.sum_congr rfl
  intro i hi
  exact finiteWeightedSampleKernel_diagonal_re K w i



/-- The trace of the actual weighted sampled positive matrix is
nonnegative. -/
theorem finiteWeightedSampleKernelTrace_nonneg {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) :
    0 ≤ finiteWeightedSampleKernelTrace K w := by
  rw [finiteWeightedSampleKernelTrace_eq]
  exact finiteWeightedPositiveKernelTrace_nonneg K w

/-- A uniform upper bound B on the sampling weights bounds the
trace of the actual sampled matrix by B times the original trace. -/
theorem finiteWeightedSampleKernelTrace_le {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (B : ℝ)
    (hweight : ∀ i, w.value i ≤ B) :
    finiteWeightedSampleKernelTrace K w ≤
      B * finiteComplexPositiveKernelTrace K := by
  rw [finiteWeightedSampleKernelTrace_eq]
  exact finiteWeightedPositiveKernelTrace_le K w B hweight

/-- If all sampling weights lie in [0,1], sampling cannot increase
the trace of a finite positive kernel. -/
theorem finiteWeightedSampleKernelTrace_le_original {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N)
    (hweight : ∀ i, w.value i ≤ 1) :
    finiteWeightedSampleKernelTrace K w ≤
      finiteComplexPositiveKernelTrace K := by
  simpa using finiteWeightedSampleKernelTrace_le K w 1 hweight


/-- The weighted sampled kernel remains Hermitian. -/
theorem finiteWeightedSampleKernel_hermitian {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i j : Fin N) :
    finiteWeightedSampleKernel K.kernel w j i =
      star (finiteWeightedSampleKernel K.kernel w i j) := by
  simp only [finiteWeightedSampleKernel, star_mul]
  rw [K.hermitian i j]
  simp [Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]
  <;> ring_nf

/--
The sampled quadratic form is the original kernel quadratic form
with each coefficient multiplied by the square root of its weight.
-/
theorem finiteWeightedSampleKernel_quadratic_eq {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c =
      finiteComplexKernelQuadratic K.kernel
        (fun i => (Real.sqrt (w.value i) : ℂ) * c i) := by
  unfold finiteComplexKernelQuadratic finiteWeightedSampleKernel
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [star_mul]
  simp [Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]
  <;> ring_nf

/-- Nonnegative sampling preserves positivity of a finite complex kernel. -/
theorem finiteWeightedSampleKernel_positive {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w) c).im = 0 := by
  rw [finiteWeightedSampleKernel_quadratic_eq]
  exact K.positive (fun i => (Real.sqrt (w.value i) : ℂ) * c i)


/-- Package nonnegative sampling as a new finite Hermitian positive
kernel, rather than merely a positivity theorem about its quadratic
form. -/
def finiteWeightedSamplePositiveKernel {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) :
    FiniteComplexPositiveKernel N where
  kernel := finiteWeightedSampleKernel K.kernel w
  hermitian := finiteWeightedSampleKernel_hermitian K w
  positive := finiteWeightedSampleKernel_positive K w

/-- The sampled positive kernel has real nonnegative diagonal
entries, just like the original kernel. -/
theorem finiteWeightedSamplePositiveKernel_diagonal_nonneg
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) (i : Fin N) :
    0 ≤ ((finiteWeightedSamplePositiveKernel K w).kernel i i).re ∧
      ((finiteWeightedSamplePositiveKernel K w).kernel i i).im = 0 :=
  finiteComplexPositiveKernel_diagonal_nonneg
    (finiteWeightedSamplePositiveKernel K w) i

/-- The packaged weighted sample has the same trace bounds as its
explicit weighted diagonal trace. -/
theorem finiteWeightedSamplePositiveKernel_trace_nonneg
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N) :
    0 ≤ finiteComplexPositiveKernelTrace
      (finiteWeightedSamplePositiveKernel K w) := by
  exact finiteComplexPositiveKernelTrace_nonneg
    (finiteWeightedSamplePositiveKernel K w)


end

/-- Strict positive definiteness of a finite complex kernel, expressed
through its Hermitian sesquilinear quadratic form. -/
def finiteComplexKernelStrictlyPositive {N : ℕ}
    (K : Fin N → Fin N → ℂ) : Prop :=
  ∀ c, c ≠ 0 →
    0 < (finiteComplexKernelQuadratic K c).re

/-- Strictly positive diagonal sampling weights preserve, and reflect,
strict positive definiteness of a finite Hermitian positive kernel.
The square-root rescaling of coefficient vectors is invertible exactly
because every sampling weight is strictly positive.

**Assumptions:** finite coordinate set; an existing Hermitian
positive-semidefinite kernel; and strictly positive weight at every
coordinate. Zero weights are excluded because they can erase
directions and destroy strict positive definiteness. -/
theorem finiteWeightedSampleKernel_strictlyPositive_iff {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w : FiniteNonnegativeWeights N)
    (hw : ∀ i, 0 < w.value i) :
    finiteComplexKernelStrictlyPositive
        (finiteWeightedSampleKernel K.kernel w) ↔
      finiteComplexKernelStrictlyPositive K.kernel := by
  constructor
  · intro hsample c hc
    let d : Fin N → ℂ :=
      fun i => c i / (Real.sqrt (w.value i) : ℂ)
    have hroot (i : Fin N) :
        (Real.sqrt (w.value i) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (hw i)))
    have hcoeff :
        (fun i => (Real.sqrt (w.value i) : ℂ) * d i) = c := by
      funext i
      dsimp [d]
      field_simp [hroot i]
    have hd : d ≠ 0 := by
      intro hzero
      apply hc
      funext i
      have hi := congrFun hzero i
      calc
        c i = (Real.sqrt (w.value i) : ℂ) * d i := by
          have := congrFun hcoeff i
          simpa using this.symm
        _ = 0 := by rw [hi]; simp
    have hq := finiteWeightedSampleKernel_quadratic_eq K w d
    rw [hcoeff] at hq
    rw [← hq]
    exact hsample d hd
  · intro hkernel c hc
    have hroot (i : Fin N) :
        (Real.sqrt (w.value i) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (hw i)))
    have hcoeff :
        (fun i => (Real.sqrt (w.value i) : ℂ) * c i) ≠ 0 := by
      intro hzero
      apply hc
      funext i
      have hi := congrFun hzero i
      exact (mul_eq_zero.mp hi).resolve_left (hroot i)
    have hq := finiteWeightedSampleKernel_quadratic_eq K w c
    rw [hq]
    exact hkernel _ hcoeff



/-- Two successive nonnegative diagonal samplings compose at the
level of the Hermitian quadratic form: the second sampling rescales
the coefficients first, and the first sampling then rescales them
again. No strict-positivity assumption on either weight family is
needed, so zero-weight coordinates are covered as well. -/
theorem finiteWeightedSampleKernel_two_step_quadratic_eq {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w v : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel
          (finiteWeightedSampleKernel K.kernel w) v) c =
      finiteComplexKernelQuadratic K.kernel
        (fun i =>
          (Real.sqrt (w.value i) : ℂ) *
            ((Real.sqrt (v.value i) : ℂ) * c i)) := by
  calc
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel
          (finiteWeightedSampleKernel K.kernel w) v) c =
      finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K.kernel w)
        (fun i => (Real.sqrt (v.value i) : ℂ) * c i) := by
          simpa [finiteWeightedSamplePositiveKernel] using
            (finiteWeightedSampleKernel_quadratic_eq
              (finiteWeightedSamplePositiveKernel K w) v c)
    _ = finiteComplexKernelQuadratic K.kernel
        (fun i =>
          (Real.sqrt (w.value i) : ℂ) *
            ((Real.sqrt (v.value i) : ℂ) * c i)) := by
          exact finiteWeightedSampleKernel_quadratic_eq K w
            (fun i => (Real.sqrt (v.value i) : ℂ) * c i)



/-- Two successive nonnegative diagonal samplings are exactly
equivalent, at the kernel level, to one sampling by the pointwise
product of their weights. In particular, the order of the two
diagonal samplings does not affect the resulting kernel.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two coordinatewise nonnegative sampling profiles. Zero weights are
allowed. -/
theorem finiteWeightedSampleKernel_compose {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w v : FiniteNonnegativeWeights N) :
    finiteWeightedSampleKernel
        (finiteWeightedSampleKernel K.kernel w) v =
      finiteWeightedSampleKernel K.kernel
        ({ value := fun i => w.value i * v.value i
           nonneg := fun i => mul_nonneg (w.nonneg i) (v.nonneg i) } :
          FiniteNonnegativeWeights N) := by
  funext i j
  simp only [finiteWeightedSampleKernel]
  rw [Real.sqrt_mul (w.nonneg i) (v.value i),
      Real.sqrt_mul (w.nonneg j) (v.value j)]
  push_cast
  ring


/-- Three successive nonnegative diagonal samplings compose at the
Hermitian quadratic-form level. The coefficient vector is rescaled
by the three square-root weight profiles in reverse application
order. No weight is required to be strictly positive, so zero-weight
coordinates are included.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
three families of nonnegative diagonal sampling weights. -/
theorem finiteWeightedSampleKernel_three_step_quadratic_eq {N : ℕ}
    (K : FiniteComplexPositiveKernel N)
    (w v u : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel
          (finiteWeightedSampleKernel
            (finiteWeightedSampleKernel K.kernel w) v) u) c =
      finiteComplexKernelQuadratic K.kernel
        (fun i =>
          (Real.sqrt (w.value i) : ℂ) *
            ((Real.sqrt (v.value i) : ℂ) *
              ((Real.sqrt (u.value i) : ℂ) * c i))) := by
  let K₂ := finiteWeightedSamplePositiveKernel
    (finiteWeightedSamplePositiveKernel K w) v
  calc
    finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel K₂.kernel u) c =
      finiteComplexKernelQuadratic K₂.kernel
        (fun i => (Real.sqrt (u.value i) : ℂ) * c i) := by
          exact finiteWeightedSampleKernel_quadratic_eq K₂ u c
    _ =
      finiteComplexKernelQuadratic K.kernel
        (fun i =>
          (Real.sqrt (w.value i) : ℂ) *
            ((Real.sqrt (v.value i) : ℂ) *
              ((Real.sqrt (u.value i) : ℂ) * c i))) := by
          simpa [K₂, finiteWeightedSamplePositiveKernel] using
            (finiteWeightedSampleKernel_two_step_quadratic_eq
              K w v
              (fun i => (Real.sqrt (u.value i) : ℂ) * c i))


/-- Apply an arbitrary finite list of nonnegative diagonal samplings
to a finite positive kernel, preserving the positive-kernel structure.
The list order is the order in which the samplings are applied. -/
noncomputable def finiteWeightedSamplePositiveKernelChain
    {N : ℕ} (K : FiniteComplexPositiveKernel N) :
    List (FiniteNonnegativeWeights N) → FiniteComplexPositiveKernel N
  | [] => K
  | w :: ws =>
      finiteWeightedSamplePositiveKernelChain
        (finiteWeightedSamplePositiveKernel K w) ws

/-- The coefficient vector induced by a finite sequence of samplings.
Each new sampling multiplies the current coefficients by its
coordinatewise square-root weight. -/
noncomputable def finiteWeightedSampleCoefficientChain
    {N : ℕ} :
    List (FiniteNonnegativeWeights N) → (Fin N → ℂ) → (Fin N → ℂ)
  | [], c => c
  | w :: ws, c =>
      finiteWeightedSampleCoefficientChain ws
        (fun i => (Real.sqrt (w.value i) : ℂ) * c i)

/-- Arbitrarily many successive nonnegative diagonal samplings
compose exactly at the Hermitian quadratic-form level. The list may
be empty, and zero weights are allowed at every stage. The resulting
coefficient profile is obtained by applying the square-root weights
in the same order as the kernel samplings.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of nonnegative diagonal sampling profiles. No strict
positivity or nonempty-list assumption is needed. -/
theorem finiteWeightedSampleKernel_list_quadratic_eq
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSamplePositiveKernelChain K weights).kernel c =
      finiteComplexKernelQuadratic K.kernel
        (finiteWeightedSampleCoefficientChain weights c) := by
  have hcomm : ∀ (ws : List (FiniteNonnegativeWeights N))
      (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) (i : Fin N),
      finiteWeightedSampleCoefficientChain ws
          (fun j => (Real.sqrt (w.value j) : ℂ) * c j) i =
        (Real.sqrt (w.value i) : ℂ) *
          finiteWeightedSampleCoefficientChain ws c i := by
    intro ws
    induction ws with
    | nil =>
        intro w c i
        rfl
    | cons v vs ihvs =>
        intro w c i
        change finiteWeightedSampleCoefficientChain vs
            (fun j => (Real.sqrt (v.value j) : ℂ) *
              ((Real.sqrt (w.value j) : ℂ) * c j)) i = _
        have hfun : (fun j => (Real.sqrt (v.value j) : ℂ) *
              ((Real.sqrt (w.value j) : ℂ) * c j)) =
            fun j => (Real.sqrt (w.value j) : ℂ) *
              ((Real.sqrt (v.value j) : ℂ) * c j) :=
          funext fun j => by ring
        rw [hfun, ihvs]
        rfl
  induction weights generalizing K c with
  | nil =>
      rfl
  | cons w ws ih =>
      change finiteComplexKernelQuadratic
          (finiteWeightedSamplePositiveKernelChain
            (finiteWeightedSamplePositiveKernel K w) ws).kernel c =
        finiteComplexKernelQuadratic K.kernel
          (finiteWeightedSampleCoefficientChain (w :: ws) c)
      rw [ih]
      have hfun : finiteWeightedSampleCoefficientChain (w :: ws) c =
          fun i => (Real.sqrt (w.value i) : ℂ) *
            finiteWeightedSampleCoefficientChain ws c i :=
        funext fun i => hcomm ws w c i
      rw [hfun]
      simpa [finiteWeightedSamplePositiveKernel] using
        (finiteWeightedSampleKernel_quadratic_eq K w
          (finiteWeightedSampleCoefficientChain ws c))



/-- The coefficient vector for an arbitrary finite sampling chain is
the original vector multiplied coordinatewise by the product of all
stage square-root weights. Thus the list-level quadratic-form identity
has an explicit cumulative amplitude profile, rather than a recursive
coefficient-chain description.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of coordinatewise nonnegative sampling profiles, and an
arbitrary complex coefficient vector. Empty lists and zero weights
are allowed. -/
theorem finiteWeightedSampleKernel_list_quadratic_eq_product_coefficients
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteWeightedSamplePositiveKernelChain K weights).kernel c =
      finiteComplexKernelQuadratic K.kernel
        (fun i =>
          (weights.map (fun w => (Real.sqrt (w.value i) : ℂ))).prod *
            c i) := by
  rw [finiteWeightedSampleKernel_list_quadratic_eq]
  have hcoeff :
      ∀ (ws : List (FiniteNonnegativeWeights N))
        (v : Fin N → ℂ) (i : Fin N),
        finiteWeightedSampleCoefficientChain ws v i =
          (ws.map (fun w => (Real.sqrt (w.value i) : ℂ))).prod *
            v i := by
    intro ws
    induction ws with
    | nil =>
        intro v i
        simp [finiteWeightedSampleCoefficientChain]
    | cons w ws ih =>
        intro v i
        change finiteWeightedSampleCoefficientChain ws
            (fun j => (Real.sqrt (w.value j) : ℂ) * v j) i = _
        rw [ih]
        simp only [List.map_cons, List.prod_cons]
        ring
  congr 1
  funext i
  exact hcoeff weights c i




/-- The kernel produced by any finite sequence of nonnegative
diagonal samplings is exactly one diagonal sampling by the
coordinatewise product of all stage weights. This strengthens the
trace formula to equality of the full complex kernels, and makes the
order-independence of diagonal sampling explicit. Zero weights and
the empty sampling list are allowed.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. -/
theorem finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
      finiteWeightedSampleKernel K.kernel
        ({ value := fun i => (weights.map (fun w => w.value i)).prod
           nonneg := by
             intro i
             induction weights with
             | nil => simp
             | cons w ws ih =>
                 simp only [List.map_cons, List.prod_cons]
                 exact mul_nonneg (w.nonneg i) ih } :
          FiniteNonnegativeWeights N) := by
  have hprod_nonneg :
      ∀ (ws : List (FiniteNonnegativeWeights N)) (x : Fin N),
        0 ≤ (ws.map (fun v => v.value x)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro x
        simp
    | cons v vs ihv =>
        intro x
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (v.nonneg x) (ihv x)
  induction weights generalizing K with
  | nil =>
      funext i j
      simp [finiteWeightedSamplePositiveKernelChain,
        finiteWeightedSampleKernel, Real.sqrt_one]
  | cons w ws ih =>
      funext i j
      change
        (finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernel K w) ws).kernel i j =
          finiteWeightedSampleKernel K.kernel
            ({ value := fun x => w.value x *
                (ws.map (fun v => v.value x)).prod
               nonneg := fun x =>
                 mul_nonneg (w.nonneg x) (hprod_nonneg ws x) } :
              FiniteNonnegativeWeights N) i j
      rw [ih]
      change
        finiteWeightedSampleKernel
          (finiteWeightedSampleKernel K.kernel w)
          ({ value := fun x => (ws.map (fun v => v.value x)).prod
             nonneg := fun x => hprod_nonneg ws x } :
            FiniteNonnegativeWeights N) i j =
          finiteWeightedSampleKernel K.kernel
            ({ value := fun x => w.value x *
                (ws.map (fun v => v.value x)).prod
               nonneg := fun x =>
                 mul_nonneg (w.nonneg x) (hprod_nonneg ws x) } :
              FiniteNonnegativeWeights N) i j
      rw [finiteWeightedSampleKernel_compose]

/-- The sesquilinear pairing of a finitely sampled kernel is the
original pairing with the cumulative square-root sampling factors
inserted independently at its two endpoints. This extends the
quadratic-form sampling identity to two distinct coefficient vectors
and therefore retains mixed interference terms.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
a finite list of coordinatewise nonnegative sampling profiles, and
two arbitrary complex coefficient vectors. Empty lists and zero
weights are allowed. -/
theorem finiteWeightedSampleKernelChain_sesquilinear_eq_cumulative_profile
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (c d : Fin N → ℂ) :
    finiteComplexKernelSesquilinear
        (finiteWeightedSamplePositiveKernelChain K weights).kernel c d =
      ∑ i, ∑ j,
        star (c i) *
          (Real.sqrt ((weights.map (fun w => w.value i)).prod) : ℂ) *
          K.kernel i j *
          (Real.sqrt ((weights.map (fun w => w.value j)).prod) : ℂ) *
          d j := by
  rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
  unfold finiteComplexKernelSesquilinear finiteWeightedSampleKernel
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/--
An entry of a finitely sampled positive kernel survives exactly when
the original entry is nonzero and the cumulative sampling weight is
strictly positive at both endpoint coordinates. Thus the finite chain
has an exact support criterion, not merely a trace-level criterion.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. The
list may be empty and individual weights may vanish.
-/
theorem finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j : Fin N) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j ≠ 0 ↔
      K.kernel i j ≠ 0 ∧
        0 < (weights.map (fun w => w.value i)).prod ∧
        0 < (weights.map (fun w => w.value j)).prod := by
  rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
  simp only [finiteWeightedSampleKernel]
  have hprod_nonneg (x : Fin N) :
      0 ≤ (weights.map (fun w => w.value x)).prod := by
    induction weights with
    | nil => simp
    | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (w.nonneg x) ih
  constructor
  · intro h
    have hpi : (weights.map (fun w => w.value i)).prod ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hpj : (weights.map (fun w => w.value j)).prod ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hK : K.kernel i j ≠ 0 := by
      intro hzero
      apply h
      simp [hzero]
    exact ⟨hK,
      lt_of_le_of_ne (hprod_nonneg i) (Ne.symm hpi),
      lt_of_le_of_ne (hprod_nonneg j) (Ne.symm hpj)⟩
  · rintro ⟨hK, hpi, hpj⟩
    have hi : (Real.sqrt ((weights.map (fun w => w.value i)).prod) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hpi))
    have hj : (Real.sqrt ((weights.map (fun w => w.value j)).prod) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hpj))
    exact mul_ne_zero (mul_ne_zero hi hK) hj

/-- A row of a finitely sampled kernel is nonzero exactly when
its own coordinate remains active and it has at least one original
nonzero coupling to another coordinate that also remains active.
This identifies the surviving vertices of the finite kernel's
support graph, including the effect of zero weights at either endpoint.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. Empty
lists and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_nonzero_row_iff
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i : Fin N) :
    (∃ j, (finiteWeightedSamplePositiveKernelChain K weights).kernel i j ≠ 0) ↔
      0 < (weights.map (fun w => w.value i)).prod ∧
        ∃ j, K.kernel i j ≠ 0 ∧
          0 < (weights.map (fun w => w.value j)).prod := by
  constructor
  · rintro ⟨j, hj⟩
    have hentry :=
      (finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff
        K weights i j).mp hj
    exact ⟨hentry.2.1, j, hentry.1, hentry.2.2⟩
  · rintro ⟨hi, j, hK, hj⟩
    exact ⟨j,
      (finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff
        K weights i j).mpr ⟨hK, hi, hj⟩⟩

/-- The entire finitely sampled kernel is nonzero exactly when
the original kernel has at least one nonzero entry whose two endpoint
coordinates both retain strictly positive cumulative sampling weight.
Equivalently, diagonal sampling restricts the support graph to the
vertices that remain active, without creating new support edges.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. Empty
lists and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_kernel_nonzero_iff
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    (∃ i j, (finiteWeightedSamplePositiveKernelChain K weights).kernel i j ≠ 0) ↔
      ∃ i j, K.kernel i j ≠ 0 ∧
        0 < (weights.map (fun w => w.value i)).prod ∧
        0 < (weights.map (fun w => w.value j)).prod := by
  constructor
  · rintro ⟨i, j, h⟩
    have hentry :=
      (finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff
        K weights i j).mp h
    exact ⟨i, j, hentry.1, hentry.2.1, hentry.2.2⟩
  · rintro ⟨i, j, hK, hi, hj⟩
    exact ⟨i, j,
      (finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff
        K weights i j).mpr ⟨hK, hi, hj⟩⟩


/-- Two finite nonnegative diagonal-sampling histories leave exactly
the same support graph on a fixed original kernel if and only if they
activate the same pairs of endpoints along every nonzero original
kernel entry. This criterion allows the histories to have different
lengths and different positive weights: only whether each endpoint's
cumulative weight is positive matters for survival of an edge.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two finite lists of coordinatewise nonnegative sampling profiles.
Empty lists and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_support_iff_cumulative_active_edges
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N)) :
    (∀ i j,
      (finiteWeightedSamplePositiveKernelChain K weights).kernel i j ≠ 0 ↔
        (finiteWeightedSamplePositiveKernelChain K weights').kernel i j ≠ 0) ↔
    (∀ i j, K.kernel i j ≠ 0 →
      ((0 < (weights.map (fun w => w.value i)).prod ∧
        0 < (weights.map (fun w => w.value j)).prod) ↔
       (0 < (weights'.map (fun w => w.value i)).prod ∧
        0 < (weights'.map (fun w => w.value j)).prod))) := by
  constructor
  · intro h i j hK
    have hentry := h i j
    rw [finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff,
      finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff] at hentry
    constructor
    · rintro ⟨hi, hj⟩
      have hresult := hentry.mp ⟨hK, hi, hj⟩
      exact ⟨hresult.2.1, hresult.2.2⟩
    · rintro ⟨hi, hj⟩
      have hresult := hentry.mpr ⟨hK, hi, hj⟩
      exact ⟨hresult.2.1, hresult.2.2⟩
  · intro h i j
    rw [finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff,
      finiteWeightedSamplePositiveKernelChain_entry_ne_zero_iff]
    constructor
    · rintro ⟨hK, hi, hj⟩
      have hprofile := (h i j hK).mp ⟨hi, hj⟩
      exact ⟨hK, hprofile.1, hprofile.2⟩
    · rintro ⟨hK, hi, hj⟩
      have hprofile := (h i j hK).mpr ⟨hi, hj⟩
      exact ⟨hK, hprofile.1, hprofile.2⟩

/-- The trace after any finite sequence of nonnegative diagonal
samplings is the original diagonal trace weighted by the coordinatewise
product of all sampling profiles.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of nonnegative sampling weights. Zero weights and the
empty sampling list are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_eq
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      ∑ i, (weights.map (fun w => w.value i)).prod *
        (K.kernel i i).re := by
  induction weights generalizing K with
  | nil =>
      simp [finiteWeightedSamplePositiveKernelChain,
        finiteComplexPositiveKernelTrace]
  | cons w ws ih =>
      change finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernel K w) ws) = _
      rw [ih]
      apply Finset.sum_congr rfl
      intro i hi
      rw [finiteWeightedSamplePositiveKernel]
      rw [finiteWeightedSampleKernel_diagonal_re]
      simp only [List.map_cons, List.prod_cons]
      ring



/-- Exact comparison of the traces produced by two finite
sampling histories. Their difference depends only on the difference
of their coordinatewise cumulative sampling profiles, weighted by
the original diagonal populations; no ordering, length, or
contraction relation between the histories is required.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two finite lists of coordinatewise nonnegative sampling profiles.
Empty lists and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_difference_eq_profile_difference
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N)) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) -
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights') =
      ∑ i,
        ((weights.map (fun w => w.value i)).prod -
          (weights'.map (fun w => w.value i)).prod) *
            (K.kernel i i).re := by
  rw [finiteWeightedSamplePositiveKernelChain_trace_eq,
    finiteWeightedSamplePositiveKernelChain_trace_eq]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- If every coordinate's cumulative sampling weight in one finite
history is bounded by that of another history, the first history's
trace cannot exceed the second's. Moreover, equality of the traces
holds exactly when the two cumulative profiles agree at every
coordinate carrying positive original diagonal population. Thus
differences on zero-population coordinates are invisible to the trace.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, two
finite lists of coordinatewise nonnegative sampling profiles, and
pointwise order of their cumulative coordinate products. Empty lists
and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_order_eq_iff_profile_eq_on_positive_diagonal
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (hprofile : ∀ i,
      (weights.map (fun w => w.value i)).prod ≤
        (weights'.map (fun w => w.value i)).prod) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) ≤
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights') ∧
    (finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights') ↔
      ∀ i, 0 < (K.kernel i i).re →
        (weights.map (fun w => w.value i)).prod =
          (weights'.map (fun w => w.value i)).prod) := by
  have hdiff :=
    finiteWeightedSamplePositiveKernelChain_trace_difference_eq_profile_difference
      K weights' weights
  have hdiag_nonneg : ∀ i : Fin N, 0 ≤ (K.kernel i i).re := by
    intro i
    exact (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  have hterm_nonneg : ∀ i : Fin N,
      0 ≤
        ((weights'.map (fun w => w.value i)).prod -
          (weights.map (fun w => w.value i)).prod) *
            (K.kernel i i).re := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hprofile i)) (hdiag_nonneg i)
  constructor
  · have hnonneg :
        0 ≤
          finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights') -
            finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights) := by
      rw [hdiff]
      exact Finset.sum_nonneg (fun i hi => hterm_nonneg i)
    exact sub_nonneg.mp hnonneg
  · constructor
    · intro heq
      have hzero :
          (∑ i,
            ((weights'.map (fun w => w.value i)).prod -
              (weights.map (fun w => w.value i)).prod) *
                (K.kernel i i).re) = 0 := by
        calc
          _ =
              finiteComplexPositiveKernelTrace
                  (finiteWeightedSamplePositiveKernelChain K weights') -
                finiteComplexPositiveKernelTrace
                  (finiteWeightedSamplePositiveKernelChain K weights) :=
            hdiff.symm
          _ = 0 := by rw [heq]; ring
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => hterm_nonneg i)).mp hzero
      intro i hdiagpos
      have hmulzero := hterms i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hmulzero with hgap | hdiagzero
      · exact (sub_eq_zero.mp hgap).symm
      · exact False.elim ((ne_of_gt hdiagpos) hdiagzero)
    · intro hprofile_eq
      have hzero :
          (∑ i,
            ((weights'.map (fun w => w.value i)).prod -
              (weights.map (fun w => w.value i)).prod) *
                (K.kernel i i).re) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hdiagpos : 0 < (K.kernel i i).re
        · rw [hprofile_eq i hdiagpos]
          simp
        · have hdiagzero : (K.kernel i i).re = 0 :=
            le_antisymm (le_of_not_gt hdiagpos) (hdiag_nonneg i)
          simp [hdiagzero]
      have hdiffzero :
          finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights') -
            finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights) = 0 := by
        rw [hdiff]
        exact hzero
      exact (sub_eq_zero.mp hdiffzero).symm

/-- A uniform positive lower bound m on every coordinate weight at
every sampling stage gives a matching lower bound m^k on the final
trace, where k is the number of stages. This complements the existing
upper bound and remains valid for empty chains and m = 0.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
m ≥ 0, and every sampling weight is at least m coordinatewise. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_ge_pow
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) (m : ℝ)
    (hm : 0 ≤ m)
    (hweight : ∀ w ∈ weights, ∀ i, m ≤ w.value i) :
    m ^ weights.length * finiteComplexPositiveKernelTrace K ≤
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) := by
  have hprod :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, m ≤ w.value i) →
        ∀ i, m ^ ws.length ≤ (ws.map (fun w => w.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw : m ≤ w.value i := h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j, m ≤ v.value j := by
          intro v hv j
          exact h v (by simp [hv]) j
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact mul_le_mul hw (ih htail i) (pow_nonneg hm _) (w.nonneg i)
  rw [finiteWeightedSamplePositiveKernelChain_trace_eq]
  calc
    m ^ weights.length * finiteComplexPositiveKernelTrace K =
        ∑ i, m ^ weights.length * (K.kernel i i).re := by
          rw [finiteComplexPositiveKernelTrace, Finset.mul_sum]
    _ ≤ ∑ i, (weights.map (fun w => w.value i)).prod *
          (K.kernel i i).re := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right
            (hprod weights hweight i)
            (finiteComplexPositiveKernel_diagonal_nonneg K i).1


/-- The trace of a finitely sampled positive kernel vanishes exactly
when every original diagonal population is annihilated by at least one
sampling stage at that coordinate. This separates loss caused by the
initial kernel from loss caused by the sampling chain.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. The
criterion includes empty chains and zero weights. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_eq_zero_iff_coordinatewise_annihilation
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) = 0 ↔
      ∀ i, (weights.map (fun w => w.value i)).prod = 0 ∨
        (K.kernel i i).re = 0 := by
  have hprod : ∀ i,
      0 ≤ (weights.map (fun w => w.value i)).prod := by
    intro i
    induction weights with
    | nil =>
        simp
    | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (w.nonneg i) ih
  rw [finiteWeightedSamplePositiveKernelChain_trace_eq]
  constructor
  · intro htrace i
    have hterm :
        (weights.map (fun w => w.value i)).prod *
            (K.kernel i i).re ≤
          ∑ j, (weights.map (fun w => w.value j)).prod *
            (K.kernel j j).re := by
      exact Finset.single_le_sum
        (fun j hj => mul_nonneg
          (hprod j)
          (finiteComplexPositiveKernel_diagonal_nonneg K j).1)
        (Finset.mem_univ i)
    have hprod : 0 ≤ (weights.map (fun w => w.value i)).prod :=
      hprod i
    have hdiag : 0 ≤ (K.kernel i i).re :=
      (finiteComplexPositiveKernel_diagonal_nonneg K i).1
    have hzero :
        (weights.map (fun w => w.value i)).prod *
            (K.kernel i i).re = 0 := by
      rw [htrace] at hterm
      exact le_antisymm hterm (mul_nonneg hprod hdiag)
    rcases mul_eq_zero.mp hzero with hp | hd
    · exact Or.inl hp
    · exact Or.inr hd
  · intro hcoords
    apply Finset.sum_eq_zero
    intro i hi
    rcases hcoords i with hp | hd
    · rw [hp]
      simp
    · rw [hd]
      simp


/-- The final trace after a finite nonnegative sampling chain is
strictly positive exactly when at least one coordinate has both
positive original diagonal population and a positive cumulative
sampling-weight product. This distinguishes surviving population
from coordinates erased by any sampling stage.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. The
criterion includes empty chains and permits zero weights. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_pos_iff_active_coordinate
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    0 < finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) ↔
      ∃ i, 0 < (weights.map (fun w => w.value i)).prod ∧
        0 < (K.kernel i i).re := by
  have hprod_nonneg (i : Fin N) :
      0 ≤ (weights.map (fun w => w.value i)).prod := by
    induction weights with
    | nil =>
        simp
    | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (w.nonneg i) ih
  have hdiag_nonneg (i : Fin N) :
      0 ≤ (K.kernel i i).re :=
    (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  have hformula := finiteWeightedSamplePositiveKernelChain_trace_eq
    K weights
  constructor
  · intro htrace
    have hnot :
        ¬ (∀ i, (weights.map (fun w => w.value i)).prod = 0 ∨
          (K.kernel i i).re = 0) := by
      intro hall
      have hzero :=
        (finiteWeightedSamplePositiveKernelChain_trace_eq_zero_iff_coordinatewise_annihilation
          K weights).2 hall
      exact (ne_of_gt htrace) hzero
    push_neg at hnot
    obtain ⟨i, hi⟩ := hnot
    have hp : (weights.map (fun w => w.value i)).prod ≠ 0 := hi.1
    have hd : (K.kernel i i).re ≠ 0 := hi.2
    exact ⟨i, lt_of_le_of_ne (hprod_nonneg i) (Ne.symm hp),
      lt_of_le_of_ne (hdiag_nonneg i) (Ne.symm hd)⟩
  · rintro ⟨i, hp, hd⟩
    have hterm :
        (weights.map (fun w => w.value i)).prod *
            (K.kernel i i).re ≤
          ∑ j, (weights.map (fun w => w.value j)).prod *
            (K.kernel j j).re := by
      exact Finset.single_le_sum
        (fun j hj => mul_nonneg (hprod_nonneg j) (hdiag_nonneg j))
        (Finset.mem_univ i)
    rw [← hformula] at hterm
    exact lt_of_lt_of_le (mul_pos hp hd) hterm


/-- Exact trace law for a finite chain of spatially uniform samplings.
If every stage multiplies every coordinate by the same nonnegative
factor q, then the trace is multiplied by q to the number of stages.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and pointwise equality
of every profile with one common real factor q. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_eq_const_power
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) (q : ℝ)
    (hconstant : ∀ w ∈ weights, ∀ i, w.value i = q) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      q ^ weights.length * finiteComplexPositiveKernelTrace K := by
  have hprod :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, w.value i = q) →
        ∀ i, (ws.map (fun w => w.value i)).prod = q ^ ws.length := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw : w.value i = q := h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j, v.value j = q := by
          intro v hv j
          exact h v (by simp [hv]) j
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [hw, ih htail i, pow_succ']
  rw [finiteWeightedSamplePositiveKernelChain_trace_eq]
  calc
    (∑ i, (weights.map (fun w => w.value i)).prod *
        (K.kernel i i).re) =
      ∑ i, q ^ weights.length * (K.kernel i i).re := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hprod weights hconstant i]
    _ = q ^ weights.length *
        finiteComplexPositiveKernelTrace K := by
      rw [finiteComplexPositiveKernelTrace]
      rw [Finset.mul_sum]


/-- A finite sequence of strictly positive diagonal samplings preserves
and reflects strict positive definiteness of a finite Hermitian kernel.
Thus no direction is lost by any finite chain precisely when every
sampling profile is positive at every coordinate.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of nonnegative sampling profiles, each strictly positive
coordinatewise. The list may be empty; no uniform positive lower
bound is required. -/
theorem finiteWeightedSamplePositiveKernelChain_strictlyPositive_iff
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hweight : ∀ w ∈ weights, ∀ i, 0 < w.value i) :
    finiteComplexKernelStrictlyPositive
        (finiteWeightedSamplePositiveKernelChain K weights).kernel ↔
      finiteComplexKernelStrictlyPositive K.kernel := by
  induction weights generalizing K with
  | nil =>
      rfl
  | cons w ws ih =>
      have htail : ∀ v ∈ ws, ∀ i, 0 < v.value i := by
        intro v hv i
        exact hweight v (by simp [hv]) i
      calc
        finiteComplexKernelStrictlyPositive
            (finiteWeightedSamplePositiveKernelChain
              (finiteWeightedSamplePositiveKernel K w) ws).kernel ↔
          finiteComplexKernelStrictlyPositive
            (finiteWeightedSamplePositiveKernel K w).kernel :=
          ih (K := finiteWeightedSamplePositiveKernel K w) htail
        _ ↔ finiteComplexKernelStrictlyPositive K.kernel := by
          simpa [finiteWeightedSamplePositiveKernel] using
            (finiteWeightedSampleKernel_strictlyPositive_iff K w
              (hweight w (by simp)))


/-- A finite chain of coordinate samplings whose every weight is at
most one cannot increase the trace of a finite positive kernel.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and a pointwise upper
bound of one on every profile. Zero weights and the empty chain are
allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_le_original
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hweight : ∀ w ∈ weights, ∀ i, w.value i ≤ 1) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) ≤
      finiteComplexPositiveKernelTrace K := by
  induction weights generalizing K with
  | nil =>
      simp [finiteWeightedSamplePositiveKernelChain]
  | cons w ws ih =>
      have htail : ∀ v ∈ ws, ∀ i, v.value i ≤ 1 := by
        intro v hv i
        exact hweight v (by simp [hv]) i
      calc
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K (w :: ws)) =
          finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain
              (finiteWeightedSamplePositiveKernel K w) ws) := rfl
        _ ≤ finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernel K w) :=
              ih (K := finiteWeightedSamplePositiveKernel K w) htail
        _ ≤ finiteComplexPositiveKernelTrace K := by
              simpa [finiteWeightedSamplePositiveKernel,
                finiteComplexPositiveKernelTrace,
                finiteWeightedSampleKernelTrace,
                finiteWeightedPositiveKernelTrace] using
                (finiteWeightedSampleKernelTrace_le_original K w
                  (hweight w (by simp) ))


/-- Under coordinatewise contractions, the finite sampling chain
preserves the original trace exactly if and only if every coordinate
with positive original diagonal mass has total sampling weight one.
This is the sharp equality case of trace monotonicity; coordinates
with zero diagonal mass impose no saturation condition.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of coordinatewise nonnegative sampling profiles, and every
profile bounded above by one at every coordinate. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_eq_original_iff_saturation
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hweight : ∀ w ∈ weights, ∀ i, w.value i ≤ 1) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      finiteComplexPositiveKernelTrace K ↔
    ∀ i, (K.kernel i i).re = 0 ∨
      (weights.map (fun w => w.value i)).prod = 1 := by
  have hprod_bounds :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, w.value i ≤ 1) →
        ∀ i, 0 ≤ (ws.map (fun w => w.value i)).prod ∧
          (ws.map (fun w => w.value i)).prod ≤ 1 := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw0 : 0 ≤ w.value i := w.nonneg i
        have hw1 : w.value i ≤ 1 := h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j, v.value j ≤ 1 := by
          intro v hv j
          exact h v (by simp [hv]) j
        have ht := ih htail i
        simp only [List.map_cons, List.prod_cons]
        constructor
        · exact mul_nonneg hw0 ht.1
        · nlinarith [mul_nonneg (sub_nonneg.mpr hw1)
            (sub_nonneg.mpr ht.2)]
  have hprod_nonneg (i : Fin N) :
      0 ≤ (weights.map (fun w => w.value i)).prod :=
    (hprod_bounds weights hweight i).1
  have hprod_le (i : Fin N) :
      (weights.map (fun w => w.value i)).prod ≤ 1 :=
    (hprod_bounds weights hweight i).2
  have hdiag_nonneg (i : Fin N) : 0 ≤ (K.kernel i i).re :=
    (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  have hgap :
      finiteComplexPositiveKernelTrace K -
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) =
      ∑ i, (1 - (weights.map (fun w => w.value i)).prod) *
        (K.kernel i i).re := by
    rw [finiteComplexPositiveKernelTrace,
      finiteWeightedSamplePositiveKernelChain_trace_eq]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  constructor
  · intro heq
    have hsum :
        (∑ i, (1 - (weights.map (fun w => w.value i)).prod) *
          (K.kernel i i).re) = 0 := by
      rw [← hgap]
      exact sub_eq_zero.mpr heq.symm
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg
        (sub_nonneg.mpr (hprod_le i)) (hdiag_nonneg i))).mp hsum
    intro i
    have hterm := hterms i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hweightzero | hdiagzero
    · exact Or.inr (by linarith)
    · exact Or.inl hdiagzero
  · intro hsat
    have hsum :
        (∑ i, (1 - (weights.map (fun w => w.value i)).prod) *
          (K.kernel i i).re) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases hsat i with hdiag | hweightone
      · rw [hdiag]
        simp
      · rw [hweightone]
        simp
    have hdiff := hgap
    rw [hsum] at hdiff
    exact (sub_eq_zero.mp hdiff).symm


/-- Under coordinatewise contractions, the finite sampling chain
strictly decreases the trace exactly when some coordinate has positive
original diagonal mass and a total sampling weight strictly below one.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and every profile bounded
above by one at every coordinate. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_lt_original_iff_active_coordinate
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hweight : ∀ w ∈ weights, ∀ i, w.value i ≤ 1) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) <
      finiteComplexPositiveKernelTrace K ↔
    ∃ i, 0 < (K.kernel i i).re ∧
      (weights.map (fun w => w.value i)).prod < 1 := by
  have hprod_le :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ j, w.value j ≤ 1) →
        ∀ j, (ws.map (fun w => w.value j)).prod ≤ 1 := by
    intro ws
    induction ws with
    | nil =>
        intro h j
        simp
    | cons w ws ih =>
        intro h j
        have hw : w.value j ≤ 1 := h w (by simp) j
        have ht : (ws.map (fun v => v.value j)).prod ≤ 1 :=
          ih (by
            intro v hv k
            exact h v (by simp [hv]) k) j
        have hw0 : 0 ≤ w.value j := w.nonneg j
        simp only [List.map_cons, List.prod_cons]
        nlinarith [mul_nonneg hw0 (sub_nonneg.mpr ht)]
  have hle :=
    finiteWeightedSamplePositiveKernelChain_trace_le_original
      K weights hweight
  constructor
  · intro hstrict
    by_contra hno
    have hsat : ∀ i, (K.kernel i i).re = 0 ∨
        (weights.map (fun w => w.value i)).prod = 1 := by
      intro i
      by_cases hz : (K.kernel i i).re = 0
      · exact Or.inl hz
      · right
        by_cases hp : (weights.map (fun w => w.value i)).prod = 1
        · exact hp
        · exfalso
          apply hno
          exact ⟨i,
            lt_of_le_of_ne (finiteComplexPositiveKernel_diagonal_nonneg K i).1
              (Ne.symm hz),
            lt_of_le_of_ne (hprod_le weights hweight i) hp⟩
    have heq :=
      (finiteWeightedSamplePositiveKernelChain_trace_eq_original_iff_saturation
        K weights hweight).2 hsat
    exact (ne_of_lt hstrict) heq
  · rintro ⟨i, hdiag, hprod⟩
    have hne :
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K weights) ≠
          finiteComplexPositiveKernelTrace K := by
      intro heq
      have hsat :=
        (finiteWeightedSamplePositiveKernelChain_trace_eq_original_iff_saturation
          K weights hweight).1 heq
      rcases hsat i with hz | hp
      · linarith
      · linarith
    exact lt_of_le_of_ne hle hne


/-- Under coordinatewise contractions, strict loss of total trace is
equivalent to at least one sampling stage strictly damping a coordinate
that initially carries positive diagonal mass. This localizes the
cumulative-product criterion to an actual stage of the chain.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and every profile bounded
above by one at every coordinate. Empty chains are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_lt_original_iff_some_stage_strictly_damps_active_coordinate
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hweight : ∀ w ∈ weights, ∀ i, w.value i ≤ 1) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) <
      finiteComplexPositiveKernelTrace K ↔
    ∃ i, 0 < (K.kernel i i).re ∧
      ∃ w ∈ weights, w.value i < 1 := by
  have hprod_le :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ j, w.value j ≤ 1) →
        ∀ j, (ws.map (fun w => w.value j)).prod ≤ 1 := by
    intro ws
    induction ws with
    | nil =>
        intro h j
        simp
    | cons w ws ih =>
        intro h j
        have hw : w.value j ≤ 1 := h w (by simp) j
        have ht : (ws.map (fun v => v.value j)).prod ≤ 1 :=
          ih (by
            intro v hv k
            exact h v (by simp [hv]) k) j
        have hw0 : 0 ≤ w.value j := w.nonneg j
        simp only [List.map_cons, List.prod_cons]
        nlinarith [mul_nonneg hw0 (sub_nonneg.mpr ht)]
  have hprod_lt_iff :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ v ∈ ws, ∀ j, v.value j ≤ 1) →
        ∀ j, (ws.map (fun v => v.value j)).prod < 1 ↔
          ∃ v ∈ ws, v.value j < 1 := by
    intro ws
    induction ws with
    | nil =>
        intro h j
        simp
    | cons v vs ih =>
        intro h j
        have hv0 : 0 ≤ v.value j := v.nonneg j
        have hv1 : v.value j ≤ 1 := h v (by simp) j
        have htail : ∀ u ∈ vs, ∀ k, u.value k ≤ 1 := by
          intro u hu k
          exact h u (by simp [hu]) k
        have htail_le : (vs.map (fun u => u.value j)).prod ≤ 1 :=
          hprod_le vs htail j
        have htail_nonneg :
            0 ≤ (vs.map (fun u => u.value j)).prod :=
          List.prod_nonneg (by
            intro x hx
            simp only [List.mem_map] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            exact u.nonneg j)
        have htail_iff :=
          ih htail j
        simp only [List.map_cons, List.prod_cons]
        constructor
        · intro hprod
          by_cases hvl : v.value j < 1
          · exact ⟨v, by simp, hvl⟩
          · have hveq : v.value j = 1 :=
              le_antisymm hv1 (le_of_not_gt hvl)
            have htail_lt : (vs.map (fun u => u.value j)).prod < 1 := by
              simpa [hveq] using hprod
            obtain ⟨w, hwmem, hwlt⟩ := htail_iff.mp htail_lt
            exact ⟨w, by simp [hwmem], hwlt⟩
        · rintro ⟨w, hwmem, hwlt⟩
          simp only [List.mem_cons] at hwmem
          rcases hwmem with rfl | hwmem
          · have hmul : w.value j *
                (vs.map (fun u => u.value j)).prod ≤ w.value j := by
              nlinarith [mul_nonneg hv0 (sub_nonneg.mpr htail_le)]
            exact lt_of_le_of_lt hmul hwlt
          · have htail_lt :=
              htail_iff.mpr ⟨w, hwmem, hwlt⟩
            have hmul : v.value j *
                (vs.map (fun u => u.value j)).prod ≤
                  (vs.map (fun u => u.value j)).prod := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hv1) htail_nonneg]
            exact lt_of_le_of_lt hmul htail_lt
  have hstrict :=
    finiteWeightedSamplePositiveKernelChain_trace_lt_original_iff_active_coordinate
      K weights hweight
  rw [hstrict]
  constructor
  · rintro ⟨i, hdiag, hprod⟩
    obtain ⟨w, hwmem, hwlt⟩ :=
      (hprod_lt_iff weights hweight i).mp hprod
    exact ⟨i, hdiag, w, hwmem, hwlt⟩
  · rintro ⟨i, hdiag, w, hwmem, hwlt⟩
    exact ⟨i, hdiag,
      (hprod_lt_iff weights hweight i).mpr ⟨w, hwmem, hwlt⟩⟩


/-- A finite chain of nonnegative diagonal samplings with a common
coordinatewise upper bound B has an explicit exponential trace bound.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and a common scalar
bound B ≥ 0 for every coordinate of every profile. The resulting
trace is at most B raised to the number of sampling stages times the
original trace. Empty chains and zero weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_le_pow
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) (B : ℝ)
    (hB : 0 ≤ B)
    (hweight : ∀ w ∈ weights, ∀ i, w.value i ≤ B) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) ≤
      B ^ weights.length * finiteComplexPositiveKernelTrace K := by
  induction weights generalizing K with
  | nil =>
      simp [finiteWeightedSamplePositiveKernelChain]
  | cons w ws ih =>
      have htail : ∀ v ∈ ws, ∀ i, v.value i ≤ B := by
        intro v hv i
        exact hweight v (by simp [hv]) i
      have hstep :
          finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernel K w) ≤
            B * finiteComplexPositiveKernelTrace K := by
        simpa [finiteWeightedSamplePositiveKernel,
          finiteComplexPositiveKernelTrace,
          finiteWeightedSampleKernelTrace,
          finiteWeightedPositiveKernelTrace] using
          (finiteWeightedSampleKernelTrace_le K w B
            (hweight w (by simp)))
      calc
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K (w :: ws)) =
          finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain
              (finiteWeightedSamplePositiveKernel K w) ws) := rfl
        _ ≤ B ^ ws.length *
              finiteComplexPositiveKernelTrace
                (finiteWeightedSamplePositiveKernel K w) :=
          ih (K := finiteWeightedSamplePositiveKernel K w) htail
        _ ≤ B ^ ws.length * (B * finiteComplexPositiveKernelTrace K) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hB _)
        _ = B ^ (w :: ws).length *
              finiteComplexPositiveKernelTrace K := by
          simp [List.length_cons, pow_succ]
          ring


/-- Two finite sampling histories produce exactly the same
complex kernel whenever their coordinatewise cumulative sampling
profiles agree. The histories need not have the same length or be
permutations of one another; only the total weight at each coordinate
matters.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two finite lists of coordinatewise nonnegative sampling profiles
whose coordinatewise products agree. Empty lists and zero weights
are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_kernel_eq_of_cumulative_profile
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (hprofile : ∀ i,
      (weights.map (fun w => w.value i)).prod =
        (weights'.map (fun w => w.value i)).prod) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel := by
  let W : FiniteNonnegativeWeights N :=
    { value := fun i => (weights.map (fun w => w.value i)).prod
      nonneg := by
        intro i
        apply List.prod_nonneg
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨w, -, rfl⟩ := hx
        exact w.nonneg i }
  let W' : FiniteNonnegativeWeights N :=
    { value := fun i => (weights'.map (fun w => w.value i)).prod
      nonneg := by
        intro i
        apply List.prod_nonneg
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨w, -, rfl⟩ := hx
        exact w.nonneg i }
  have hW : W = W' := by
    dsimp [W, W']
    congr 1
    funext i
    exact hprofile i
  calc
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
        finiteWeightedSampleKernel K.kernel W := by
      simpa [W] using
        (finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample
          K weights)
    _ = finiteWeightedSampleKernel K.kernel W' := by rw [hW]
    _ = (finiteWeightedSamplePositiveKernelChain K weights').kernel := by
      symm
      simpa [W'] using
        (finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample
          K weights')

/--
Two finite sampling histories produce the same complex kernel if and
only if their cumulative coordinate weights agree, provided every
original diagonal population is strictly positive. The positivity
assumption makes the cumulative profile identifiable from the
sampled diagonal; no equality of schedule lengths or ordering is
required.

**Assumptions:** a finite Hermitian positive-semidefinite kernel with
strictly positive real diagonal at every coordinate, and two finite
lists of coordinatewise nonnegative sampling profiles. Empty lists
and zero cumulative weights are allowed.
-/
theorem finiteWeightedSamplePositiveKernelChain_kernel_eq_iff_cumulative_profile_of_positive_diagonal
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (hdiag : ∀ i, 0 < (K.kernel i i).re) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel ↔
    ∀ i,
      (weights.map (fun w => w.value i)).prod =
        (weights'.map (fun w => w.value i)).prod := by
  constructor
  · intro h i
    let W : FiniteNonnegativeWeights N :=
      { value := fun j => (weights.map (fun w => w.value j)).prod
        nonneg := by
          intro j
          apply List.prod_nonneg
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨w, -, rfl⟩ := hx
          exact w.nonneg j }
    let W' : FiniteNonnegativeWeights N :=
      { value := fun j => (weights'.map (fun w => w.value j)).prod
        nonneg := by
          intro j
          apply List.prod_nonneg
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨w, -, rfl⟩ := hx
          exact w.nonneg j }
    have hkernel := h
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample
          K weights,
        finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample
          K weights'] at hkernel
    have hentry :
        (finiteWeightedSampleKernel K.kernel W i i).re =
          (finiteWeightedSampleKernel K.kernel W' i i).re :=
      congrArg (fun z : ℂ => z.re)
        (congrFun (congrFun hkernel i) i)
    have hmul :
        W.value i * (K.kernel i i).re =
          W'.value i * (K.kernel i i).re := by
      simpa only [finiteWeightedSampleKernel_diagonal_re] using hentry
    have hcancel :=
      mul_right_cancel₀ (ne_of_gt (hdiag i)) hmul
    exact hcancel
  · intro hprofile
    exact finiteWeightedSamplePositiveKernelChain_kernel_eq_of_cumulative_profile
      K weights weights' hprofile

/-- The order of finitely many nonnegative diagonal samplings does
not affect the resulting positive kernel. This follows from the
commutativity of coordinatewise multiplication, and holds even when
some sampling weights vanish.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of nonnegative sampling profiles, and a permutation
equivalence between the lists. -/
theorem finiteWeightedSamplePositiveKernelChain_kernel_permutation_invariant
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (hperm : weights.Perm weights') :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel := by
  have hprofile :
      ({ value := fun i => (weights.map (fun w => w.value i)).prod
         nonneg := by
           intro i
           apply List.prod_nonneg
           intro x hx
           simp only [List.mem_map] at hx
           obtain ⟨w, -, rfl⟩ := hx
           exact w.nonneg i } :
        FiniteNonnegativeWeights N) =
      ({ value := fun i => (weights'.map (fun w => w.value i)).prod
         nonneg := by
           intro i
           apply List.prod_nonneg
           intro x hx
           simp only [List.mem_map] at hx
           obtain ⟨w, -, rfl⟩ := hx
           exact w.nonneg i } :
        FiniteNonnegativeWeights N) := by
    congr 1
    funext i
    exact (hperm.map (fun w => w.value i)).prod_eq
  rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample,
    finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample,
    hprofile]


/-- Exact trace-loss decomposition for an arbitrary finite chain of
nonnegative diagonal samplings. The loss is the sum of each original
diagonal population multiplied by one minus its total sampling weight.
No upper bound on the sampling profiles is needed; when profiles are
contractions, every summand is nonnegative.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_loss_eq_weighted_diagonal_deficit
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N)) :
    finiteComplexPositiveKernelTrace K -
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) =
      ∑ i, (1 - (weights.map (fun w => w.value i)).prod) *
        (K.kernel i i).re := by
  rw [finiteComplexPositiveKernelTrace,
    finiteWeightedSamplePositiveKernelChain_trace_eq]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

 
/-- Finite sampling schedules compose exactly by list concatenation:
applying the first schedule and then the second is the same positive
kernel as applying their concatenated schedule.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two finite lists of coordinatewise nonnegative sampling profiles.
No contraction, strict-positivity, or nonempty-schedule assumption
is required. -/
theorem finiteWeightedSamplePositiveKernelChain_append
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N)) :
    finiteWeightedSamplePositiveKernelChain K (weights ++ later) =
      finiteWeightedSamplePositiveKernelChain
        (finiteWeightedSamplePositiveKernelChain K weights) later := by
  induction weights generalizing K with
  | nil =>
      rfl
  | cons w ws ih =>
      change finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernel K w) (ws ++ later) =
        finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernelChain
            (finiteWeightedSamplePositiveKernel K w) ws) later
      exact ih (K := finiteWeightedSamplePositiveKernel K w)


/-- The trace loss of a concatenated finite sampling schedule is the
sum of the loss over its first segment and the loss over its second
segment, measured from the kernel produced by the first segment.
This is an exact interval-composition law, not merely a bound.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
two finite lists of coordinatewise nonnegative sampling profiles.
No contraction or strict-positivity assumption is required. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_loss_append_additive
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N)) :
    finiteComplexPositiveKernelTrace K -
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K (weights ++ later)) =
      (finiteComplexPositiveKernelTrace K -
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights)) +
      (finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) -
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain
            (finiteWeightedSamplePositiveKernelChain K weights) later)) := by
  have hchain :
      ∀ (ws vs : List (FiniteNonnegativeWeights N))
        (L : FiniteComplexPositiveKernel N),
        finiteWeightedSamplePositiveKernelChain L (ws ++ vs) =
          finiteWeightedSamplePositiveKernelChain
            (finiteWeightedSamplePositiveKernelChain L ws) vs := by
    intro ws
    induction ws with
    | nil =>
        intro vs L
        rfl
    | cons w ws ih =>
        intro vs L
        simpa [finiteWeightedSamplePositiveKernelChain] using
          (ih vs (finiteWeightedSamplePositiveKernel L w))
  rw [hchain weights later K]
  ring


/-- Under coordinatewise contraction at every sampling stage, a
concatenated finite sampling schedule preserves the original trace
if and only if each of its two consecutive segments separately
preserves the trace of the kernel entering that segment. Thus trace
preservation cannot be recovered by cancellation between losses in
the two segments.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
and every coordinate weight in both lists is at most one. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_preserved_iff_segmentwise_preserved
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N))
    (hweights : ∀ w ∈ weights, ∀ i, w.value i ≤ 1)
    (hlater : ∀ w ∈ later, ∀ i, w.value i ≤ 1) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K (weights ++ later)) =
      finiteComplexPositiveKernelTrace K ↔
    (finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
          finiteComplexPositiveKernelTrace K ∧
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernelChain K weights) later) =
          finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K weights)) := by
  have hfirst :
      finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) ≤
        finiteComplexPositiveKernelTrace K :=
    finiteWeightedSamplePositiveKernelChain_trace_le_original
      K weights hweights
  have hsecond :
      finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain
            (finiteWeightedSamplePositiveKernelChain K weights) later) ≤
        finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) :=
    finiteWeightedSamplePositiveKernelChain_trace_le_original
      (finiteWeightedSamplePositiveKernelChain K weights) later hlater
  rw [finiteWeightedSamplePositiveKernelChain_append]
  constructor
  · intro htotal
    constructor <;> linarith
  · rintro ⟨hfirstEq, hsecondEq⟩
    linarith


/-- A coordinate-dependent lower sampling profile yields a sharp
finite trace lower bound: after any finite sampling chain, each
original diagonal population is weighted below by the product of
the corresponding lower-coordinate bounds. This retains spatial
variation in the guaranteed sampling strength instead of replacing
it by one global scalar minimum.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
a finite list of nonnegative sampling profiles, and one
coordinatewise nonnegative lower profile bounded above by every
stage at every coordinate. Zero lower weights and empty chains
are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_ge_coordinatewise_product
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (lower : FiniteNonnegativeWeights N)
    (hbound : ∀ w ∈ weights, ∀ i, lower.value i ≤ w.value i) :
    (∑ i, (weights.map (fun _ => lower.value i)).prod *
        (K.kernel i i).re) ≤
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) := by
  have hlower_prod_nonneg :
      ∀ (ws : List (FiniteNonnegativeWeights N)) (i : Fin N),
        0 ≤ (ws.map (fun _ => lower.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro i
        simp
    | cons w ws ih =>
        intro i
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (lower.nonneg i) (ih i)
  have hprod :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, lower.value i ≤ w.value i) →
        ∀ i,
          (ws.map (fun _ => lower.value i)).prod ≤
            (ws.map (fun w => w.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw : lower.value i ≤ w.value i :=
          h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j,
            lower.value j ≤ v.value j := by
          intro v hv j
          exact h v (by simp [hv]) j
        simp only [List.map_cons, List.prod_cons]
        exact mul_le_mul hw (ih htail i) (hlower_prod_nonneg ws i)
          (w.nonneg i)
  rw [finiteWeightedSamplePositiveKernelChain_trace_eq]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (hprod weights hbound i)
    (finiteComplexPositiveKernel_diagonal_nonneg K i).1



/-- The excess above a coordinatewise lower sampling bound is exactly
the sum of the original diagonal populations weighted by the
coordinatewise product gap between the actual sampling chain and the
lower profile. The identity gives a quantitative slack decomposition,
not merely a scalar lower estimate.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of nonnegative sampling profiles, and a nonnegative lower
profile bounded above by every stage at every coordinate. Empty chains
and zero lower weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_lower_bound_slack
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (lower : FiniteNonnegativeWeights N)
    (hbound : ∀ w ∈ weights, ∀ i, lower.value i ≤ w.value i) :
    0 ≤
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K weights) -
          ∑ i, (weights.map (fun _ => lower.value i)).prod *
            (K.kernel i i).re ∧
      finiteComplexPositiveKernelTrace
          (finiteWeightedSamplePositiveKernelChain K weights) -
        ∑ i, (weights.map (fun _ => lower.value i)).prod *
          (K.kernel i i).re =
        ∑ i,
          ((weights.map (fun w => w.value i)).prod -
            (weights.map (fun _ => lower.value i)).prod) *
              (K.kernel i i).re := by
  constructor
  · exact sub_nonneg.mpr
      (finiteWeightedSamplePositiveKernelChain_trace_ge_coordinatewise_product
        K weights lower hbound)
  · rw [finiteWeightedSamplePositiveKernelChain_trace_eq]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring


/-- With strictly positive original diagonal populations, equality in
the coordinatewise-product trace lower bound holds exactly when every
coordinate's cumulative sampling product saturates the cumulative
lower profile. This is an equality characterization, not just the
lower estimate.

**Assumptions:** a finite Hermitian positive-semidefinite kernel with
strictly positive real diagonal at every coordinate, a finite list of
coordinatewise nonnegative sampling profiles, and a nonnegative
coordinatewise lower profile bounded by every stage. Empty chains
and zero lower weights are allowed.
-/
theorem finiteWeightedSamplePositiveKernelChain_trace_lower_bound_eq_iff_cumulative_saturation_of_positive_diagonal
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (lower : FiniteNonnegativeWeights N)
    (hdiag : ∀ i, 0 < (K.kernel i i).re)
    (hbound : ∀ w ∈ weights, ∀ i, lower.value i ≤ w.value i) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      ∑ i, (weights.map (fun _ => lower.value i)).prod *
        (K.kernel i i).re ↔
    ∀ i,
      (weights.map (fun w => w.value i)).prod =
        (weights.map (fun _ => lower.value i)).prod := by
  have hlower_prod_nonneg :
      ∀ (ws : List (FiniteNonnegativeWeights N)) (i : Fin N),
        0 ≤ (ws.map (fun _ => lower.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro i
        simp
    | cons w ws ih =>
        intro i
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (lower.nonneg i) (ih i)
  have hprod :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, lower.value i ≤ w.value i) →
        ∀ i,
          (ws.map (fun _ => lower.value i)).prod ≤
            (ws.map (fun w => w.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw : lower.value i ≤ w.value i :=
          h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j,
            lower.value j ≤ v.value j := by
          intro v hv j
          exact h v (by simp [hv]) j
        simp only [List.map_cons, List.prod_cons]
        exact mul_le_mul hw (ih htail i) (hlower_prod_nonneg ws i)
          (w.nonneg i)
  have hslack :=
    (finiteWeightedSamplePositiveKernelChain_trace_lower_bound_slack
      K weights lower hbound).2
  have hterm_nonneg : ∀ i : Fin N,
      0 ≤
        ((weights.map (fun w => w.value i)).prod -
          (weights.map (fun _ => lower.value i)).prod) *
            (K.kernel i i).re := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hprod weights hbound i))
      (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  constructor
  · intro heq
    have hzero :
        (∑ i,
          ((weights.map (fun w => w.value i)).prod -
            (weights.map (fun _ => lower.value i)).prod) *
              (K.kernel i i).re) = 0 := by
      calc
        _ = finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights) -
            ∑ i, (weights.map (fun _ => lower.value i)).prod *
              (K.kernel i i).re := hslack.symm
        _ = 0 := by rw [heq]; ring
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => hterm_nonneg i)).mp hzero
    intro i
    have hmulzero := hterms i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hmulzero with hgap | hdiagzero
    · exact sub_eq_zero.mp hgap
    · exact (False.elim ((ne_of_gt (hdiag i)) hdiagzero))
  · intro hprofile
    have hzero :
        (∑ i,
          ((weights.map (fun w => w.value i)).prod -
            (weights.map (fun _ => lower.value i)).prod) *
              (K.kernel i i).re) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hprofile i]
      simp
    have hdiff :
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K weights) -
          ∑ i, (weights.map (fun _ => lower.value i)).prod *
            (K.kernel i i).re = 0 := by
      rw [hslack]
      exact hzero
    exact sub_eq_zero.mp hdiff


/-- Equality in the coordinatewise-product trace lower bound only
constrains coordinates whose original diagonal population is positive.
Coordinates with zero diagonal population contribute no trace slack,
so their cumulative sampling products need not saturate the lower
profile.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of coordinatewise nonnegative sampling profiles, and a
nonnegative coordinatewise lower profile bounded by every stage.
Strict positivity of every diagonal entry is not required; empty
chains and zero lower weights are allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_trace_lower_bound_eq_iff_cumulative_saturation_on_positive_diagonal_support
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (lower : FiniteNonnegativeWeights N)
    (hbound : ∀ w ∈ weights, ∀ i, lower.value i ≤ w.value i) :
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      ∑ i, (weights.map (fun _ => lower.value i)).prod *
        (K.kernel i i).re ↔
    ∀ i, 0 < (K.kernel i i).re →
      (weights.map (fun w => w.value i)).prod =
        (weights.map (fun _ => lower.value i)).prod := by
  have hlower_prod_nonneg :
      ∀ (ws : List (FiniteNonnegativeWeights N)) (i : Fin N),
        0 ≤ (ws.map (fun _ => lower.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro i
        simp
    | cons w ws ih =>
        intro i
        simp only [List.map_cons, List.prod_cons]
        exact mul_nonneg (lower.nonneg i) (ih i)
  have hprod :
      ∀ ws : List (FiniteNonnegativeWeights N),
        (∀ w ∈ ws, ∀ i, lower.value i ≤ w.value i) →
        ∀ i,
          (ws.map (fun _ => lower.value i)).prod ≤
            (ws.map (fun w => w.value i)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro h i
        simp
    | cons w ws ih =>
        intro h i
        have hw : lower.value i ≤ w.value i :=
          h w (by simp) i
        have htail : ∀ v ∈ ws, ∀ j,
            lower.value j ≤ v.value j := by
          intro v hv j
          exact h v (by simp [hv]) j
        simp only [List.map_cons, List.prod_cons]
        exact mul_le_mul hw (ih htail i) (hlower_prod_nonneg ws i)
          (w.nonneg i)
  have hslack :=
    (finiteWeightedSamplePositiveKernelChain_trace_lower_bound_slack
      K weights lower hbound).2
  have hdiag_nonneg : ∀ i : Fin N, 0 ≤ (K.kernel i i).re := by
    intro i
    exact (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  have hterm_nonneg : ∀ i : Fin N,
      0 ≤
        ((weights.map (fun w => w.value i)).prod -
          (weights.map (fun _ => lower.value i)).prod) *
            (K.kernel i i).re := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hprod weights hbound i))
      (hdiag_nonneg i)
  constructor
  · intro heq
    have hzero :
        (∑ i,
          ((weights.map (fun w => w.value i)).prod -
            (weights.map (fun _ => lower.value i)).prod) *
              (K.kernel i i).re) = 0 := by
      calc
        _ = finiteComplexPositiveKernelTrace
              (finiteWeightedSamplePositiveKernelChain K weights) -
            ∑ i, (weights.map (fun _ => lower.value i)).prod *
              (K.kernel i i).re := hslack.symm
        _ = 0 := by rw [heq]; ring
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => hterm_nonneg i)).mp hzero
    intro i hdiagpos
    have hmulzero := hterms i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hmulzero with hgap | hdiagzero
    · exact sub_eq_zero.mp hgap
    · exact False.elim ((ne_of_gt hdiagpos) hdiagzero)
  · intro hprofile
    have hzero :
        (∑ i,
          ((weights.map (fun w => w.value i)).prod -
            (weights.map (fun _ => lower.value i)).prod) *
              (K.kernel i i).re) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hdiagpos : 0 < (K.kernel i i).re
      · rw [hprofile i hdiagpos]
        simp
      · have hdiagzero : (K.kernel i i).re = 0 :=
          le_antisymm (le_of_not_gt hdiagpos) (hdiag_nonneg i)
        simp [hdiagzero]
    have hdiff :
        finiteComplexPositiveKernelTrace
            (finiteWeightedSamplePositiveKernelChain K weights) -
          ∑ i, (weights.map (fun _ => lower.value i)).prod *
            (K.kernel i i).re = 0 := by
      rw [hslack]
      exact hzero
    exact sub_eq_zero.mp hdiff


/-- The loss of each individual diagonal population under a
concatenated finite sampling schedule splits exactly into the loss
during the first segment and the loss during the second segment,
measured from the intermediate kernel. This is a coordinatewise
conservation ledger, stronger than the scalar trace-loss identity
obtained by summing over all coordinates.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
and one selected coordinate. No contraction, strict-positivity,
or nonempty-schedule assumption is required. -/
theorem finiteWeightedSamplePositiveKernelChain_diagonal_loss_append_additive
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N))
    (i : Fin N) :
    (K.kernel i i).re -
        ((finiteWeightedSamplePositiveKernelChain K
          (weights ++ later)).kernel i i).re =
      ((K.kernel i i).re -
        ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re) +
      (((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re -
        ((finiteWeightedSamplePositiveKernelChain
          (finiteWeightedSamplePositiveKernelChain K weights) later).kernel i i).re) := by
  rw [finiteWeightedSamplePositiveKernelChain_append]
  ring




/-- The squared magnitude of every matrix entry after a finite
nonnegative diagonal-sampling chain is the original squared
coherence multiplied by the cumulative sampling weights at its two
endpoints. Thus diagonal sampling attenuates pairwise coherence by
the geometric mean of the two endpoint population factors.

**Assumptions:** a finite Hermitian positive-semidefinite kernel and
a finite list of coordinatewise nonnegative sampling profiles.
Empty schedules and zero cumulative weights are allowed.
-/
theorem finiteWeightedSamplePositiveKernelChain_entry_normSq_eq_cumulative_product
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j : Fin N) :
    ‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j‖ ^ 2 =
      (weights.map (fun w => w.value i)).prod *
        (weights.map (fun w => w.value j)).prod *
          ‖K.kernel i j‖ ^ 2 := by
  rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
  set pi : ℝ := (weights.map (fun w => w.value i)).prod with hpi_def
  set pj : ℝ := (weights.map (fun w => w.value j)).prod with hpj_def
  have hpi : 0 ≤ pi := by
    rw [hpi_def]
    apply List.prod_nonneg
    intro x hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    exact w.nonneg i
  have hpj : 0 ≤ pj := by
    rw [hpj_def]
    apply List.prod_nonneg
    intro x hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    exact w.nonneg j
  simp only [finiteWeightedSampleKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hpi_def, ← hpj_def]
  have hfactor :
      (Real.sqrt pi * ‖K.kernel i j‖ * Real.sqrt pj) ^ 2 =
        Real.sqrt pi ^ 2 * Real.sqrt pj ^ 2 * ‖K.kernel i j‖ ^ 2 := by
    ring
  rw [hfactor, Real.sq_sqrt hpi, Real.sq_sqrt hpj]


/-- Every two-by-two minor of a finite kernel is scaled by the
product of the four cumulative endpoint amplitudes under a finite
chain of nonnegative diagonal samplings. In particular, whenever
that common factor is nonzero, vanishing of a two-by-two minor is
preserved in both directions; the identity also remains valid when
some cumulative weights vanish.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
a finite list of coordinatewise nonnegative sampling profiles,
and four (not necessarily distinct) finite coordinates. -/
theorem finiteWeightedSamplePositiveKernelChain_minor2_scaling
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j k l : Fin N) :
    let pi := (weights.map (fun w => w.value i)).prod
    let pj := (weights.map (fun w => w.value j)).prod
    let pk := (weights.map (fun w => w.value k)).prod
    let pl := (weights.map (fun w => w.value l)).prod
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j *
        (finiteWeightedSamplePositiveKernelChain K weights).kernel k l -
      (finiteWeightedSamplePositiveKernelChain K weights).kernel i l *
        (finiteWeightedSamplePositiveKernelChain K weights).kernel k j =
      ((Real.sqrt pi : ℂ) * (Real.sqrt pj : ℂ) *
        (Real.sqrt pk : ℂ) * (Real.sqrt pl : ℂ)) *
        (K.kernel i j * K.kernel k l - K.kernel i l * K.kernel k j) := by
  dsimp
  rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
  simp only [finiteWeightedSampleKernel]
  ring


/-- If every coordinate weight at every stage is strictly positive,
then finite diagonal sampling preserves and reflects the vanishing
of each two-by-two minor. Combined with the minor scaling identity,
this gives an exact finite criterion for when sampling preserves
rank-one minor relations; no upper bound or normalization of weights
is needed.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
a finite list of coordinatewise nonnegative sampling profiles,
and strict positivity of every weight at every coordinate. -/
theorem finiteWeightedSamplePositiveKernelChain_minor2_zero_iff_of_positive_weights
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (hpositive : ∀ w ∈ weights, ∀ x, 0 < w.value x)
    (i j k l : Fin N) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j *
        (finiteWeightedSamplePositiveKernelChain K weights).kernel k l -
      (finiteWeightedSamplePositiveKernelChain K weights).kernel i l *
        (finiteWeightedSamplePositiveKernelChain K weights).kernel k j = 0 ↔
    K.kernel i j * K.kernel k l - K.kernel i l * K.kernel k j = 0 := by
  have hprod_pos : ∀ (ws : List (FiniteNonnegativeWeights N)),
      (∀ w ∈ ws, ∀ x, 0 < w.value x) →
      ∀ x, 0 < (ws.map (fun w => w.value x)).prod := by
    intro ws
    induction ws with
    | nil =>
        intro h x
        simp
    | cons w ws ih =>
        intro h x
        have hw : 0 < w.value x := h w (by simp) x
        have htail : ∀ v ∈ ws, ∀ y, 0 < v.value y := by
          intro v hv y
          exact h v (by simp [hv]) y
        simp only [List.map_cons, List.prod_cons]
        exact mul_pos hw (ih htail x)
  have hi := hprod_pos weights hpositive i
  have hj := hprod_pos weights hpositive j
  have hk := hprod_pos weights hpositive k
  have hl := hprod_pos weights hpositive l
  have hfactor :
      (Real.sqrt ((weights.map (fun w => w.value i)).prod) : ℂ) *
        (Real.sqrt ((weights.map (fun w => w.value j)).prod) : ℂ) *
        (Real.sqrt ((weights.map (fun w => w.value k)).prod) : ℂ) *
        (Real.sqrt ((weights.map (fun w => w.value l)).prod) : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hi))
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hj))
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hk))
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hl))
  have hscale :=
    finiteWeightedSamplePositiveKernelChain_minor2_scaling
      K weights i j k l
  dsimp at hscale
  constructor
  · intro hsample
    have hzero :
        ((Real.sqrt ((weights.map (fun w => w.value i)).prod) : ℂ) *
          (Real.sqrt ((weights.map (fun w => w.value j)).prod) : ℂ) *
          (Real.sqrt ((weights.map (fun w => w.value k)).prod) : ℂ) *
          (Real.sqrt ((weights.map (fun w => w.value l)).prod) : ℂ)) *
          (K.kernel i j * K.kernel k l - K.kernel i l * K.kernel k j) = 0 := by
      rw [← hscale]
      exact hsample
    rcases mul_eq_zero.mp hzero with hbad | hminor
    · exact (hfactor hbad).elim
    · exact hminor
  · intro hminor
    rw [hscale, hminor]
    simp


/-- Under a pointwise ordering of cumulative sampling profiles and
strict positivity of the original diagonal populations, equality of
the sampled traces is equivalent to equality of the entire sampled
kernels. The ordering prevents cancellation between coordinate
contributions, while positive diagonal populations make every
cumulative coordinate weight identifiable.

**Assumptions:** a finite Hermitian positive-semidefinite kernel with
strictly positive real diagonal at every coordinate, and two finite
lists of coordinatewise nonnegative sampling profiles whose
cumulative coordinate products are pointwise ordered. -/
theorem finiteWeightedSamplePositiveKernelChain_kernel_eq_iff_trace_eq_of_ordered_profiles
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (hdiag : ∀ i, 0 < (K.kernel i i).re)
    (hprofile : ∀ i,
      (weights.map (fun w => w.value i)).prod ≤
        (weights'.map (fun w => w.value i)).prod) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel ↔
    finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights) =
      finiteComplexPositiveKernelTrace
        (finiteWeightedSamplePositiveKernelChain K weights') := by
  constructor
  · intro hkernel
    unfold finiteComplexPositiveKernelTrace
    apply Finset.sum_congr rfl
    intro i _
    rw [hkernel]
  · intro htrace
    have hprofile_eq :=
      (finiteWeightedSamplePositiveKernelChain_trace_order_eq_iff_profile_eq_on_positive_diagonal
        K weights weights' hprofile).2.mp htrace
    exact finiteWeightedSamplePositiveKernelChain_kernel_eq_of_cumulative_profile
      K weights weights' (fun i => hprofile_eq i (hdiag i))


/-- The squared magnitude of a kernel entry under two concatenated
finite sampling segments is obtained by multiplying its squared
magnitude after the first segment by the two cumulative endpoint
weight products of the second segment. This gives a segment-local
composition law for coherence attenuation, rather than expressing
the result only relative to the original kernel.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
and two finite coordinates. Empty segments and zero weights are
allowed. -/
theorem finiteWeightedSamplePositiveKernelChain_entry_normSq_append
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N))
    (i j : Fin N) :
    ‖(finiteWeightedSamplePositiveKernelChain K (weights ++ later)).kernel i j‖ ^ 2 =
      (later.map (fun w => w.value i)).prod *
        (later.map (fun w => w.value j)).prod *
          ‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j‖ ^ 2 := by
  rw [finiteWeightedSamplePositiveKernelChain_append]
  rw [finiteWeightedSamplePositiveKernelChain_entry_normSq_eq_cumulative_product]



/-- Diagonal sampling preserves the normalized squared coherence
between any two coordinates whenever both original diagonal
populations and both cumulative sampling weights are strictly
positive. The numerator and the two diagonal populations acquire
matching endpoint factors, which cancel exactly.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of coordinatewise nonnegative sampling profiles, two
coordinates with strictly positive original diagonal populations,
and strictly positive cumulative sampling products at those
coordinates. Empty schedules are permitted when the cumulative
products are positive. -/
theorem finiteWeightedSamplePositiveKernelChain_normalized_coherence_invariant
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hprod_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hprod_j : 0 < (weights.map (fun w => w.value j)).prod) :
    (‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j‖ ^ 2) /
        ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re /
        ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re =
      (‖K.kernel i j‖ ^ 2) / (K.kernel i i).re / (K.kernel j j).re := by
  have hdi :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re =
        (weights.map (fun w => w.value i)).prod * (K.kernel i i).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } i
  have hdj :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re =
        (weights.map (fun w => w.value j)).prod * (K.kernel j j).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } j
  rw [finiteWeightedSamplePositiveKernelChain_entry_normSq_eq_cumulative_product,
    hdi, hdj]
  field_simp [ne_of_gt hprod_i, ne_of_gt hprod_j,
    ne_of_gt hdiag_i, ne_of_gt hdiag_j]
  <;> ring


/-- The complex normalized coherence itself, not only its squared
magnitude, is invariant under finite positive diagonal sampling.
The endpoint square-root weights cancel against the sampled diagonal
normalizations, so the relative complex phase is preserved exactly.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
a finite list of coordinatewise nonnegative sampling profiles, two
coordinates with strictly positive original diagonal populations,
and strictly positive cumulative sampling products at both
coordinates. -/
theorem finiteWeightedSamplePositiveKernelChain_complex_coherence_invariant
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hprod_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hprod_j : 0 < (weights.map (fun w => w.value j)).prod) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ)) =
      K.kernel i j /
        ((Real.sqrt (K.kernel i i).re : ℂ) *
         (Real.sqrt (K.kernel j j).re : ℂ)) := by
  have hdi :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re =
        (weights.map (fun w => w.value i)).prod * (K.kernel i i).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } i
  have hdj :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re =
        (weights.map (fun w => w.value j)).prod * (K.kernel j j).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } j
  rw [hdi, hdj, finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
  simp only [finiteWeightedSampleKernel]
  rw [Real.sqrt_mul (le_of_lt hprod_i),
    Real.sqrt_mul (le_of_lt hprod_j)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hprod_i),
    ne_of_gt (Real.sqrt_pos.2 hprod_j),
    ne_of_gt (Real.sqrt_pos.2 hdiag_i),
    ne_of_gt (Real.sqrt_pos.2 hdiag_j)]
  <;> ring


/-- The normalized complex coherence is unchanged when a finite
sampling history is extended by a second finite segment. The identity
compares the kernel after the first segment with the kernel after the
concatenated history, so it is a segment-by-segment composition law
for the relative complex amplitude and phase.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
strictly positive original diagonal populations at the two selected
coordinates, and strictly positive cumulative sampling products at
both coordinates in each segment. No contraction or nonempty-list
assumption is required. -/
theorem finiteWeightedSamplePositiveKernelChain_complex_coherence_append
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights later : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hweights_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hweights_j : 0 < (weights.map (fun w => w.value j)).prod)
    (hlater_i : 0 < (later.map (fun w => w.value i)).prod)
    (hlater_j : 0 < (later.map (fun w => w.value j)).prod) :
    (finiteWeightedSamplePositiveKernelChain K (weights ++ later)).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K (weights ++ later)).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K (weights ++ later)).kernel j j).re : ℂ)) =
      (finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ)) := by
  have hdi :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re =
        (weights.map (fun w => w.value i)).prod * (K.kernel i i).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } i
  have hdj :
      ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re =
        (weights.map (fun w => w.value j)).prod * (K.kernel j j).re := by
    rw [finiteWeightedSamplePositiveKernelChain_kernel_eq_product_sample]
    exact finiteWeightedSampleKernel_diagonal_re K
      { value := fun x => (weights.map (fun w => w.value x)).prod
        nonneg := by
          intro x
          apply List.prod_nonneg
          intro y hy
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.nonneg x } j
  rw [finiteWeightedSamplePositiveKernelChain_append]
  exact finiteWeightedSamplePositiveKernelChain_complex_coherence_invariant
    (finiteWeightedSamplePositiveKernelChain K weights) later i j
    (by rw [hdi]; exact mul_pos hweights_i hdiag_i)
    (by rw [hdj]; exact mul_pos hweights_j hdiag_j)
    hlater_i hlater_j


/-- Any two finite nonnegative diagonal-sampling histories produce
the same normalized complex coherence on a pair of coordinates,
provided both histories retain positive cumulative weight at those
coordinates. Thus the normalized complex coherence depends only on
the original kernel, not on which admissible finite sampling history
is used.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
strictly positive original diagonal populations at the selected
coordinates, and strictly positive cumulative sampling products at
both coordinates for each history. -/
theorem finiteWeightedSamplePositiveKernelChain_complex_coherence_history_independent
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hweights_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hweights_j : 0 < (weights.map (fun w => w.value j)).prod)
    (hweights'_i : 0 < (weights'.map (fun w => w.value i)).prod)
    (hweights'_j : 0 < (weights'.map (fun w => w.value j)).prod) :
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ)) =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel j j).re : ℂ)) := by
  calc
    (finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ)) =
      K.kernel i j /
        ((Real.sqrt (K.kernel i i).re : ℂ) *
         (Real.sqrt (K.kernel j j).re : ℂ)) :=
      finiteWeightedSamplePositiveKernelChain_complex_coherence_invariant
        K weights i j hdiag_i hdiag_j hweights_i hweights_j
    _ =
      (finiteWeightedSamplePositiveKernelChain K weights').kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel j j).re : ℂ)) :=
      (finiteWeightedSamplePositiveKernelChain_complex_coherence_invariant
        K weights' i j hdiag_i hdiag_j hweights'_i hweights'_j).symm



/-- The determinant of the normalized two-coordinate principal
coherence matrix is independent of the finite diagonal-sampling
history. Equivalently, the normalized Gram defect
(1 - |\\gamma_{ij}|^2) is unchanged by any admissible sequence
of coordinatewise nonnegative samplings. This transports the
two-coordinate positivity margin, not just the off-diagonal
coherence itself.

**Assumptions:** a finite Hermitian positive-semidefinite kernel,
two finite lists of coordinatewise nonnegative sampling profiles,
strictly positive original diagonal populations at the selected
coordinates, and strictly positive cumulative sampling products
at both selected coordinates for both histories. -/
theorem finiteWeightedSamplePositiveKernelChain_normalized_minor_determinant_history_independent
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights weights' : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hweights_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hweights_j : 0 < (weights.map (fun w => w.value j)).prod)
    (hweights'_i : 0 < (weights'.map (fun w => w.value i)).prod)
    (hweights'_j : 0 < (weights'.map (fun w => w.value j)).prod) :
    (1 - ‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j / ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) * (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ))‖ ^ 2) =
    (1 - ‖(finiteWeightedSamplePositiveKernelChain K weights').kernel i j / ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel i i).re : ℂ) * (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights').kernel j j).re : ℂ))‖ ^ 2) := by
  have hcoh :=
    finiteWeightedSamplePositiveKernelChain_complex_coherence_history_independent
      K weights weights' i j hdiag_i hdiag_j
      hweights_i hweights_j hweights'_i hweights'_j
  rw [hcoh]



/--
A finite coordinatewise nonnegative sampling history preserves and
reflects exact saturation of the normalized two-coordinate coherence:
the sampled normalized Gram defect vanishes exactly when the original
two-by-two principal minor is zero. Thus the equality case of the
Cauchy--Schwarz bound is invariant under every admissible sampling
history, not merely the numerical value of the normalized defect.

**Assumptions:** a finite Hermitian positive-semidefinite kernel, a
finite list of coordinatewise nonnegative sampling profiles, strictly
positive original diagonal populations at the two selected
coordinates, and strictly positive cumulative sampling products at
both coordinates. No normalization or contraction bound on the
sampling weights is assumed.
-/
theorem finiteWeightedSamplePositiveKernelChain_normalized_minor_zero_iff_original_saturation
    {N : ℕ} (K : FiniteComplexPositiveKernel N)
    (weights : List (FiniteNonnegativeWeights N))
    (i j : Fin N)
    (hdiag_i : 0 < (K.kernel i i).re)
    (hdiag_j : 0 < (K.kernel j j).re)
    (hweights_i : 0 < (weights.map (fun w => w.value i)).prod)
    (hweights_j : 0 < (weights.map (fun w => w.value j)).prod) :
    (1 - ‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
      ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
       (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ))‖ ^ 2 = 0) ↔
      (K.kernel i i).re * (K.kernel j j).re - ‖K.kernel i j‖ ^ 2 = 0 := by
  have hhistory :=
    finiteWeightedSamplePositiveKernelChain_normalized_minor_determinant_history_independent
      K weights [] i j hdiag_i hdiag_j
      hweights_i hweights_j (by simp) (by simp)
  have hreduce :
      (1 - ‖(finiteWeightedSamplePositiveKernelChain K weights).kernel i j /
        ((Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel i i).re : ℂ) *
         (Real.sqrt ((finiteWeightedSamplePositiveKernelChain K weights).kernel j j).re : ℂ))‖ ^ 2) =
      (1 - ‖K.kernel i j /
        ((Real.sqrt (K.kernel i i).re : ℂ) *
         (Real.sqrt (K.kernel j j).re : ℂ))‖ ^ 2) := by
    simpa using hhistory
  have hden :
      ‖(Real.sqrt (K.kernel i i).re : ℂ) *
        (Real.sqrt (K.kernel j j).re : ℂ)‖ ^ 2 =
        (K.kernel i i).re * (K.kernel j j).re := by
    simp [Complex.norm_mul, Complex.norm_real,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (le_of_lt hdiag_i),
      Real.sq_sqrt (le_of_lt hdiag_j)]
  have hnorm :
      ‖K.kernel i j /
        ((Real.sqrt (K.kernel i i).re : ℂ) *
         (Real.sqrt (K.kernel j j).re : ℂ))‖ ^ 2 =
        ‖K.kernel i j‖ ^ 2 /
          ((K.kernel i i).re * (K.kernel j j).re) := by
    rw [norm_div, div_pow, hden]
  have hpositive :
      0 < (K.kernel i i).re * (K.kernel j j).re :=
    mul_pos hdiag_i hdiag_j
  have hnonzero :
      (K.kernel i i).re * (K.kernel j j).re ≠ 0 :=
    ne_of_gt hpositive
  rw [hreduce, hnorm]
  constructor
  · intro h
    have hmul := congrArg
      (fun x : ℝ => x * ((K.kernel i i).re * (K.kernel j j).re)) h
    field_simp [hnonzero] at hmul
    nlinarith
  · intro h
    have hC : ‖K.kernel i j‖ ^ 2 =
        (K.kernel i i).re * (K.kernel j j).re := by linarith
    rw [hC]
    field_simp [hnonzero]


end CRPCRD.Omnidirectional
