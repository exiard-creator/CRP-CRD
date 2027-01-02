import Mathlib
import CRPCRD.FiniteComplexPureKernel

/-!
# Finite diagonal reduction and loss of relational information

Finite-dimensional algebraic formalization of the complete-dephasing
example in Theorem 9.7, equations (96)--(98), of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The diagonal map retains every diagonal population and erases every
off-diagonal relation. An explicit pair of pure kernels witnesses
non-injectivity already in dimension two.
-/

namespace CRPCRD.Omnidirectional

/-- Keep the diagonal entries of a finite complex kernel and set all
off-diagonal entries to zero. -/
def finiteDiagonalReduction {N : ℕ}
    (K : Fin N → Fin N → ℂ) (i j : Fin N) : ℂ :=
  if i = j then K i j else 0

/-- Diagonal reduction leaves each diagonal entry unchanged. -/
theorem finiteDiagonalReduction_diagonal
    {N : ℕ} (K : Fin N → Fin N → ℂ) (i : Fin N) :
    finiteDiagonalReduction K i i = K i i := by
  simp [finiteDiagonalReduction]

/-- Diagonal reduction annihilates every off-diagonal entry. -/
theorem finiteDiagonalReduction_offDiagonal
    {N : ℕ} (K : Fin N → Fin N → ℂ) {i j : Fin N}
    (hij : i ≠ j) :
    finiteDiagonalReduction K i j = 0 := by
  simp [finiteDiagonalReduction, hij]

/-- Applying diagonal reduction twice has the same result as
applying it once. -/
theorem finiteDiagonalReduction_idempotent
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    finiteDiagonalReduction (finiteDiagonalReduction K) =
      finiteDiagonalReduction K := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [finiteDiagonalReduction]
  · simp [finiteDiagonalReduction, h]

/-- Two kernels with equal diagonal entries have the same diagonal
reduction. -/
theorem finiteDiagonalReduction_eq_of_diagonal_eq
    {N : ℕ} (K L : Fin N → Fin N → ℂ)
    (hdiag : ∀ i, K i i = L i i) :
    finiteDiagonalReduction K = finiteDiagonalReduction L := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [finiteDiagonalReduction, hdiag]
  · simp [finiteDiagonalReduction, h]

/-- Two finite complex kernels have the same complete diagonal
reduction if and only if all of their diagonal populations agree.
Thus the reduced kernel retains exactly the diagonal data and no
additional information about off-diagonal entries. -/
theorem finiteDiagonalReduction_eq_iff_diagonal_eq
    {N : ℕ} (K L : Fin N → Fin N → ℂ) :
    finiteDiagonalReduction K = finiteDiagonalReduction L ↔
      ∀ i, K i i = L i i := by
  constructor
  · intro h i
    have hdiag := congrFun (congrFun h i) i
    simpa [finiteDiagonalReduction] using hdiag
  · exact finiteDiagonalReduction_eq_of_diagonal_eq K L

/-- A two-component state with equal positive amplitudes. -/
def diagonalLossStateA : Fin 2 → ℂ := fun _ => 1

/-- A second state with the same component populations but a
different relative phase (represented here by a sign). -/
def diagonalLossStateB : Fin 2 → ℂ :=
  fun i => if i.val = 0 then 1 else -1

/-- The two pure kernels have identical diagonal populations. -/
theorem diagonalLossStates_same_diagonal :
    ∀ i : Fin 2,
      finiteComplexPureKernel diagonalLossStateA i i =
        finiteComplexPureKernel diagonalLossStateB i i := by
  intro i
  fin_cases i <;>
    simp [finiteComplexPureKernel, diagonalLossStateA,
      diagonalLossStateB]

/-- Their off-diagonal relational entries differ. -/
theorem diagonalLossStates_offDiagonal_differ :
    finiteComplexPureKernel diagonalLossStateA 0 1 ≠
      finiteComplexPureKernel diagonalLossStateB 0 1 := by
  norm_num [finiteComplexPureKernel, diagonalLossStateA,
    diagonalLossStateB]

/-- Complete diagonal reduction identifies two distinct pure
relation kernels: it is therefore not injective, even for two
components. -/
theorem finiteDiagonalReduction_not_injective_on_pureKernels :
    finiteDiagonalReduction
        (finiteComplexPureKernel diagonalLossStateA) =
      finiteDiagonalReduction
        (finiteComplexPureKernel diagonalLossStateB) ∧
    finiteComplexPureKernel diagonalLossStateA ≠
      finiteComplexPureKernel diagonalLossStateB := by
  constructor
  · exact finiteDiagonalReduction_eq_of_diagonal_eq
      _ _ diagonalLossStates_same_diagonal
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    exact diagonalLossStates_offDiagonal_differ h01

/-- The two witness vectors cannot be related by a common scalar. -/
theorem diagonalLossStates_not_common_scalar :
    ¬ ∃ θ : ℂ, ∀ i : Fin 2,
      diagonalLossStateB i = θ * diagonalLossStateA i := by
  rintro ⟨θ, hθ⟩
  have h0 := hθ 0
  have h1 := hθ 1
  norm_num [diagonalLossStateA, diagonalLossStateB] at h0 h1
  have hcontra : (1 : ℂ) = -1 := h0.trans h1.symm
  norm_num at hcontra


/-- Complete diagonal reduction of a finite pure kernel remains
positive semidefinite: it is the Gram kernel of the coordinate
features supported on their matching basis indices. No normalization
assumption on the state is required. -/
theorem finiteDiagonalReduction_pureKernel_positive {N : ℕ}
    (ψ c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteDiagonalReduction (finiteComplexPureKernel ψ)) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteDiagonalReduction (finiteComplexPureKernel ψ)) c).im = 0 := by
  classical
  let φ : Fin N → Fin N → ℂ :=
    fun i k => if i = k then ψ i else 0
  have hkernel :
      finiteDiagonalReduction (finiteComplexPureKernel ψ) =
        finiteComplexGramKernel φ := by
    funext i j
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalReduction, finiteComplexPureKernel,
        finiteComplexGramKernel, φ]
    · rw [finiteDiagonalReduction, if_neg hij]
      change (0 : ℂ) = ∑ k, star (φ i k) * φ j k
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hik : i = k
      · have hjk : j ≠ k := by
          intro hjk
          exact hij (hik.trans hjk.symm)
        simp [φ, hik, hjk]
      · simp [φ, hik]
  rw [hkernel]
  exact finiteComplexGramKernel_positive φ c


/-- A finite kernel is fixed by complete diagonal reduction exactly
when all of its off-diagonal entries vanish. This characterizes the
fixed-point space of the dephasing projection without assumptions on
positivity, Hermiticity, or normalization. -/
theorem finiteDiagonalReduction_eq_self_iff_diagonal
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    finiteDiagonalReduction K = K ↔
      ∀ i j, i ≠ j → K i j = 0 := by
  constructor
  · intro h i j hij
    have hentry := congrFun (congrFun h i) j
    have hzero : (0 : ℂ) = K i j := by
      simpa [finiteDiagonalReduction, hij] using hentry
    exact hzero.symm
  · intro h
    funext i j
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalReduction]
    · rw [finiteDiagonalReduction, if_neg hij, h i j hij]


/-- Complete diagonal reduction is self-adjoint for the
finite Hilbert--Schmidt pairing: projecting either argument onto
the diagonal gives the same pairing. Equivalently, the diagonal
subspace and the off-diagonal subspace are orthogonal.

**Assumptions:** arbitrary finite complex kernels of the same
dimension. No positivity, Hermiticity, or normalization assumption
is required. -/
theorem finiteDiagonalReduction_hilbertSchmidt_selfAdjoint
    {N : ℕ} (K L : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j,
      star (finiteDiagonalReduction K i j) * L i j) =
    (∑ i, ∑ j,
      star (K i j) * finiteDiagonalReduction L i j) := by
  have hleft (i : Fin N) :
      (∑ j, star (finiteDiagonalReduction K i j) * L i j) =
        star (K i i) * L i i := by
    rw [Finset.sum_eq_single i]
    · simp [finiteDiagonalReduction]
    · intro j hj hji
      simp [finiteDiagonalReduction, Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hright (i : Fin N) :
      (∑ j, star (K i j) * finiteDiagonalReduction L i j) =
        star (K i i) * L i i := by
    rw [Finset.sum_eq_single i]
    · simp [finiteDiagonalReduction]
    · intro j hj hji
      simp [finiteDiagonalReduction, Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    (∑ i, ∑ j,
        star (finiteDiagonalReduction K i j) * L i j) =
        ∑ i, star (K i i) * L i i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hleft i
    _ = (∑ i, ∑ j,
        star (K i j) * finiteDiagonalReduction L i j) := by
          symm
          apply Finset.sum_congr rfl
          intro i hi
          exact hright i


/-- The Hilbert--Schmidt norm square splits orthogonally into
the diagonal part retained by complete dephasing and the
off-diagonal part erased by it.

**Assumptions:** an arbitrary finite complex kernel. No positivity,
Hermiticity, or normalization assumption is required. -/
theorem finiteDiagonalReduction_hilbertSchmidt_pythagorean
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j, Complex.normSq (K i j)) =
      (∑ i, Complex.normSq (K i i)) +
        (∑ i, ∑ j,
          Complex.normSq (K i j - finiteDiagonalReduction K i j)) := by
  have hentry (i j : Fin N) :
      Complex.normSq (K i j) =
        Complex.normSq (finiteDiagonalReduction K i j) +
          Complex.normSq (K i j - finiteDiagonalReduction K i j) := by
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalReduction]
    · simp [finiteDiagonalReduction, hij]
  have hrow (i : Fin N) :
      (∑ j, Complex.normSq (finiteDiagonalReduction K i j)) =
        Complex.normSq (K i i) := by
    rw [Finset.sum_eq_single i]
    · simp [finiteDiagonalReduction]
    · intro j hj hji
      simp [finiteDiagonalReduction, Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    (∑ i, ∑ j, Complex.normSq (K i j)) =
        ∑ i, ∑ j,
          (Complex.normSq (finiteDiagonalReduction K i j) +
            Complex.normSq (K i j - finiteDiagonalReduction K i j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          exact hentry i j
    _ = (∑ i, ∑ j, Complex.normSq (finiteDiagonalReduction K i j)) +
          (∑ i, ∑ j,
            Complex.normSq (K i j - finiteDiagonalReduction K i j)) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, Complex.normSq (K i i)) +
          (∑ i, ∑ j,
            Complex.normSq (K i j - finiteDiagonalReduction K i j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact hrow i


/-- Complete diagonal reduction is contractive for the finite
Hilbert--Schmidt norm: discarding off-diagonal entries cannot increase
the sum of squared entry magnitudes.

**Assumptions:** an arbitrary finite complex kernel. No positivity,
Hermiticity, or normalization assumption is required. -/
theorem finiteDiagonalReduction_hilbertSchmidt_contracts
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    (∑ i, Complex.normSq (K i i)) ≤
      ∑ i, ∑ j, Complex.normSq (K i j) := by
  have hpyth := finiteDiagonalReduction_hilbertSchmidt_pythagorean K
  have hnonneg :
      0 ≤ ∑ i, ∑ j,
        Complex.normSq (K i j - finiteDiagonalReduction K i j) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact Complex.normSq_nonneg _
  linarith

/-- Complete diagonal reduction preserves the finite trace of an
arbitrary complex kernel, since it leaves every diagonal entry
unchanged. No positivity, Hermiticity, or normalization assumption
is required. -/
theorem finiteDiagonalReduction_trace_eq
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    (∑ i, finiteDiagonalReduction K i i) =
      ∑ i, K i i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact finiteDiagonalReduction_diagonal K i


/-- The quadratic form after complete diagonal reduction is exactly
the finite sum of diagonal populations weighted by coordinate norm-squares.
This gives an explicit formula, not merely nonnegativity, and shows that
all off-diagonal entries of the original positive kernel are irrelevant
to every reduced quadratic evaluation. -/
theorem finiteDiagonalReduction_quadratic_eq_diagonal_sum
    {N : ℕ} (K : FiniteComplexPositiveKernel N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteDiagonalReduction K.kernel) c =
      (∑ i, Complex.normSq (c i) * (K.kernel i i).re : ℝ) := by
  have hdiag (i : Fin N) :
      K.kernel i i = (K.kernel i i).re := by
    apply Complex.ext
    · simp
    · exact (finiteComplexPositiveKernel_diagonal_nonneg K i).2
  unfold finiteComplexKernelQuadratic finiteDiagonalReduction
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, hdiag i]
    simp only [Complex.ofReal_re, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  · intro j hj hji
    rw [if_neg (Ne.symm hji)]
    simp
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

/-- Complete diagonal reduction preserves positive semidefiniteness
of every finite Hermitian positive kernel. The resulting quadratic
form is the sum of the original diagonal populations weighted by
coordinate norm-squares; no rank, normalization, or strict-positivity
assumption is needed. -/
theorem finiteDiagonalReduction_positive
    {N : ℕ} (K : FiniteComplexPositiveKernel N) (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteDiagonalReduction K.kernel) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteDiagonalReduction K.kernel) c).im = 0 := by
  rw [finiteDiagonalReduction_quadratic_eq_diagonal_sum]
  constructor
  · simp only [Complex.ofReal_re]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Complex.normSq_nonneg _)
      (finiteComplexPositiveKernel_diagonal_nonneg K i).1
  · simp


/-- Complete diagonal dephasing preserves the Hilbert--Schmidt norm
exactly when the original finite kernel is already diagonal. Thus
equality in the dephasing contraction has a coordinatewise
characterization, with no positivity or Hermiticity assumption.

**Assumptions:** an arbitrary finite complex kernel. -/
theorem finiteDiagonalReduction_hilbertSchmidt_norm_eq_iff_diagonal
    {N : ℕ} (K : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j, Complex.normSq (K i j)) =
        ∑ i, Complex.normSq (K i i) ↔
      ∀ i j, i ≠ j → K i j = 0 := by
  constructor
  · intro hnorm i j hij
    have hpyth :=
      finiteDiagonalReduction_hilbertSchmidt_pythagorean K
    have htail :
        (∑ a, ∑ b,
          Complex.normSq (K a b - finiteDiagonalReduction K a b)) = 0 := by
      linarith
    have hinner :
        Complex.normSq (K i j - finiteDiagonalReduction K i j) ≤
          ∑ b, Complex.normSq
            (K i b - finiteDiagonalReduction K i b) :=
      Finset.single_le_sum
        (f := fun b =>
          Complex.normSq (K i b - finiteDiagonalReduction K i b))
        (fun b hb => Complex.normSq_nonneg _) (Finset.mem_univ j)
    have houter :
        (∑ b, Complex.normSq
          (K i b - finiteDiagonalReduction K i b)) ≤
          ∑ a, ∑ b, Complex.normSq
            (K a b - finiteDiagonalReduction K a b) :=
      Finset.single_le_sum
        (f := fun a => ∑ b,
          Complex.normSq (K a b - finiteDiagonalReduction K a b))
        (fun a ha => Finset.sum_nonneg fun b hb =>
          Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hzero :
        Complex.normSq (K i j - finiteDiagonalReduction K i j) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    have hentry : K i j - finiteDiagonalReduction K i j = 0 :=
      Complex.normSq_eq_zero.mp hzero
    simpa [finiteDiagonalReduction, hij] using hentry
  · intro hdiag
    have htail :
        (∑ i, ∑ j,
          Complex.normSq (K i j - finiteDiagonalReduction K i j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hij : i = j
      · subst j
        simp [finiteDiagonalReduction]
      · simp [finiteDiagonalReduction, hij, hdiag i j hij]
    rw [finiteDiagonalReduction_hilbertSchmidt_pythagorean K, htail]
    ring


/-- Pairwise Hilbert--Schmidt distances split exactly into the
distance between the retained diagonal populations and the distance
between the erased off-diagonal components. This is a two-kernel
Pythagorean identity for complete finite dephasing.

**Assumptions:** two arbitrary finite complex kernels of the same
dimension. No positivity, Hermiticity, or normalization assumption
is required. -/
theorem finiteDiagonalReduction_hilbertSchmidt_pairwise_pythagorean
    {N : ℕ} (K L : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j, Complex.normSq (K i j - L i j)) =
      (∑ i, Complex.normSq (K i i - L i i)) +
        (∑ i, ∑ j,
          Complex.normSq
            ((K i j - finiteDiagonalReduction K i j) -
              (L i j - finiteDiagonalReduction L i j))) := by
  have hred :
      finiteDiagonalReduction (fun i j => K i j - L i j) =
        fun i j =>
          finiteDiagonalReduction K i j - finiteDiagonalReduction L i j := by
    funext i j
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalReduction]
    · simp [finiteDiagonalReduction, hij]
  have hpyth :=
    finiteDiagonalReduction_hilbertSchmidt_pythagorean
      (fun i j => K i j - L i j)
  have hdiag :
      (∑ i, Complex.normSq ((fun i j => K i j - L i j) i i)) =
        ∑ i, Complex.normSq (K i i - L i i) := by
    rfl
  have hoff :
      (∑ i, ∑ j,
        Complex.normSq
          ((K i j - L i j) -
            finiteDiagonalReduction (fun i j => K i j - L i j) i j)) =
      ∑ i, ∑ j,
        Complex.normSq
          ((K i j - finiteDiagonalReduction K i j) -
            (L i j - finiteDiagonalReduction L i j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hred]
    congr 1
    ring
  calc
    (∑ i, ∑ j, Complex.normSq (K i j - L i j)) =
        (∑ i, Complex.normSq ((fun i j => K i j - L i j) i i)) +
          (∑ i, ∑ j,
            Complex.normSq
              ((K i j - L i j) -
                finiteDiagonalReduction (fun i j => K i j - L i j) i j)) := by
          exact hpyth
    _ = (∑ i, Complex.normSq (K i i - L i i)) +
          (∑ i, ∑ j,
            Complex.normSq
              ((K i j - finiteDiagonalReduction K i j) -
                (L i j - finiteDiagonalReduction L i j))) := by
          rw [hdiag, hoff]


/-- Complete diagonal dephasing preserves the Hilbert--Schmidt
distance between two finite complex kernels exactly when their
off-diagonal entries already agree. Thus the contraction is strict
precisely when the two kernels differ in at least one erased
off-diagonal relation.

**Assumptions:** two arbitrary finite complex kernels of the same
dimension. No positivity, Hermiticity, or normalization assumption
is required. -/
theorem finiteDiagonalReduction_pairwise_hilbertSchmidt_distance_eq_iff_offDiagonal_equal
    {N : ℕ} (K L : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j,
      Complex.normSq
        (finiteDiagonalReduction K i j -
          finiteDiagonalReduction L i j)) =
      ∑ i, ∑ j, Complex.normSq (K i j - L i j) ↔
    ∀ i j, i ≠ j → K i j = L i j := by
  have hdiag :
      (∑ i, ∑ j,
        Complex.normSq
          (finiteDiagonalReduction K i j -
            finiteDiagonalReduction L i j)) =
        ∑ i, Complex.normSq (K i i - L i i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [finiteDiagonalReduction]
    · intro j hj hji
      simp [finiteDiagonalReduction, Ne.symm hji]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  have hpyth :=
    finiteDiagonalReduction_hilbertSchmidt_pairwise_pythagorean K L
  constructor
  · intro heq i j hij
    have htail :
        (∑ a, ∑ b,
          Complex.normSq
            ((K a b - finiteDiagonalReduction K a b) -
              (L a b - finiteDiagonalReduction L a b))) = 0 := by
      have hbalance := hpyth
      rw [← heq, hdiag] at hbalance
      linarith
    have hinner :
        Complex.normSq
            ((K i j - finiteDiagonalReduction K i j) -
              (L i j - finiteDiagonalReduction L i j)) ≤
          ∑ b, Complex.normSq
            ((K i b - finiteDiagonalReduction K i b) -
              (L i b - finiteDiagonalReduction L i b)) :=
      Finset.single_le_sum
        (f := fun b =>
          Complex.normSq
            ((K i b - finiteDiagonalReduction K i b) -
              (L i b - finiteDiagonalReduction L i b)))
        (fun b hb => Complex.normSq_nonneg _) (Finset.mem_univ j)
    have houter :
        (∑ b, Complex.normSq
          ((K i b - finiteDiagonalReduction K i b) -
            (L i b - finiteDiagonalReduction L i b))) ≤
          ∑ a, ∑ b, Complex.normSq
            ((K a b - finiteDiagonalReduction K a b) -
              (L a b - finiteDiagonalReduction L a b)) :=
      Finset.single_le_sum
        (f := fun a => ∑ b,
          Complex.normSq
            ((K a b - finiteDiagonalReduction K a b) -
              (L a b - finiteDiagonalReduction L a b)))
        (fun a ha => Finset.sum_nonneg fun b hb =>
          Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hzero :
        Complex.normSq
          ((K i j - finiteDiagonalReduction K i j) -
            (L i j - finiteDiagonalReduction L i j)) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    have hentry :
        (K i j - finiteDiagonalReduction K i j) -
          (L i j - finiteDiagonalReduction L i j) = 0 :=
      Complex.normSq_eq_zero.mp hzero
    have hdiff : K i j - L i j = 0 := by
      simpa [finiteDiagonalReduction, hij] using hentry
    exact sub_eq_zero.mp hdiff
  · intro hoff
    have htail :
        (∑ i, ∑ j,
          Complex.normSq
            ((K i j - finiteDiagonalReduction K i j) -
              (L i j - finiteDiagonalReduction L i j))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hij : i = j
      · subst j
        simp [finiteDiagonalReduction]
      · simp [finiteDiagonalReduction, hij, hoff i j hij]
    calc
      (∑ i, ∑ j,
          Complex.normSq
            (finiteDiagonalReduction K i j -
              finiteDiagonalReduction L i j)) =
          ∑ i, Complex.normSq (K i i - L i i) := hdiag
      _ = (∑ i, Complex.normSq (K i i - L i i)) + 0 := by simp
      _ = ∑ i, ∑ j, Complex.normSq (K i j - L i j) := by
          rw [hpyth, htail]



/-- Complete diagonal dephasing of an arbitrary finite complex Gram
kernel has an explicit quadratic-energy formula: each state coordinate
contributes its coefficient norm-square times the total squared norm
of that coordinate's full feature vector. This extends the rank-one
pure-kernel calculation to an arbitrary finite feature dimension.

**Assumptions:** a finite feature map with state dimension N and feature
dimension M, and an arbitrary coefficient vector. No normalization,
full-rank, or linear-independence assumption is required. -/
theorem finiteDiagonalReduction_gramKernel_quadratic_eq_feature_energy
    {N M : ℕ} (φ : Fin N → Fin M → ℂ) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
        (finiteDiagonalReduction (finiteComplexGramKernel φ)) c =
      (∑ i, Complex.normSq (c i) *
        (∑ k, Complex.normSq (φ i k)) : ℝ) := by
  show finiteComplexKernelQuadratic
        (finiteDiagonalReduction (finiteComplexGramPositiveKernel φ).kernel) c =
      (∑ i, Complex.normSq (c i) *
        (∑ k, Complex.normSq (φ i k)) : ℝ)
  rw [finiteDiagonalReduction_quadratic_eq_diagonal_sum
    (finiteComplexGramPositiveKernel φ) c]
  apply congrArg Complex.ofReal
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  show ((finiteComplexGramKernel φ) i i).re =
    ∑ k, Complex.normSq (φ i k)
  unfold finiteComplexGramKernel
  change Complex.reAddGroupHom (∑ k, star (φ i k) * φ i k) =
    ∑ k, Complex.normSq (φ i k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Complex.normSq, Complex.mul_re, Complex.conj_re, Complex.conj_im]


/-- The Hilbert--Schmidt distance lost by complete diagonal
dephasing is exactly the squared distance between the erased
off-diagonal parts. This gives a quantitative defect formula,
rather than only a contractivity or equality criterion.

**Assumptions:** two arbitrary finite complex kernels of the same
dimension. No positivity, Hermiticity, or normalization assumption
is required. -/
theorem finiteDiagonalReduction_pairwise_hilbertSchmidt_offDiagonal_defect
    {N : ℕ} (K L : Fin N → Fin N → ℂ) :
    (∑ i, ∑ j, Complex.normSq (K i j - L i j)) =
      (∑ i, ∑ j,
        Complex.normSq
          (finiteDiagonalReduction K i j -
            finiteDiagonalReduction L i j)) +
      (∑ i, ∑ j,
        if i ≠ j then Complex.normSq (K i j - L i j) else 0) := by
  have hpyth :=
    finiteDiagonalReduction_hilbertSchmidt_pairwise_pythagorean K L
  have hdiag :
      (∑ i, ∑ j,
        Complex.normSq
          (finiteDiagonalReduction K i j -
            finiteDiagonalReduction L i j)) =
        ∑ i, Complex.normSq (K i i - L i i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [finiteDiagonalReduction]
    · intro j hj hji
      simp [finiteDiagonalReduction, Ne.symm hji]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  have hoff :
      (∑ i, ∑ j,
        Complex.normSq
          ((K i j - finiteDiagonalReduction K i j) -
            (L i j - finiteDiagonalReduction L i j))) =
      ∑ i, ∑ j,
        if i ≠ j then Complex.normSq (K i j - L i j) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalReduction]
    · simp [finiteDiagonalReduction, hij]
  rw [← hdiag, hoff] at hpyth
  exact hpyth

end CRPCRD.Omnidirectional
