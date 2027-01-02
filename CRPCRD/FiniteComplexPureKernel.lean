import Mathlib
import CRPCRD.FiniteComplexGramKernel

/-!
# Finite complex pure relation kernels

A finite sesquilinear specialization of Proposition 4.2 in
"Omnidirectional Complementary Relational Dynamics".

The source paper writes ΓΨ(i,j) = Ψ(i) * conj(Ψ(j)) and uses
the Hermitian quadratic form with conjugation on the first
coefficient. In this module the parameter ψ denotes the conjugate
feature, ψ = conj(Ψ). Thus the implemented Gram formula
  Γ(i,j) = conj(ψ(i)) * ψ(j)
is exactly the source kernel, not a different positivity convention.
The operator range is the span of conj(ψ), which is the source field Ψ.
This is a finite specialization; no continuum or bundle claim is made.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

private theorem complexStarMul_eq_normSq (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem complexMulStar_eq_normSq (z : ℂ) :
    z * star z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact complexStarMul_eq_normSq z

private theorem complexMulStar_sum_eq_normSq_sum {N : ℕ}
    (ψ : Fin N → ℂ) :
    (∑ i, ψ i * star (ψ i)) =
      (∑ i, Complex.normSq (ψ i) : ℂ) := by
  calc
    (∑ i, ψ i * star (ψ i)) =
        ∑ i, (Complex.normSq (ψ i) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact complexMulStar_eq_normSq (ψ i)
    _ = (∑ i, Complex.normSq (ψ i) : ℂ) := by simp

/-- The complex pure relation kernel with the Hermitian convention. -/
def finiteComplexPureKernel {N : ℕ}
    (ψ : Fin N → ℂ) (i j : Fin N) : ℂ :=
  star (ψ i) * ψ j


/-- A common unit-modulus phase on the state leaves the Hermitian
pure relation kernel unchanged. -/
theorem finiteComplexPureKernel_commonPhase_invariant
    {N : ℕ} (ψ : Fin N → ℂ) (θ : ℂ)
    (hθ : Complex.normSq θ = 1) (i j : Fin N) :
    finiteComplexPureKernel (fun k => θ * ψ k) i j =
      finiteComplexPureKernel ψ i j := by
  unfold finiteComplexPureKernel
  have hunit : star θ * θ = 1 := by
    calc
      star θ * θ = (Complex.normSq θ : ℂ) := by
        simpa [Complex.star_def] using
          Complex.normSq_eq_conj_mul_self.symm
      _ = 1 := by exact_mod_cast hθ
  calc
    star (θ * ψ i) * (θ * ψ j) =
        (star θ * θ) *
          (star (ψ i) * ψ j) := by
            simp only [star_mul]
            ring_nf
    _ = star (ψ i) * ψ j := by rw [hunit]; ring

/-- Without imposing unit modulus, a common phase multiplies the
Hermitian pure kernel by its squared magnitude. -/
theorem finiteComplexPureKernel_commonScalar_scale
    {N : ℕ} (ψ : Fin N → ℂ) (θ : ℂ) (i j : Fin N) :
    finiteComplexPureKernel (fun k => θ * ψ k) i j =
      Complex.normSq θ * finiteComplexPureKernel ψ i j := by
  unfold finiteComplexPureKernel
  calc
    star (θ * ψ i) * (θ * ψ j) =
        (star θ * θ) * (star (ψ i) * ψ j) := by
          simp only [star_mul]
          ring
    _ = (Complex.normSq θ : ℂ) * (star (ψ i) * ψ j) := by
          exact congrArg
            (fun z : ℂ => z * (star (ψ i) * ψ j))
            Complex.normSq_eq_conj_mul_self.symm


/-- The finite complex operator associated with the pure kernel. -/
def finiteComplexPureKernelOperator {N : ℕ}
    (ψ f : Fin N → ℂ) : Fin N → ℂ :=
  fun i => ∑ j, finiteComplexPureKernel ψ i j * f j

/-- The rank-one operator factors through one scalar pairing. -/
theorem finiteComplexPureKernelOperator_factorization {N : ℕ}
    (ψ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ f =
      (∑ j, ψ j * f j) • (fun i => star (ψ i)) := by
  funext i
  simp only [finiteComplexPureKernelOperator, Pi.smul_apply, smul_eq_mul,
    finiteComplexPureKernel]
  calc
    (∑ j, (star (ψ i) * ψ j) * f j) =
        ∑ j, star (ψ i) * (ψ j * f j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = star (ψ i) * (∑ j, ψ j * f j) := by
          rw [Finset.mul_sum]
    _ = (∑ j, ψ j * f j) * star (ψ i) := by
          ring
/-- The squared norm of the output of a finite pure-kernel
operator is the squared norm of its defining feature multiplied by
the squared magnitude of the scalar feature pairing. This gives an
exact gain identity for every input, including the zero-feature and
zero-pairing cases, rather than only describing the operator's range.

**Assumptions:** an arbitrary finite complex feature vector and an
arbitrary finite complex input vector. No normalization or
nonvanishing assumption is imposed. -/
theorem finiteComplexPureKernelOperator_output_normSq_factorization
    {N : ℕ} (ψ f : Fin N → ℂ) :
    (∑ i, Complex.normSq
      (finiteComplexPureKernelOperator ψ f i)) =
      (∑ i, Complex.normSq (ψ i)) *
        Complex.normSq (∑ j, ψ j * f j) := by
  rw [finiteComplexPureKernelOperator_factorization]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i, Complex.normSq
        ((∑ j, ψ j * f j) * star (ψ i))) =
      ∑ i, Complex.normSq (∑ j, ψ j * f j) *
        Complex.normSq (star (ψ i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Complex.normSq_mul]
    _ = Complex.normSq (∑ j, ψ j * f j) *
        (∑ i, Complex.normSq (ψ i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp [Complex.normSq]
    _ = (∑ i, Complex.normSq (ψ i)) *
        Complex.normSq (∑ j, ψ j * f j) := by ring

/-- The operator's output always belongs to the span of its defining
conjugate feature vector. -/
theorem finiteComplexPureKernelOperator_mem_span {N : ℕ}
    (ψ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ f ∈
      Submodule.span ℂ ({fun i => star (ψ i)} :
        Set (Fin N → ℂ)) := by
  rw [finiteComplexPureKernelOperator_factorization]
  exact Submodule.smul_mem
    (Submodule.span ℂ ({fun i => star (ψ i)} :
      Set (Fin N → ℂ)))
    (∑ j, ψ j * f j)
    (Submodule.subset_span (by simp))

/-- If the state vector is nonzero, the operator range spans exactly
one dimension. -/
theorem finiteComplexPureKernelOperator_range_eq_span_of_nonzero
    {N : ℕ} (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) :
    Submodule.span ℂ (Set.range (finiteComplexPureKernelOperator ψ)) =
      Submodule.span ℂ ({fun i => star (ψ i)} :
        Set (Fin N → ℂ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨f, rfl⟩
    exact finiteComplexPureKernelOperator_mem_span ψ f
  · apply Submodule.span_le.mpr
    intro y hy
    have hyEq : y = (fun i => star (ψ i)) := by
      simpa using hy
    rw [hyEq]
    have hex : ∃ i, ψ i ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      apply hψ
      funext i
      exact hnot i
    obtain ⟨i, hi⟩ := hex
    let f : Fin N → ℂ := fun j =>
      if j = i then (ψ i)⁻¹ else 0
    have hpair : (∑ j, ψ j * f j) = 1 := by
      simp [f, hi]
    have hout :
        finiteComplexPureKernelOperator ψ f =
          (fun j => star (ψ j)) := by
      rw [finiteComplexPureKernelOperator_factorization, hpair]
      simp
    exact Submodule.subset_span ⟨f, hout⟩


/-- Applying the pure-kernel operator twice multiplies its output
by the squared norm of the defining state. -/
theorem finiteComplexPureKernelOperator_comp_self {N : ℕ}
    (ψ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ
      (finiteComplexPureKernelOperator ψ f) =
      (∑ i, Complex.normSq (ψ i)) •
        finiteComplexPureKernelOperator ψ f := by
  rw [finiteComplexPureKernelOperator_factorization ψ
    (finiteComplexPureKernelOperator ψ f)]
  have hpair :
      (∑ j, ψ j * finiteComplexPureKernelOperator ψ f j) =
        (∑ j, Complex.normSq (ψ j)) *
          (∑ j, ψ j * f j) := by
    rw [finiteComplexPureKernelOperator_factorization ψ f]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      (∑ j, ψ j * ((∑ k, ψ k * f k) * star (ψ j))) =
          ∑ j, Complex.normSq (ψ j) *
            (∑ k, ψ k * f k) := by
              apply Finset.sum_congr rfl
              intro j hj
              calc
                ψ j * ((∑ k, ψ k * f k) * star (ψ j)) =
                    (ψ j * star (ψ j)) * (∑ k, ψ k * f k) := by ring
                _ = Complex.normSq (ψ j) * (∑ k, ψ k * f k) := by
                    rw [complexMulStar_eq_normSq]
      _ = (∑ j, (Complex.normSq (ψ j) : ℂ)) *
            (∑ k, ψ k * f k) := by
              rw [Finset.sum_mul]
      _ = ((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) *
            (∑ k, ψ k * f k) := by
              exact congrArg
                (fun z : ℂ => z * (∑ k, ψ k * f k))
                (Complex.ofReal_sum Finset.univ
                  (fun j : Fin N => Complex.normSq (ψ j))).symm
  rw [hpair, finiteComplexPureKernelOperator_factorization ψ f]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring


/-- Composition of two finite rank-one pure-kernel operators is
again rank one: the intermediate feature is contracted against the
outer feature, and the remaining input dependence is the inner
feature pairing.

**Assumptions:** arbitrary finite complex feature vectors and an
arbitrary finite complex input vector. No normalization or
nonvanishing assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_compose_cross_factorization
    {N : ℕ} (ψ φ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ f) =
      ((∑ j, ψ j * star (φ j)) *
        (∑ k, φ k * f k)) •
          (fun i => star (ψ i)) := by
  rw [finiteComplexPureKernelOperator_factorization ψ
    (finiteComplexPureKernelOperator φ f)]
  rw [finiteComplexPureKernelOperator_factorization φ f]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpair :
      (∑ j, ψ j *
          ((∑ k, φ k * f k) * star (φ j))) =
        (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
    calc
      (∑ j, ψ j *
          ((∑ k, φ k * f k) * star (φ j))) =
        ∑ j, (ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
            rw [Finset.sum_mul]
  rw [hpair]
 

/-- The squared output norm of two successively composed finite
pure-kernel operators factors into the outer feature energy, the
squared magnitude of the cross-feature overlap, and the squared
magnitude of the inner input pairing. This gives an exact
three-factor gain law for a heterogeneous rank-one composition.

**Assumptions:** arbitrary finite complex feature vectors and an
arbitrary finite complex input vector. Zero features and zero
pairings are allowed; no normalization assumption is imposed. -/
theorem finiteComplexPureKernelOperator_compose_output_normSq_cross_gain
    {N : ℕ} (ψ φ f : Fin N → ℂ) :
    (∑ i, Complex.normSq
      (finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ f) i)) =
      (∑ i, Complex.normSq (ψ i)) *
        Complex.normSq (∑ j, ψ j * star (φ j)) *
        Complex.normSq (∑ k, φ k * f k) := by
  rw [finiteComplexPureKernelOperator_output_normSq_factorization]
  have hpair :
      (∑ j, ψ j *
          finiteComplexPureKernelOperator φ f j) =
        (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
    calc
      (∑ j, ψ j *
          finiteComplexPureKernelOperator φ f j) =
        ∑ j, (ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [finiteComplexPureKernelOperator_factorization]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
      _ = (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * f k) := by
            rw [Finset.sum_mul]
  rw [hpair, Complex.normSq_mul]
  ring




/-- The squared Frobenius norm of the matrix product of two
finite pure-kernel operators factors into the outer feature energy,
the squared magnitude of the oriented cross-feature overlap, and
the inner feature energy. This is a matrix-level energy identity,
not merely an output estimate for one chosen input.

**Assumptions:** arbitrary finite complex feature vectors. Zero
features and zero overlaps are allowed; no normalization,
nonvanishing, or support assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_compose_matrix_frobenius_normSq_factorization
    {N : ℕ} (ψ φ : Fin N → ℂ) :
    (∑ i, ∑ j, Complex.normSq
      (∑ k, finiteComplexPureKernel ψ i k *
        finiteComplexPureKernel φ k j)) =
      (∑ i, Complex.normSq (ψ i)) *
        Complex.normSq (∑ k, ψ k * star (φ k)) *
          (∑ j, Complex.normSq (φ j)) := by
  have hstar (z : ℂ) :
      Complex.normSq (star z) = Complex.normSq z := by
    simp [Complex.normSq]
  have hentry (i j : Fin N) :
      (∑ k, finiteComplexPureKernel ψ i k *
        finiteComplexPureKernel φ k j) =
        star (ψ i) * (∑ k, ψ k * star (φ k)) * φ j := by
    calc
      (∑ k, finiteComplexPureKernel ψ i k *
          finiteComplexPureKernel φ k j) =
        ∑ k, (star (ψ i) * (ψ k * star (φ k))) * φ j := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [finiteComplexPureKernel]
          ring
      _ = (star (ψ i) * (∑ k, ψ k * star (φ k))) * φ j := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc
    (∑ i, ∑ j, Complex.normSq
        (∑ k, finiteComplexPureKernel ψ i k *
          finiteComplexPureKernel φ k j)) =
      ∑ i, ∑ j,
        Complex.normSq (star (ψ i)) *
          Complex.normSq (∑ k, ψ k * star (φ k)) *
            Complex.normSq (φ j) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hentry, Complex.normSq_mul, Complex.normSq_mul]
    _ = ∑ i, ∑ j,
          (Complex.normSq (ψ i) *
            Complex.normSq (∑ k, ψ k * star (φ k))) *
              Complex.normSq (φ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hstar]
    _ = ∑ i,
          (Complex.normSq (ψ i) *
            Complex.normSq (∑ k, ψ k * star (φ k))) *
              (∑ j, Complex.normSq (φ j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
    _ = (∑ i,
          Complex.normSq (ψ i) *
            Complex.normSq (∑ k, ψ k * star (φ k))) *
              (∑ j, Complex.normSq (φ j)) := by
          rw [← Finset.sum_mul]
    _ = ((∑ i, Complex.normSq (ψ i)) *
          Complex.normSq (∑ k, ψ k * star (φ k))) *
              (∑ j, Complex.normSq (φ j)) := by
          rw [← Finset.sum_mul]
    _ = (∑ i, Complex.normSq (ψ i)) *
          Complex.normSq (∑ k, ψ k * star (φ k)) *
            (∑ j, Complex.normSq (φ j)) := by ring


/-- Three successive finite rank-one pure-kernel operators collapse
to one outer feature vector, with the two intermediate oriented
feature overlaps and the innermost input pairing as scalar factors.

**Assumptions:** three arbitrary finite complex feature vectors and
an arbitrary finite complex input vector. Zero features and zero
pairings are allowed; no normalization or nonvanishing assumptions
are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_factorization
    {N : ℕ} (ψ φ χ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ
          (finiteComplexPureKernelOperator χ f)) =
      ((∑ j, ψ j * star (φ j)) *
        (∑ k, φ k * star (χ k)) *
        (∑ l, χ l * f l)) •
          (fun i => star (ψ i)) := by
  rw [finiteComplexPureKernelOperator_compose_cross_factorization]
  have hpair :
      (∑ k, φ k *
          finiteComplexPureKernelOperator χ f k) =
        (∑ k, φ k * star (χ k)) *
          (∑ l, χ l * f l) := by
    calc
      (∑ k, φ k *
          finiteComplexPureKernelOperator χ f k) =
        ∑ k, (φ k * star (χ k)) *
          (∑ l, χ l * f l) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [finiteComplexPureKernelOperator_factorization]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
      _ = (∑ k, φ k * star (χ k)) *
          (∑ l, χ l * f l) := by
            rw [Finset.sum_mul]
  rw [hpair]
  congr 1
  ring



/-- Three successive finite pure-kernel operators annihilate every
input exactly when at least one endpoint feature vanishes or one of
the two adjacent oriented feature overlaps vanishes.

**Assumptions:** arbitrary finite complex feature vectors. Zero
features and zero overlaps are allowed; no normalization, support,
or nonvanishing assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_eq_zero_iff_chain_annihilation
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∀ f, finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ
          (finiteComplexPureKernelOperator χ f)) = 0) ↔
      ψ = 0 ∨
        (∑ j, ψ j * star (φ j) = 0) ∨
          (∑ k, φ k * star (χ k) = 0) ∨
            χ = 0 := by
  constructor
  · intro hzero
    by_cases hψ : ψ = 0
    · exact Or.inl hψ
    · by_cases hχ : χ = 0
      · exact Or.inr (Or.inr (Or.inr hχ))
      · obtain ⟨i, hψi⟩ : ∃ i, ψ i ≠ 0 := by
          by_contra h
          push_neg at h
          apply hψ
          funext k
          exact h k
        obtain ⟨l, hχl⟩ : ∃ l, χ l ≠ 0 := by
          by_contra h
          push_neg at h
          apply hχ
          funext k
          exact h k
        let f : Fin N → ℂ := fun k =>
          if k = l then (χ l)⁻¹ else 0
        have hinput : (∑ k, χ k * f k) = 1 := by
          simp [f, hχl]
        have hcomp := hzero f
        rw [finiteComplexPureKernelOperator_triple_compose_factorization,
          hinput] at hcomp
        have hcoord := congrFun hcomp i
        have hprod :
            ((∑ j, ψ j * star (φ j)) *
              (∑ k, φ k * star (χ k))) * star (ψ i) = 0 := by
          simpa [Pi.smul_apply, smul_eq_mul] using hcoord
        rcases mul_eq_zero.mp hprod with hab | hstar
        · rcases mul_eq_zero.mp hab with hfirst | hsecond
          · exact Or.inr (Or.inl hfirst)
          · exact Or.inr (Or.inr (Or.inl hsecond))
        · exact False.elim ((star_ne_zero.mpr hψi) hstar)
  · rintro (hψ | hfirst | hsecond | hχ)
    · intro f
      subst ψ
      rw [finiteComplexPureKernelOperator_triple_compose_factorization]
      simp
    · intro f
      rw [finiteComplexPureKernelOperator_triple_compose_factorization,
        hfirst, zero_mul, zero_mul, zero_smul]
    · intro f
      rw [finiteComplexPureKernelOperator_triple_compose_factorization,
        hsecond, mul_zero, zero_mul, zero_smul]
    · intro f
      subst χ
      rw [finiteComplexPureKernelOperator_triple_compose_factorization]
      simp


/-- The squared output norm of three successively composed finite
pure-kernel operators is the outer feature energy multiplied by the
squared magnitudes of both intermediate feature overlaps and the
innermost input pairing. This is the exact finite gain law for a
three-link rank-one chain.

**Assumptions:** three arbitrary finite complex feature vectors and
an arbitrary finite complex input vector. Zero features and zero
pairings are allowed; no normalization or nonvanishing assumptions
are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_output_normSq_gain
    {N : ℕ} (ψ φ χ f : Fin N → ℂ) :
    (∑ i, Complex.normSq
      (finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ
          (finiteComplexPureKernelOperator χ f)) i)) =
      (∑ i, Complex.normSq (ψ i)) *
        Complex.normSq (∑ j, ψ j * star (φ j)) *
        Complex.normSq (∑ k, φ k * star (χ k)) *
        Complex.normSq (∑ l, χ l * f l) := by
  rw [finiteComplexPureKernelOperator_output_normSq_factorization]
  have hmiddle :=
    finiteComplexPureKernelOperator_compose_cross_factorization
      φ χ f
  have hpair :
      (∑ j, ψ j *
          finiteComplexPureKernelOperator φ
            (finiteComplexPureKernelOperator χ f) j) =
        (∑ j, ψ j * star (φ j)) *
          ((∑ k, φ k * star (χ k)) *
            (∑ l, χ l * f l)) := by
    calc
      (∑ j, ψ j *
          finiteComplexPureKernelOperator φ
            (finiteComplexPureKernelOperator χ f) j) =
        ∑ j, (ψ j * star (φ j)) *
          ((∑ k, φ k * star (χ k)) *
            (∑ l, χ l * f l)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [hmiddle]
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
      _ = (∑ j, ψ j * star (φ j)) *
          ((∑ k, φ k * star (χ k)) *
            (∑ l, χ l * f l)) := by
              rw [← Finset.sum_mul]
  rw [hpair, Complex.normSq_mul, Complex.normSq_mul]
  ring



/-- Three successive finite pure-kernel operators are covariant
under independent complex rescaling of their feature vectors: the
whole composed output is multiplied by the product of the three
squared scalar magnitudes.

**Assumptions:** arbitrary finite complex feature vectors, arbitrary
finite complex input, and arbitrary complex scaling factors. Zero
features and zero scalars are allowed; no normalization or
nonvanishing assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_independent_scalar_covariant
    {N : ℕ} (ψ φ χ f : Fin N → ℂ) (a b c : ℂ) :
    finiteComplexPureKernelOperator (fun i => a * ψ i)
      (finiteComplexPureKernelOperator (fun i => b * φ i)
        (finiteComplexPureKernelOperator (fun i => c * χ i) f)) =
      ((Complex.normSq a : ℂ) * Complex.normSq b *
        Complex.normSq c) •
          finiteComplexPureKernelOperator ψ
            (finiteComplexPureKernelOperator φ
              (finiteComplexPureKernelOperator χ f)) := by
  have h1 :
      (∑ j, a * ψ j * (star (φ j) * star b)) =
        star b * a * (∑ j, ψ j * star (φ j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have h2 :
      (∑ k, b * φ k * (star (χ k) * star c)) =
        star c * b * (∑ k, φ k * star (χ k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h3 :
      (∑ l, c * χ l * f l) =
        c * (∑ l, χ l * f l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [finiteComplexPureKernelOperator_triple_compose_factorization,
    finiteComplexPureKernelOperator_triple_compose_factorization]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [h1, h2, h3, ← complexStarMul_eq_normSq a,
    ← complexStarMul_eq_normSq b, ← complexStarMul_eq_normSq c]
  ring

/-- The composition of two finite pure-kernel operators is the zero
operator exactly when the outer feature vanishes, the oriented
cross-feature overlap vanishes, or the inner feature vanishes. This
separates the three distinct mechanisms that annihilate a rank-one
composition.

**Assumptions:** arbitrary finite complex feature vectors. No
normalization, nonzero, or support assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_compose_eq_zero_iff_outer_zero_or_overlap_zero_or_inner_zero
    {N : ℕ} (ψ φ : Fin N → ℂ) :
    (∀ f, finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator φ f) = 0) ↔
      ψ = 0 ∨
        (∑ j, ψ j * star (φ j) = 0) ∨
          φ = 0 := by
  constructor
  · intro hzero
    by_cases hψ : ψ = 0
    · exact Or.inl hψ
    · by_cases hφ : φ = 0
      · exact Or.inr (Or.inr hφ)
      · obtain ⟨i, hψi⟩ : ∃ i, ψ i ≠ 0 := by
          by_contra h
          push_neg at h
          apply hψ
          funext k
          exact h k
        obtain ⟨j, hφj⟩ : ∃ j, φ j ≠ 0 := by
          by_contra h
          push_neg at h
          apply hφ
          funext k
          exact h k
        let f : Fin N → ℂ := fun k =>
          if k = j then (φ j)⁻¹ else 0
        have hinput : (∑ k, φ k * f k) = 1 := by
          simp [f, hφj]
        have hcomp := hzero f
        rw [finiteComplexPureKernelOperator_compose_cross_factorization]
          at hcomp
        have hcoord := congrFun hcomp i
        have hprod :
            (∑ k, ψ k * star (φ k)) * star (ψ i) = 0 := by
          simpa [Pi.smul_apply, smul_eq_mul, hinput] using hcoord
        rcases mul_eq_zero.mp hprod with hoverlap | hstar
        · exact Or.inr (Or.inl hoverlap)
        · exact False.elim ((star_ne_zero.mpr hψi) hstar)
  · rintro (hψ | hoverlap | hφ)
    · intro f
      subst ψ
      rw [finiteComplexPureKernelOperator_compose_cross_factorization]
      simp
    · intro f
      rw [finiteComplexPureKernelOperator_compose_cross_factorization,
        hoverlap, zero_mul, zero_smul]
    · intro f
      subst φ
      rw [finiteComplexPureKernelOperator_compose_cross_factorization]
      simp

/-- The finite trace of the composition of two pure-kernel
operators is the product of their opposite cross-feature pairings.

**Assumptions:** arbitrary finite complex feature vectors. No
normalization or nonvanishing assumption is imposed. -/
theorem finiteComplexPureKernelOperator_compose_trace_cross_factorization
    {N : ℕ} (ψ φ : Fin N → ℂ) :
    (∑ i, ∑ j,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j i) =
      (∑ i, star (ψ i) * φ i) *
        (∑ j, ψ j * star (φ j)) := by
  calc
    (∑ i, ∑ j,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j i) =
      ∑ i, (star (ψ i) * φ i) *
        (∑ j, ψ j * star (φ j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            (∑ j, finiteComplexPureKernel ψ i j *
                finiteComplexPureKernel φ j i) =
              ∑ j, (star (ψ i) * φ i) *
                (ψ j * star (φ j)) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  simp only [finiteComplexPureKernel]
                  ring
            _ = (star (ψ i) * φ i) *
                (∑ j, ψ j * star (φ j)) := by
                  rw [Finset.mul_sum]
    _ = (∑ i, star (ψ i) * φ i) *
        (∑ j, ψ j * star (φ j)) := by
          rw [← Finset.sum_mul]

/-- A normalized finite complex pure state gives an idempotent
rank-one operator. -/
theorem finiteComplexPureKernelOperator_idempotent_of_normalized
    {N : ℕ} (ψ : Fin N → ℂ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1) :
    ∀ f, finiteComplexPureKernelOperator ψ
      (finiteComplexPureKernelOperator ψ f) =
      finiteComplexPureKernelOperator ψ f := by
  intro f
  rw [finiteComplexPureKernelOperator_comp_self, hnorm]
  simp

/-- The conjugate feature vector is fixed by the normalized
rank-one pure-kernel operator. -/
theorem finiteComplexPureKernelOperator_fixes_conjugate_state
    {N : ℕ} (ψ : Fin N → ℂ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1) :
    finiteComplexPureKernelOperator ψ
      (fun i => star (ψ i)) =
      (fun i => star (ψ i)) := by
  rw [finiteComplexPureKernelOperator_factorization]
  have hpair := complexMulStar_sum_eq_normSq_sum ψ
  have hnormC : (∑ i, (Complex.normSq (ψ i) : ℂ)) = 1 := by
    exact_mod_cast hnorm
  rw [hpair, hnormC]
  ext i
  simp



/-- The operator annihilates an input exactly when its scalar
feature pairing vanishes, provided the defining state is nonzero. -/
theorem finiteComplexPureKernelOperator_eq_zero_iff_pairing_eq_zero
    {N : ℕ} (ψ f : Fin N → ℂ) (hψ : ψ ≠ 0) :
    finiteComplexPureKernelOperator ψ f = 0 ↔
      (∑ j, ψ j * f j) = 0 := by
  constructor
  · intro hzero
    have hex : ∃ i, ψ i ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      apply hψ
      funext i
      exact hnot i
    obtain ⟨i, hi⟩ := hex
    have hcoord := congrFun hzero i
    rw [finiteComplexPureKernelOperator_factorization] at hcoord
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hstar : star (ψ i) ≠ 0 := star_ne_zero.mpr hi
    exact (mul_eq_zero.mp hcoord).resolve_right hstar
  · intro hpair
    rw [finiteComplexPureKernelOperator_factorization, hpair]
    simp

/-- The finite pure-kernel operator annihilates an input exactly
when either its defining feature vanishes or the input is orthogonal
to that feature under the operator's bilinear pairing.

**Assumptions:** arbitrary finite complex feature and input vectors.
Unlike the nonzero-feature criterion above, this characterization
also covers the degenerate zero operator without an extra hypothesis. -/
theorem finiteComplexPureKernelOperator_eq_zero_iff_pairing_or_zero_feature
    {N : ℕ} (ψ f : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ f = 0 ↔
      ψ = 0 ∨ (∑ j, ψ j * f j) = 0 := by
  constructor
  · intro hzero
    by_cases hψ : ψ = 0
    · exact Or.inl hψ
    · exact Or.inr
        ((finiteComplexPureKernelOperator_eq_zero_iff_pairing_eq_zero
          ψ f hψ).mp hzero)
  · rintro (hψ | hpair)
    · subst ψ
      rw [finiteComplexPureKernelOperator_factorization]
      simp
    · rw [finiteComplexPureKernelOperator_factorization, hpair]
      simp


/-- The conjugate feature vector is an eigenvector of the operator,
with eigenvalue equal to the total squared magnitude of ψ. -/
theorem finiteComplexPureKernelOperator_conjugate_state_eigen
    {N : ℕ} (ψ : Fin N → ℂ) :
    finiteComplexPureKernelOperator ψ
      (fun i => star (ψ i)) =
      (∑ i, Complex.normSq (ψ i)) •
        (fun i => star (ψ i)) := by
  rw [finiteComplexPureKernelOperator_factorization]
  have hpair := complexMulStar_sum_eq_normSq_sum ψ
  rw [hpair]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun z : ℂ => z * star (ψ i))
    (Complex.ofReal_sum Finset.univ
      (fun j : Fin N => Complex.normSq (ψ j))).symm

/-- A nonzero normalized pure state has a nonzero one-dimensional
operator range and a unit eigenvalue on its conjugate feature vector. -/
theorem finiteComplexPureKernelOperator_normalized_nonzero
    {N : ℕ} (ψ : Fin N → ℂ)
    (hψ : ψ ≠ 0)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1) :
    finiteComplexPureKernelOperator ψ
      (fun i => star (ψ i)) =
        (fun i => star (ψ i)) ∧
      Submodule.span ℂ (Set.range (finiteComplexPureKernelOperator ψ)) =
        Submodule.span ℂ ({fun i => star (ψ i)} :
          Set (Fin N → ℂ)) :=
  ⟨finiteComplexPureKernelOperator_fixes_conjugate_state ψ hnorm,
    finiteComplexPureKernelOperator_range_eq_span_of_nonzero ψ hψ⟩


/-- The finite complex pure kernel is Hermitian. -/
theorem finiteComplexPureKernel_hermitian {N : ℕ}
    (ψ : Fin N → ℂ) (i j : Fin N) :
    finiteComplexPureKernel ψ j i =
      star (finiteComplexPureKernel ψ i j) := by
  simp [finiteComplexPureKernel, star_mul]

/-- The pure-kernel quadratic form is exactly the squared magnitude
of the feature pairing. -/
theorem finiteComplexPureKernel_quadratic_eq_normSq {N : ℕ}
    (ψ c : Fin N → ℂ) :
    finiteComplexKernelQuadratic (finiteComplexPureKernel ψ) c =
      (Complex.normSq (∑ i, c i * ψ i) : ℂ) := by
  have hkernel :
      finiteComplexPureKernel ψ =
        finiteComplexGramKernel (fun i (_ : Fin 1) => ψ i) := by
    funext i j
    simp [finiteComplexPureKernel, finiteComplexGramKernel]
  rw [hkernel, finiteComplexGramQuadratic_eq_factorized]
  simp [finiteComplexGramFactorized, Complex.normSq]

/-- The finite complex pure kernel is positive semidefinite. -/
theorem finiteComplexPureKernel_positive {N : ℕ}
    (ψ c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic (finiteComplexPureKernel ψ) c).re ∧
      (finiteComplexKernelQuadratic (finiteComplexPureKernel ψ) c).im = 0 := by
  rw [finiteComplexPureKernel_quadratic_eq_normSq]
  exact ⟨Complex.normSq_nonneg _, by simp⟩


/-- Package the finite complex pure kernel together with its
Hermitian and positive-semidefinite proofs. -/
def finiteComplexPurePositiveKernel {N : ℕ}
    (ψ : Fin N → ℂ) : FiniteComplexPositiveKernel N where
  kernel := finiteComplexPureKernel ψ
  hermitian := finiteComplexPureKernel_hermitian ψ
  positive := finiteComplexPureKernel_positive ψ


/-- The diagonal of the pure kernel is the coordinate squared
magnitude, hence is real and nonnegative. -/
theorem finiteComplexPureKernel_diagonal {N : ℕ}
    (ψ : Fin N → ℂ) (i : Fin N) :
    finiteComplexPureKernel ψ i i =
      (Complex.normSq (ψ i) : ℂ) := by
  exact complexStarMul_eq_normSq (ψ i)

/-- A normalized finite pure state has unit total diagonal mass. -/
theorem finiteComplexPureKernel_trace_eq_one {N : ℕ}
    (ψ : Fin N → ℂ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1) :
    (∑ i, finiteComplexPureKernel ψ i i) = 1 := by
  simp_rw [finiteComplexPureKernel_diagonal]
  exact_mod_cast hnorm


/-- The finite trace of an arbitrary pure kernel is exactly
the squared norm of its feature vector. Unlike the normalized trace
identity, this formula imposes no normalization or nonzero assumption. -/
theorem finiteComplexPureKernel_trace_eq_normSq_sum {N : ℕ}
    (ψ : Fin N → ℂ) :
    (∑ i, finiteComplexPureKernel ψ i i) =
      (∑ i, Complex.normSq (ψ i) : ℝ) := by
  simp_rw [finiteComplexPureKernel_diagonal]
  exact_mod_cast
    (show (∑ i, Complex.normSq (ψ i)) =
      ∑ i, Complex.normSq (ψ i) from rfl)


/-- Scaling every feature coordinate by a common complex scalar scales
the finite pure-kernel trace by the scalar's squared magnitude. -/
theorem finiteComplexPureKernel_commonScalar_trace_scale {N : ℕ}
    (ψ : Fin N → ℂ) (θ : ℂ) :
    (∑ i, finiteComplexPureKernel (fun k => θ * ψ k) i i) =
      Complex.normSq θ * (∑ i, finiteComplexPureKernel ψ i i) := by
  calc
    (∑ i, finiteComplexPureKernel (fun k => θ * ψ k) i i) =
        ∑ i, Complex.normSq θ * finiteComplexPureKernel ψ i i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact finiteComplexPureKernel_commonScalar_scale ψ θ i i
    _ = Complex.normSq θ * (∑ i, finiteComplexPureKernel ψ i i) := by
          rw [Finset.mul_sum]


/-- Weighted sampling of a pure kernel remains a pure kernel, with
the state vector multiplied pointwise by the square root of the
sampling weight. -/
theorem finiteWeightedSampleComplexPureKernel_eq_pureKernel
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w =
      finiteComplexPureKernel
        (fun i => (Real.sqrt (w.value i) : ℂ) * ψ i) := by
  funext i j
  simp [finiteWeightedSampleKernel, finiteComplexPureKernel,
    star_mul]
  ring

/-- Weighted sampling preserves positivity of the finite complex
pure kernel. -/
theorem finiteWeightedSampleComplexPureKernel_positive
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w) c).im = 0 := by
  rw [finiteWeightedSampleComplexPureKernel_eq_pureKernel]
  exact finiteComplexPureKernel_positive
    (fun i => (Real.sqrt (w.value i) : ℂ) * ψ i) c

/-- The nonnegative weighted sample of a pure kernel is itself a
finite Hermitian positive kernel. -/
def finiteWeightedComplexPurePositiveKernel {N : ℕ}
    (ψ : Fin N → ℂ) (w : FiniteNonnegativeWeights N) :
    FiniteComplexPositiveKernel N where
  kernel := finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w
  hermitian := by
    intro i j
    exact finiteWeightedSampleKernel_hermitian
      (finiteComplexPurePositiveKernel ψ) w i j
  positive := finiteWeightedSampleComplexPureKernel_positive ψ w


/-- Each diagonal entry of the weighted pure kernel is the sample
weight times the original coordinate population. -/
theorem finiteWeightedSampleComplexPureKernel_diagonal
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (i : Fin N) :
    finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w i i =
      (w.value i * Complex.normSq (ψ i) : ℂ) := by
  rw [finiteWeightedSampleComplexPureKernel_eq_pureKernel]
  rw [finiteComplexPureKernel_diagonal]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← pow_two, Real.sq_sqrt (w.nonneg i)]
  simp

/-- The trace of the weighted sampled pure kernel is the total
weighted population. -/
theorem finiteWeightedSampleComplexPureKernel_trace
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    (∑ i, finiteWeightedSampleKernel
      (finiteComplexPureKernel ψ) w i i) =
      (∑ i, w.value i * Complex.normSq (ψ i) : ℝ) := by
  calc
    (∑ i, finiteWeightedSampleKernel
        (finiteComplexPureKernel ψ) w i i) =
      ∑ i, (w.value i * Complex.normSq (ψ i) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact finiteWeightedSampleComplexPureKernel_diagonal ψ w i
    _ = (∑ i, w.value i * Complex.normSq (ψ i) : ℝ) := by
        simp


/-- The weighted trace of a coherent superposition of two finite
complex pure states splits into the two individual retained
populations and an explicit interference contribution.

**Assumptions:** two arbitrary complex state vectors on a finite
index type and a finite nonnegative sampling-weight family. Neither
state is required to be normalized or nonzero. -/
theorem finiteWeightedSampleComplexPureKernel_trace_superposition_interference_decomposition
    {N : ℕ} (ψ φ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    (∑ i, w.value i * Complex.normSq (ψ i + φ i)) =
      (∑ i, w.value i * Complex.normSq (ψ i)) +
        (∑ i, w.value i * Complex.normSq (φ i)) +
          (∑ i, 2 * w.value i *
            ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
  have hcoordinate (i : Fin N) :
      Complex.normSq (ψ i + φ i) =
        Complex.normSq (ψ i) + Complex.normSq (φ i) +
          2 * ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im) := by
    simp [Complex.normSq, Complex.add_re, Complex.add_im]
    ring
  calc
    (∑ i, w.value i * Complex.normSq (ψ i + φ i)) =
        ∑ i, (w.value i * Complex.normSq (ψ i) +
          w.value i * Complex.normSq (φ i) +
          2 * w.value i *
            ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcoordinate i]
          ring
    _ = (∑ i, w.value i * Complex.normSq (ψ i)) +
          (∑ i, w.value i * Complex.normSq (φ i)) +
          (∑ i, 2 * w.value i *
            ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]


/-- The weighted trace of a finite pure kernel is nonnegative. -/
theorem finiteWeightedSampleComplexPureKernel_trace_nonneg
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    0 ≤ ∑ i, w.value i * Complex.normSq (ψ i) := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (w.nonneg i) (Complex.normSq_nonneg _)

/-- If every sampling weight is bounded above by B and the state is
normalized, the weighted sampled trace is at most B. -/
theorem finiteWeightedSampleComplexPureKernel_trace_le
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (B : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, w.value i ≤ B) :
    ∑ i, w.value i * Complex.normSq (ψ i) ≤ B := by
  calc
    (∑ i, w.value i * Complex.normSq (ψ i)) ≤
        ∑ i, B * Complex.normSq (ψ i) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hweight i)
            (Complex.normSq_nonneg _)
    _ = B * (∑ i, Complex.normSq (ψ i)) := by
          rw [Finset.mul_sum]
    _ = B := by rw [hnorm]; ring

/-- If all sampling weights lie in [0,1], the trace of a normalized
weighted pure kernel is itself in [0,1]. -/
theorem finiteWeightedSampleComplexPureKernel_trace_le_one
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, w.value i ≤ 1) :
    0 ≤ ∑ i, w.value i * Complex.normSq (ψ i) ∧
      ∑ i, w.value i * Complex.normSq (ψ i) ≤ 1 :=
  ⟨finiteWeightedSampleComplexPureKernel_trace_nonneg ψ w,
    finiteWeightedSampleComplexPureKernel_trace_le ψ w 1 hnorm hweight⟩


/-- If every sampling weight is bounded below by m and the state is
normalized, the weighted sampled pure-kernel trace is at least m.
This complements the upper trace estimate and gives a two-sided
retained-mass bound whenever the sampling weights lie in an interval.

**Assumptions:** a finite complex state with unit squared norm, a
finite nonnegative sampling-weight family, and a uniform real lower
bound on every sampling weight. No strict positivity or upper bound
on the weights is required. -/
theorem finiteWeightedSampleComplexPureKernel_trace_ge
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (m : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, m ≤ w.value i) :
    m ≤ ∑ i, w.value i * Complex.normSq (ψ i) := by
  calc
    m = ∑ i, m * Complex.normSq (ψ i) := by
      rw [← Finset.mul_sum, hnorm]
      ring
    _ ≤ ∑ i, w.value i * Complex.normSq (ψ i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hweight i)
        (Complex.normSq_nonneg _)

end



/--
The weighted trace of a sampled pure kernel vanishes exactly when
the original state is supported on coordinates whose sampling weight
is zero. Thus a nonzero state can have zero retained trace only if
every coordinate in its support is completely discarded.

**Assumptions:** a finite complex state and a finite family of
nonnegative sampling weights. No state normalization or strict
positivity assumption on the weights is required.
-/
theorem finiteWeightedSampleComplexPureKernel_trace_eq_zero_iff_supported_on_zero_weights
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    (∑ i, w.value i * Complex.normSq (ψ i) = 0) ↔
      ∀ i, w.value i = 0 ∨ ψ i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h i
      have hi := h i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hw | hψ
      · exact Or.inl hw
      · exact Or.inr (Complex.normSq_eq_zero.mp hψ)
    · intro h i hi
      rcases h i with hw | hψ
      · simp [hw]
      · simp [hψ]
  · intro i hi
    exact mul_nonneg (w.nonneg i) (Complex.normSq_nonneg _)

/--
For a normalized finite pure state and sampling weights bounded above
by B, the retained trace reaches the upper bound B exactly when every
occupied coordinate has sampling weight B. Thus equality in the
retained-mass estimate has a precise support characterization.

**Assumptions:** a finite complex state of unit squared norm, finite
nonnegative sampling weights, and a uniform upper bound B on those
weights. No strict positivity or lower bound on B is required.
-/
theorem finiteWeightedSampleComplexPureKernel_trace_eq_upper_bound_iff_supported_on_saturating_weights
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (B : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, w.value i ≤ B) :
    (∑ i, w.value i * Complex.normSq (ψ i) = B) ↔
      ∀ i, w.value i = B ∨ ψ i = 0 := by
  have hgap :
      (∑ i, (B - w.value i) * Complex.normSq (ψ i)) =
        B - ∑ i, w.value i * Complex.normSq (ψ i) := by
    calc
      (∑ i, (B - w.value i) * Complex.normSq (ψ i)) =
          ∑ i, (B * Complex.normSq (ψ i) -
            w.value i * Complex.normSq (ψ i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, B * Complex.normSq (ψ i)) -
            ∑ i, w.value i * Complex.normSq (ψ i) := by
              rw [Finset.sum_sub_distrib]
      _ = B - ∑ i, w.value i * Complex.normSq (ψ i) := by
              rw [← Finset.mul_sum, hnorm]
              ring
  have hzero :
      (∑ i, (B - w.value i) * Complex.normSq (ψ i) = 0) ↔
        ∀ i, (B - w.value i) * Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hweight i))
        (Complex.normSq_nonneg _)
  constructor
  · intro h i
    have hall := hzero.mp (by rw [hgap, h]; simp)
    have hi := hall i
    rcases mul_eq_zero.mp hi with hweight_eq | hnorm_eq
    · exact Or.inl (sub_eq_zero.mp hweight_eq).symm
    · exact Or.inr (Complex.normSq_eq_zero.mp hnorm_eq)
  · intro h
    have hall :
        ∀ i, (B - w.value i) * Complex.normSq (ψ i) = 0 := by
      intro i
      rcases h i with hw | hψ
      · simp [hw]
      · simp [hψ]
    have hsum := hzero.mpr hall
    rw [hgap] at hsum
    linarith


/-- The weighted trace attains a uniform lower sampling bound
exactly when every coordinate occupied by the state has weight equal
to that lower bound.

**Assumptions:** a normalized finite complex state, nonnegative
sampling weights, and a uniform lower bound on every weight. No
strict positivity of the weights or of the lower bound is required. -/
theorem finiteWeightedSampleComplexPureKernel_trace_eq_lower_bound_iff_supported_on_saturating_weights
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (m : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, m ≤ w.value i) :
    (∑ i, w.value i * Complex.normSq (ψ i) = m) ↔
      ∀ i, w.value i = m ∨ ψ i = 0 := by
  have hgap :
      (∑ i, (w.value i - m) * Complex.normSq (ψ i)) =
        (∑ i, w.value i * Complex.normSq (ψ i)) - m := by
    calc
      (∑ i, (w.value i - m) * Complex.normSq (ψ i)) =
          ∑ i, (w.value i * Complex.normSq (ψ i) -
            m * Complex.normSq (ψ i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, w.value i * Complex.normSq (ψ i)) -
            ∑ i, m * Complex.normSq (ψ i) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ i, w.value i * Complex.normSq (ψ i)) - m := by
              rw [← Finset.mul_sum, hnorm]
              ring
  have hzero :
      (∑ i, (w.value i - m) * Complex.normSq (ψ i) = 0) ↔
        ∀ i, (w.value i - m) * Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hweight i))
        (Complex.normSq_nonneg _)
  constructor
  · intro h
    have hall := hzero.mp (by rw [hgap, h]; simp)
    intro i
    have hi := hall i
    rcases mul_eq_zero.mp hi with hweight_eq | hnorm_eq
    · exact Or.inl (sub_eq_zero.mp hweight_eq)
    · exact Or.inr (Complex.normSq_eq_zero.mp hnorm_eq)
  · intro h
    have hall :
        ∀ i, (w.value i - m) * Complex.normSq (ψ i) = 0 := by
      intro i
      rcases h i with hw | hψ
      · simp [hw]
      · simp [hψ]
    have hsum := hzero.mpr hall
    rw [hgap] at hsum
    linarith


/-- The weighted trace is strictly above a uniform lower sampling
bound exactly when the state occupies at least one coordinate whose
weight is strictly above that bound.

**Assumptions:** a normalized finite complex state, nonnegative
sampling weights, and a uniform lower bound on every weight. No
strict positivity of the weights or of the lower bound is required. -/
theorem finiteWeightedSampleComplexPureKernel_trace_gt_lower_bound_iff_active_above_lower_bound
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (m : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, m ≤ w.value i) :
    m < ∑ i, w.value i * Complex.normSq (ψ i) ↔
      ∃ i, m < w.value i ∧ ψ i ≠ 0 := by
  have hgap :
      (∑ i, (w.value i - m) * Complex.normSq (ψ i)) =
        (∑ i, w.value i * Complex.normSq (ψ i)) - m := by
    calc
      (∑ i, (w.value i - m) * Complex.normSq (ψ i)) =
          ∑ i, (w.value i * Complex.normSq (ψ i) -
            m * Complex.normSq (ψ i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, w.value i * Complex.normSq (ψ i)) -
            ∑ i, m * Complex.normSq (ψ i) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ i, w.value i * Complex.normSq (ψ i)) - m := by
              rw [← Finset.mul_sum, hnorm]
              ring
  have hnonneg :
      0 ≤ ∑ i, (w.value i - m) * Complex.normSq (ψ i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (hweight i))
      (Complex.normSq_nonneg _)
  have hzero :
      (∑ i, (w.value i - m) * Complex.normSq (ψ i) = 0) ↔
        ∀ i, (w.value i - m) * Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hweight i))
        (Complex.normSq_nonneg _)
  constructor
  · intro h
    by_contra hactive
    push_neg at hactive
    have hallzero :
        ∀ i, (w.value i - m) * Complex.normSq (ψ i) = 0 := by
      intro i
      by_cases hψ : ψ i = 0
      · simp [hψ]
      · have hle : w.value i ≤ m :=
          le_of_not_gt (fun hgt => hψ (hactive i hgt))
        have heq : w.value i = m := le_antisymm hle (hweight i)
        simp [heq]
    have hsumzero := hzero.mpr hallzero
    rw [hgap] at hsumzero
    linarith
  · rintro ⟨i, hiw, hψ⟩
    have hterm :
        0 < (w.value i - m) * Complex.normSq (ψ i) :=
      mul_pos (sub_pos.mpr hiw) (Complex.normSq_pos.mpr hψ)
    have hsum :
        0 < ∑ j, (w.value j - m) * Complex.normSq (ψ j) :=
      Finset.sum_pos'
        (fun j hj =>
          mul_nonneg (sub_nonneg.mpr (hweight j))
            (Complex.normSq_nonneg _))
        ⟨i, Finset.mem_univ i, hterm⟩
    rw [hgap] at hsum
    linarith


/-- The weighted trace is strictly below a uniform upper sampling
bound exactly when the state occupies at least one coordinate whose
weight is strictly below that bound. This is the sharp strict form of
the finite retained-mass upper estimate.

**Assumptions:** a normalized finite complex state, nonnegative
sampling weights, and a uniform upper bound on every weight. No
strict positivity of the weights or of the upper bound is required. -/
theorem finiteWeightedSampleComplexPureKernel_trace_lt_upper_bound_iff_active_below_upper_bound
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (B : ℝ)
    (hnorm : ∑ i, Complex.normSq (ψ i) = 1)
    (hweight : ∀ i, w.value i ≤ B) :
    (∑ i, w.value i * Complex.normSq (ψ i) < B) ↔
      ∃ i, w.value i < B ∧ ψ i ≠ 0 := by
  have hgap :
      (∑ i, (B - w.value i) * Complex.normSq (ψ i)) =
        B - ∑ i, w.value i * Complex.normSq (ψ i) := by
    calc
      (∑ i, (B - w.value i) * Complex.normSq (ψ i)) =
          ∑ i, (B * Complex.normSq (ψ i) -
            w.value i * Complex.normSq (ψ i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, B * Complex.normSq (ψ i)) -
            ∑ i, w.value i * Complex.normSq (ψ i) := by
              rw [Finset.sum_sub_distrib]
      _ = B - ∑ i, w.value i * Complex.normSq (ψ i) := by
              rw [← Finset.mul_sum, hnorm]
              ring
  have hnonneg :
      0 ≤ ∑ i, (B - w.value i) * Complex.normSq (ψ i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (hweight i))
      (Complex.normSq_nonneg _)
  have hzero :
      (∑ i, (B - w.value i) * Complex.normSq (ψ i) = 0) ↔
        ∀ i, (B - w.value i) * Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hweight i))
        (Complex.normSq_nonneg _)
  constructor
  · intro h
    by_contra hactive
    push_neg at hactive
    have hallzero :
        ∀ i, (B - w.value i) * Complex.normSq (ψ i) = 0 := by
      intro i
      by_cases hψ : ψ i = 0
      · simp [hψ]
      · have hle : B ≤ w.value i :=
          le_of_not_gt (fun hlt => hψ (hactive i hlt))
        have heq : w.value i = B := le_antisymm (hweight i) hle
        simp [heq]
    have hsumzero := hzero.mpr hallzero
    rw [hgap] at hsumzero
    linarith
  · rintro ⟨i, hiw, hψ⟩
    have hterm :
        0 < (B - w.value i) * Complex.normSq (ψ i) :=
      mul_pos (sub_pos.mpr hiw) (Complex.normSq_pos.mpr hψ)
    have hsum :
        0 < ∑ j, (B - w.value j) * Complex.normSq (ψ j) :=
      Finset.sum_pos'
        (fun j hj =>
          mul_nonneg (sub_nonneg.mpr (hweight j))
            (Complex.normSq_nonneg _))
        ⟨i, Finset.mem_univ i, hterm⟩
    rw [hgap] at hsum
    linarith


/-- A weighted coherent superposition has the same trace as the
incoherent sum of its two component populations exactly when its
weighted real cross-inner-product vanishes.

**Assumptions:** arbitrary finite complex feature vectors and an
arbitrary finite family of nonnegative sampling weights. Neither
state is required to be normalized or nonzero. The criterion is
orthogonality with respect to the real part of the weighted complex
inner product; full complex orthogonality is sufficient but not
required. -/
theorem finiteWeightedSampleComplexPureKernel_trace_superposition_iff_weighted_real_inner_product_zero
    {N : ℕ} (ψ φ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    (∑ i, w.value i * Complex.normSq (ψ i + φ i)) =
        (∑ i, w.value i * Complex.normSq (ψ i)) +
          (∑ i, w.value i * Complex.normSq (φ i)) ↔
      (∑ i, w.value i *
        ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) = 0 := by
  have hdecomp :=
    finiteWeightedSampleComplexPureKernel_trace_superposition_interference_decomposition
      ψ φ w
  have hcross :
      (∑ i, 2 * w.value i *
        ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) =
      2 * (∑ i, w.value i *
        ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
    calc
      (∑ i, 2 * w.value i *
          ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) =
        ∑ i, 2 * (w.value i *
          ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 2 * (∑ i, w.value i *
          ((ψ i).re * (φ i).re + (ψ i).im * (φ i).im)) := by
            rw [← Finset.mul_sum]
  rw [hdecomp, hcross]
  constructor
  · intro h
    linarith
  · intro h
    linarith


/-- Coordinate-dependent lower and upper sampling envelopes give sharp
trace bounds for a finite pure state. Equality with either endpoint
holds exactly when every occupied coordinate saturates the corresponding
sampling envelope. Unlike uniform-bound criteria, the envelopes may
vary independently from coordinate to coordinate.

**Assumptions:** an arbitrary finite complex state and three finite
nonnegative sampling-weight families (lower, actual, upper), with the
actual weight lying between the two envelopes at every coordinate.
No normalization or strict positivity assumption is imposed. -/
theorem finiteWeightedSampleComplexPureKernel_trace_coordinatewise_bounds_eq_iff_saturation
    {N : ℕ} (ψ : Fin N → ℂ)
    (lower actual upper : FiniteNonnegativeWeights N)
    (hlower : ∀ i, lower.value i ≤ actual.value i)
    (hupper : ∀ i, actual.value i ≤ upper.value i) :
    (∑ i, lower.value i * Complex.normSq (ψ i) ≤
        ∑ i, actual.value i * Complex.normSq (ψ i) ∧
      ∑ i, actual.value i * Complex.normSq (ψ i) ≤
        ∑ i, upper.value i * Complex.normSq (ψ i)) ∧
    ((∑ i, actual.value i * Complex.normSq (ψ i) =
        ∑ i, lower.value i * Complex.normSq (ψ i)) ↔
      ∀ i, actual.value i = lower.value i ∨ ψ i = 0) ∧
    ((∑ i, actual.value i * Complex.normSq (ψ i) =
        ∑ i, upper.value i * Complex.normSq (ψ i)) ↔
      ∀ i, actual.value i = upper.value i ∨ ψ i = 0) := by
  have hlowgap :
      (∑ i, (actual.value i - lower.value i) *
          Complex.normSq (ψ i)) =
        (∑ i, actual.value i * Complex.normSq (ψ i)) -
          ∑ i, lower.value i * Complex.normSq (ψ i) := by
    calc
      _ = ∑ i, (actual.value i * Complex.normSq (ψ i) -
          lower.value i * Complex.normSq (ψ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  have hhighgap :
      (∑ i, (upper.value i - actual.value i) *
          Complex.normSq (ψ i)) =
        (∑ i, upper.value i * Complex.normSq (ψ i)) -
          ∑ i, actual.value i * Complex.normSq (ψ i) := by
    calc
      _ = ∑ i, (upper.value i * Complex.normSq (ψ i) -
          actual.value i * Complex.normSq (ψ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  have hlowzero :
      (∑ i, (actual.value i - lower.value i) *
          Complex.normSq (ψ i) = 0) ↔
        ∀ i, (actual.value i - lower.value i) *
          Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hlower i))
        (Complex.normSq_nonneg _)
  have hhighzero :
      (∑ i, (upper.value i - actual.value i) *
          Complex.normSq (ψ i) = 0) ↔
        ∀ i, (upper.value i - actual.value i) *
          Complex.normSq (ψ i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp
    · intro i hi
      exact mul_nonneg (sub_nonneg.mpr (hupper i))
        (Complex.normSq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hlower i)
        (Complex.normSq_nonneg _)
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hupper i)
        (Complex.normSq_nonneg _)
  · constructor
    · intro heq i
      have hzero : ∑ j, (actual.value j - lower.value j) *
          Complex.normSq (ψ j) = 0 := by
        rw [hlowgap, heq]
        ring
      have hi := hlowzero.mp hzero i
      rcases mul_eq_zero.mp hi with hweight | hstate
      · exact Or.inl (sub_eq_zero.mp hweight)
      · exact Or.inr (Complex.normSq_eq_zero.mp hstate)
    · intro hsat
      have hall : ∀ i, (actual.value i - lower.value i) *
          Complex.normSq (ψ i) = 0 := by
        intro i
        rcases hsat i with hweight | hstate
        · simp [hweight]
        · simp [hstate]
      have hzero := hlowzero.mpr hall
      rw [hlowgap] at hzero
      exact (sub_eq_zero.mp hzero)
  · constructor
    · intro heq i
      have hzero : ∑ j, (upper.value j - actual.value j) *
          Complex.normSq (ψ j) = 0 := by
        rw [hhighgap, heq]
        ring
      have hi := hhighzero.mp hzero i
      rcases mul_eq_zero.mp hi with hweight | hstate
      · exact Or.inl (sub_eq_zero.mp hweight).symm
      · exact Or.inr (Complex.normSq_eq_zero.mp hstate)
    · intro hsat
      have hall : ∀ i, (upper.value i - actual.value i) *
          Complex.normSq (ψ i) = 0 := by
        intro i
        rcases hsat i with hweight | hstate
        · simp [hweight]
        · simp [hstate]
      have hzero := hhighzero.mpr hall
      rw [hhighgap] at hzero
      have hdiff :
          (∑ i, upper.value i * Complex.normSq (ψ i)) -
            ∑ i, actual.value i * Complex.normSq (ψ i) = 0 := hzero
      exact (sub_eq_zero.mp hdiff).symm


/-- A coordinate-dependent unit phase acts on the finite pure kernel
by the corresponding endpoint phase difference, while leaving every
diagonal population unchanged. This is the finite local-gauge
covariance law for a rank-one Hermitian relation kernel.

**Assumptions:** a finite complex feature vector and a unit-modulus
complex phase assigned independently to every coordinate. No
nonvanishing assumption on the feature vector is required. -/
theorem finiteComplexPureKernel_localPhase_covariant_and_diagonal_invariant
    {N : ℕ} (ψ θ : Fin N → ℂ)
    (hθ : ∀ i, Complex.normSq (θ i) = 1) (i j : Fin N) :
    (finiteComplexPureKernel (fun k => θ k * ψ k) i j =
        star (θ i) * θ j * finiteComplexPureKernel ψ i j) ∧
      finiteComplexPureKernel (fun k => θ k * ψ k) i i =
        finiteComplexPureKernel ψ i i := by
  constructor
  · unfold finiteComplexPureKernel
    simp only [star_mul]
    ring
  · have hunit : star (θ i) * θ i = 1 := by
      calc
        star (θ i) * θ i =
            (Complex.normSq (θ i) : ℂ) :=
          Complex.normSq_eq_conj_mul_self.symm
        _ = 1 := by exact_mod_cast hθ i
    unfold finiteComplexPureKernel
    simp only [star_mul]
    linear_combination (star (ψ i) * ψ i) * hunit


/-- Finite diagonal sampling commutes with independent local phase
changes of a pure state: the sampled kernel transforms by the phase
difference at its two endpoints, while its sampled diagonal remains
unchanged.

**Assumptions:** a finite complex feature vector, a finite family of
nonnegative sampling weights, and an independently assigned
unit-modulus complex phase at every coordinate. No normalization,
nonvanishing, or strict positivity assumption is imposed. -/
theorem finiteWeightedSampleComplexPureKernel_localPhase_covariant_and_diagonal_invariant
    {N : ℕ} (ψ θ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N)
    (hθ : ∀ i, Complex.normSq (θ i) = 1) (i j : Fin N) :
    (finiteWeightedSampleKernel
        (finiteComplexPureKernel (fun k => θ k * ψ k)) w i j =
      star (θ i) * θ j *
        finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w i j) ∧
    finiteWeightedSampleKernel
        (finiteComplexPureKernel (fun k => θ k * ψ k)) w i i =
      finiteWeightedSampleKernel (finiteComplexPureKernel ψ) w i i := by
  constructor
  · unfold finiteWeightedSampleKernel finiteComplexPureKernel
    simp only [star_mul]
    ring
  · unfold finiteWeightedSampleKernel finiteComplexPureKernel
    simp only [star_mul]
    have hunit : star (θ i) * θ i = 1 := by
      calc
        star (θ i) * θ i =
            (Complex.normSq (θ i) : ℂ) :=
          Complex.normSq_eq_conj_mul_self.symm
        _ = 1 := by exact_mod_cast hθ i
    linear_combination
      ((Real.sqrt (w.value i) : ℂ) *
        (Real.sqrt (w.value i) : ℂ) *
        (star (ψ i) * ψ i)) * hunit



/-- The operator associated with a diagonally sampled pure kernel has
exactly the one-dimensional range generated by its sampled conjugate
feature whenever at least one occupied coordinate survives sampling.

**Assumptions:** a finite complex feature vector, nonnegative finite
sampling weights, and one coordinate whose sampling weight and feature
magnitude are both strictly positive. No normalization or positivity
condition on the other coordinates is required. -/
theorem finiteWeightedSampleComplexPureKernelOperator_range_eq_span_of_active_support
    {N : ℕ} (ψ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N)
    (hactive : ∃ i, 0 < w.value i ∧ ψ i ≠ 0) :
    Submodule.span ℂ
        (Set.range
          (finiteComplexPureKernelOperator
            (fun i => (Real.sqrt (w.value i) : ℂ) * ψ i))) =
      Submodule.span ℂ
        ({fun i => star ((Real.sqrt (w.value i) : ℂ) * ψ i)} :
          Set (Fin N → ℂ)) := by
  have hsampled :
      (fun i => (Real.sqrt (w.value i) : ℂ) * ψ i) ≠ 0 := by
    intro hzero
    obtain ⟨i, hiw, hψ⟩ := hactive
    have hcoord := congrFun hzero i
    simp only [Pi.zero_apply] at hcoord
    have hsqrt : (Real.sqrt (w.value i) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hiw))
    exact hψ ((mul_eq_zero.mp hcoord).resolve_left hsqrt)
  exact finiteComplexPureKernelOperator_range_eq_span_of_nonzero
    (fun i => (Real.sqrt (w.value i) : ℂ) * ψ i) hsampled



/-- A nonzero finite pure-kernel operator is idempotent exactly when
its defining feature has unit squared norm.

**Assumptions:** a finite complex feature vector that is not identically
zero. No coordinatewise nonvanishing or phase restriction is imposed.
The zero-feature exception is excluded because its zero operator is
idempotent without a normalization condition. -/
theorem finiteComplexPureKernelOperator_idempotent_iff_normalized_of_nonzero
    {N : ℕ} (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) :
    (∀ f, finiteComplexPureKernelOperator ψ
        (finiteComplexPureKernelOperator ψ f) =
          finiteComplexPureKernelOperator ψ f) ↔
      ∑ i, Complex.normSq (ψ i) = 1 := by
  constructor
  · intro hidem
    obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      apply hψ
      funext j
      exact hnot j
    let f : Fin N → ℂ := fun j =>
      if j = i then (ψ i)⁻¹ else 0
    have hpair : (∑ j, ψ j * f j) = 1 := by
      simp [f, hi]
    have hout :
        finiteComplexPureKernelOperator ψ f =
          (fun j => star (ψ j)) := by
      rw [finiteComplexPureKernelOperator_factorization, hpair]
      simp
    have hscale :
        (∑ j, Complex.normSq (ψ j) : ℝ) •
            (fun j => star (ψ j)) =
          (fun j => star (ψ j)) := by
      have hcomp :=
        finiteComplexPureKernelOperator_comp_self ψ f
      rw [hout] at hcomp
      have hfix := hidem f
      rw [hout] at hfix
      exact hcomp.symm.trans hfix
    have hcoord := congrFun hscale i
    have hscalar :
        ((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) *
            star (ψ i) = star (ψ i) := by
      simpa [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using hcoord
    have hprod :
        (((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) - 1) *
            star (ψ i) = 0 := by
      linear_combination hscalar
    rcases mul_eq_zero.mp hprod with hnorm | hcoordzero
    · exact_mod_cast sub_eq_zero.mp hnorm
    · exact False.elim ((star_ne_zero.mpr hi) hcoordzero)
  · intro hnorm f
    exact finiteComplexPureKernelOperator_idempotent_of_normalized
      ψ hnorm f

/-- Every nonzero eigenvalue of a finite pure-kernel operator with a
nonzero eigenvector equals the squared norm of its defining feature.

**Assumptions:** a finite complex feature vector, a nonzero input
eigenvector, and a nonzero complex eigenvalue satisfying the operator
eigenvector equation. No normalization or coordinatewise
nonvanishing assumption is imposed. -/
theorem finiteComplexPureKernelOperator_nonzero_eigenvalue_eq_normSq_sum
    {N : ℕ} (ψ f : Fin N → ℂ) (lam : ℂ)
    (hf : f ≠ 0) (hlam : lam ≠ 0)
    (heigen : finiteComplexPureKernelOperator ψ f = lam • f) :
    lam = ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) := by
  have hlinear :
      finiteComplexPureKernelOperator ψ (lam • f) =
        lam • finiteComplexPureKernelOperator ψ f := by
    rw [finiteComplexPureKernelOperator_factorization,
      finiteComplexPureKernelOperator_factorization]
    have hpair :
        (∑ j, ψ j * (lam * f j)) =
          lam * (∑ j, ψ j * f j) := by
      calc
        (∑ j, ψ j * (lam * f j)) =
            ∑ j, lam * (ψ j * f j) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ = lam * (∑ j, ψ j * f j) := by
              rw [Finset.mul_sum]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hpair]
    ring
  have hdouble :
      finiteComplexPureKernelOperator ψ
          (finiteComplexPureKernelOperator ψ f) =
        lam • finiteComplexPureKernelOperator ψ f := by
    calc
      finiteComplexPureKernelOperator ψ
          (finiteComplexPureKernelOperator ψ f) =
        finiteComplexPureKernelOperator ψ (lam • f) := by
          rw [heigen]
      _ = lam • finiteComplexPureKernelOperator ψ f := hlinear
  have hcomp := finiteComplexPureKernelOperator_comp_self ψ f
  have hvector :
      (∑ i, Complex.normSq (ψ i) : ℝ) • (lam • f) =
        lam • (lam • f) := by
    calc
      (∑ i, Complex.normSq (ψ i) : ℝ) • (lam • f) =
          (∑ i, Complex.normSq (ψ i) : ℝ) •
            finiteComplexPureKernelOperator ψ f := by
              rw [heigen]
      _ = finiteComplexPureKernelOperator ψ
            (finiteComplexPureKernelOperator ψ f) := hcomp.symm
      _ = lam • finiteComplexPureKernelOperator ψ f := hdouble
      _ = lam • (lam • f) := by rw [heigen]
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    apply hf
    funext j
    exact hnot j
  have hcoord := congrFun hvector i
  have hscalar :
      ((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) * (lam * f i) =
        lam * (lam * f i) := by
    simpa [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using hcoord
  have hprod :
      (((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) - lam) *
          (lam * f i) = 0 := by
    linear_combination hscalar
  rcases mul_eq_zero.mp hprod with hdiff | hfactor
  · exact (sub_eq_zero.mp hdiff).symm
  · exact False.elim (hlam ((mul_eq_zero.mp hfactor).resolve_right hi))


/-- Every eigenvector belonging to a nonzero eigenvalue of the finite
pure-kernel operator lies in the one-dimensional subspace generated
by the conjugate feature vector. Thus the nonzero spectral sector has
no directions outside the operator's rank-one range.

**Assumptions:** a finite complex feature vector, a nonzero complex
eigenvector, and a nonzero complex eigenvalue satisfying the
eigenvector equation. No normalization or coordinatewise
nonvanishing assumption is imposed. -/
theorem finiteComplexPureKernelOperator_nonzero_eigenvector_mem_range_line
    {N : ℕ} (ψ f : Fin N → ℂ) (lam : ℂ)
    (hf : f ≠ 0) (hlam : lam ≠ 0)
    (heigen : finiteComplexPureKernelOperator ψ f = lam • f) :
    f ∈ Submodule.span ℂ
      ({fun i => star (ψ i)} : Set (Fin N → ℂ)) := by
  have hmem :
      finiteComplexPureKernelOperator ψ f ∈
        Submodule.span ℂ
          ({fun i => star (ψ i)} : Set (Fin N → ℂ)) :=
    finiteComplexPureKernelOperator_mem_span ψ f
  have hscale :
      f = lam⁻¹ • finiteComplexPureKernelOperator ψ f := by
    calc
      f = 1 • f := by simp
      _ = (lam⁻¹ * lam) • f := by
        simp [inv_mul_cancel₀ hlam]
      _ = lam⁻¹ • (lam • f) := by
        rw [smul_smul]
      _ = lam⁻¹ • finiteComplexPureKernelOperator ψ f := by
        rw [← heigen]
  rw [hscale]
  exact Submodule.smul_mem _ _ hmem



/-- A finite rank-one pure-kernel operator has a nonzero eigenvalue
if and only if its defining feature is nonzero, and that eigenvalue
must equal the squared norm of the feature.

**Assumptions:** a finite complex feature vector and a nonzero complex
eigenvalue. The existence side quantifies over a nonzero eigenvector;
no normalization or coordinatewise nonvanishing assumption is
imposed. -/
theorem finiteComplexPureKernelOperator_nonzero_eigenvalue_exists_iff_feature_nonzero
    {N : ℕ} (ψ : Fin N → ℂ) (lam : ℂ) (hlam : lam ≠ 0) :
    (∃ f : Fin N → ℂ, f ≠ 0 ∧
      finiteComplexPureKernelOperator ψ f = lam • f) ↔
      ψ ≠ 0 ∧
        lam = ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) := by
  constructor
  · rintro ⟨f, hf, heigen⟩
    have hvalue :=
      finiteComplexPureKernelOperator_nonzero_eigenvalue_eq_normSq_sum
        ψ f lam hf hlam heigen
    refine ⟨?_, hvalue⟩
    intro hψzero
    subst ψ
    have hzero : finiteComplexPureKernelOperator (0 : Fin N → ℂ) f = 0 := by
      funext i
      simp [finiteComplexPureKernelOperator, finiteComplexPureKernel]
    rw [hzero] at heigen
    exact hf ((smul_eq_zero.mp heigen.symm).resolve_left hlam)
  · rintro ⟨hψ, hvalue⟩
    refine ⟨(fun i => star (ψ i)), ?_, ?_⟩
    · intro hzero
      apply hψ
      funext i
      have hi := congrFun hzero i
      simpa using congrArg star hi
    · rw [finiteComplexPureKernelOperator_factorization]
      have hpair :
          (∑ j, ψ j * star (ψ j)) =
            ((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) := by
        calc
          (∑ j, ψ j * star (ψ j)) =
              ∑ j, (Complex.normSq (ψ j) : ℂ) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [complexMulStar_eq_normSq]
          _ = ((∑ j, Complex.normSq (ψ j) : ℝ) : ℂ) := by
                exact (Complex.ofReal_sum Finset.univ
                  (fun j : Fin N => Complex.normSq (ψ j))).symm
      rw [hpair, hvalue]


/-- The trace of the product of two finite pure-kernel operators is
the squared magnitude of the overlap of their feature vectors. Its
vanishing is therefore equivalent to orthogonality of the two finite
features.

**Assumptions:** arbitrary finite complex feature vectors. No
normalization, nonzero, or coordinatewise support assumptions are
imposed. -/
theorem finiteComplexPureKernelOperator_compose_trace_eq_overlap_normSq_iff_orthogonal
    {N : ℕ} (ψ φ : Fin N → ℂ) :
    ((∑ i, ∑ j,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j i) =
        (Complex.normSq (∑ i, star (ψ i) * φ i) : ℂ)) ∧
      ((∑ i, ∑ j,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j i) = 0 ↔
        ∑ i, star (ψ i) * φ i = 0) := by
  have htrace :=
    finiteComplexPureKernelOperator_compose_trace_cross_factorization
      ψ φ
  have hoverlap :
      (∑ j, ψ j * star (φ j)) =
        star (∑ i, star (ψ i) * φ i) := by
    simp only [star_sum, star_mul, star_star, mul_comm]
  constructor
  · rw [htrace, hoverlap]
    exact complexMulStar_eq_normSq _
  · rw [htrace, hoverlap, complexMulStar_eq_normSq]
    simp [Complex.normSq_eq_zero]


/-- The finite trace of a cyclic product of three pure-kernel
operators factors into the three oriented pairings of their feature
vectors. This is the finite cyclic three-state overlap invariant,
retaining its complex phase rather than only its magnitude.

**Assumptions:** arbitrary finite complex feature vectors. No
normalization, nonzero, or coordinatewise support assumptions are
imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel ψ i j *
        finiteComplexPureKernel φ j k *
        finiteComplexPureKernel χ k i) =
      (∑ i, star (ψ i) * χ i) *
        (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * star (χ k)) := by
  calc
    (∑ i, ∑ j, ∑ k,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j k *
          finiteComplexPureKernel χ k i) =
      ∑ i, ∑ j,
        ((star (ψ i) * χ i) * (ψ j * star (φ j))) *
          (∑ k, φ k * star (χ k)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            simp only [finiteComplexPureKernel]
            calc
              (∑ k,
                  (star (ψ i) * ψ j) *
                    (star (φ j) * φ k) *
                    (star (χ k) * χ i)) =
                ∑ k,
                  ((star (ψ i) * χ i) *
                    (ψ j * star (φ j))) *
                    (φ k * star (χ k)) := by
                      apply Finset.sum_congr rfl
                      intro k hk
                      ring
              _ = ((star (ψ i) * χ i) *
                    (ψ j * star (φ j))) *
                    (∑ k, φ k * star (χ k)) := by
                      rw [← Finset.mul_sum]
    _ = ∑ i,
        ((star (ψ i) * χ i) *
          (∑ k, φ k * star (χ k))) *
          (∑ j, ψ j * star (φ j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            calc
              (∑ j,
                  ((star (ψ i) * χ i) *
                    (ψ j * star (φ j))) *
                    (∑ k, φ k * star (χ k))) =
                ∑ j,
                  (((star (ψ i) * χ i) *
                    (∑ k, φ k * star (χ k))) *
                    (ψ j * star (φ j))) := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
              _ = ((star (ψ i) * χ i) *
                    (∑ k, φ k * star (χ k))) *
                    (∑ j, ψ j * star (φ j)) := by
                      rw [← Finset.mul_sum]
    _ = (∑ i, star (ψ i) * χ i) *
        ((∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * star (χ k))) := by
            calc
              (∑ i,
                  ((star (ψ i) * χ i) *
                    (∑ k, φ k * star (χ k))) *
                    (∑ j, ψ j * star (φ j))) =
                ∑ i,
                  (star (ψ i) * χ i) *
                    ((∑ j, ψ j * star (φ j)) *
                      (∑ k, φ k * star (χ k))) := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        ring
              _ = (∑ i, star (ψ i) * χ i) *
                    ((∑ j, ψ j * star (φ j)) *
                      (∑ k, φ k * star (χ k))) := by
                        rw [← Finset.sum_mul]
    _ = (∑ i, star (ψ i) * χ i) *
        (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * star (χ k)) := by ring


/-- The finite trace of a product of three pure-kernel operators is
invariant under cyclic permutation of the three factors. This gives
the finite cyclic trace law independently of the explicit overlap
factorization.

**Assumptions:** three arbitrary finite complex feature vectors.
No normalization, nonvanishing, or support assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_cyclic_permutation_invariant
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel ψ i j *
        finiteComplexPureKernel φ j k *
        finiteComplexPureKernel χ k i) =
      (∑ i, ∑ j, ∑ k,
        finiteComplexPureKernel φ i j *
          finiteComplexPureKernel χ j k *
          finiteComplexPureKernel ψ k i) := by
  rw [finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization,
    finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]
  have hfirst :
      (∑ i, star (ψ i) * χ i) =
        ∑ i, χ i * star (ψ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsecond :
      (∑ i, ψ i * star (φ i)) =
        ∑ i, star (φ i) * ψ i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfirst, hsecond]
  ring


/-- The cyclic triple trace of three finite pure-kernel operators
vanishes exactly when at least one of the three oriented feature
overlaps vanishes.

**Assumptions:** arbitrary finite complex feature vectors. No
normalization, nonzero, or coordinatewise support assumptions are
imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_eq_zero_iff_one_overlap_zero
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel ψ i j *
        finiteComplexPureKernel φ j k *
        finiteComplexPureKernel χ k i) = 0 ↔
      (∑ i, star (ψ i) * χ i = 0) ∨
      (∑ j, ψ j * star (φ j) = 0) ∨
      (∑ k, φ k * star (χ k) = 0) := by
  rw [finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]
  constructor
  · intro h
    have hprod :
        ((∑ i, star (ψ i) * χ i) *
          (∑ j, ψ j * star (φ j))) *
            (∑ k, φ k * star (χ k)) = 0 := by
      simpa [mul_assoc] using h
    rcases mul_eq_zero.mp hprod with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  · rintro (ha | hb | hc)
    · rw [ha, zero_mul, zero_mul]
    · rw [hb, mul_zero, zero_mul]
    · rw [hc, mul_zero]


/-- The cyclic triple trace of three finite pure-kernel operators
scales by the product of the squared magnitudes when their feature
vectors are independently rescaled. In particular, independent
unit-modulus phases leave the cyclic trace invariant.

**Assumptions:** arbitrary finite complex feature vectors and three
arbitrary complex scaling factors. No normalization or nonvanishing
assumptions are imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_independent_scalar_covariant
    {N : ℕ} (ψ φ χ : Fin N → ℂ) (a b c : ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel (fun t => a * ψ t) i j *
        finiteComplexPureKernel (fun t => b * φ t) j k *
        finiteComplexPureKernel (fun t => c * χ t) k i) =
      (Complex.normSq a : ℂ) *
        (Complex.normSq b : ℂ) *
          (Complex.normSq c : ℂ) *
            (∑ i, ∑ j, ∑ k,
              finiteComplexPureKernel ψ i j *
                finiteComplexPureKernel φ j k *
                finiteComplexPureKernel χ k i) := by
  have hfirst :
      (∑ i, star (a * ψ i) * (c * χ i)) =
        (star a * c) * (∑ i, star (ψ i) * χ i) := by
    calc
      (∑ i, star (a * ψ i) * (c * χ i)) =
          ∑ i, (star a * c) * (star (ψ i) * χ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [star_mul]
            ring
      _ = (star a * c) * (∑ i, star (ψ i) * χ i) := by
            rw [Finset.mul_sum]
  have hsecond :
      (∑ i, (a * ψ i) * star (b * φ i)) =
        (a * star b) * (∑ i, ψ i * star (φ i)) := by
    calc
      (∑ i, (a * ψ i) * star (b * φ i)) =
          ∑ i, (a * star b) * (ψ i * star (φ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [star_mul]
            ring
      _ = (a * star b) * (∑ i, ψ i * star (φ i)) := by
            rw [Finset.mul_sum]
  have hthird :
      (∑ i, (b * φ i) * star (c * χ i)) =
        (b * star c) * (∑ i, φ i * star (χ i)) := by
    calc
      (∑ i, (b * φ i) * star (c * χ i)) =
          ∑ i, (b * star c) * (φ i * star (χ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [star_mul]
            ring
      _ = (b * star c) * (∑ i, φ i * star (χ i)) := by
            rw [Finset.mul_sum]
  rw [finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]
  rw [hfirst, hsecond, hthird]
  calc
    (star a * c * (∑ i, star (ψ i) * χ i)) *
        (a * star b * (∑ j, ψ j * star (φ j))) *
        (b * star c * (∑ k, φ k * star (χ k))) =
      ((star a * a) * (star b * b) * (star c * c)) *
        ((∑ i, star (ψ i) * χ i) *
          (∑ j, ψ j * star (φ j)) *
          (∑ k, φ k * star (χ k))) := by ring
    _ = (Complex.normSq a : ℂ) *
          (Complex.normSq b : ℂ) *
          (Complex.normSq c : ℂ) *
          ((∑ i, star (ψ i) * χ i) *
            (∑ j, ψ j * star (φ j)) *
            (∑ k, φ k * star (χ k)) ) := by
          rw [complexStarMul_eq_normSq a,
            complexStarMul_eq_normSq b,
            complexStarMul_eq_normSq c]
    _ = (Complex.normSq a : ℂ) *
          (Complex.normSq b : ℂ) *
          (Complex.normSq c : ℂ) *
          (∑ i, ∑ j, ∑ k,
            finiteComplexPureKernel ψ i j *
              finiteComplexPureKernel φ j k *
              finiteComplexPureKernel χ k i) := by
          rw [← finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]


/-- Reversing the orientation of a finite three-feature pure-kernel
cycle conjugates its cyclic trace. Thus the real part is unchanged
and the imaginary part changes sign under reversal.

**Assumptions:** three arbitrary finite complex feature vectors.
No normalization, nonvanishing, or linear-independence assumption
is imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_reverse_eq_star
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel χ i j *
        finiteComplexPureKernel φ j k *
        finiteComplexPureKernel ψ k i) =
      star (∑ i, ∑ j, ∑ k,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j k *
          finiteComplexPureKernel χ k i) := by
  rw [finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization,
    finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]
  have hfirst :
      (∑ i, star (χ i) * ψ i) =
        star (∑ i, star (ψ i) * χ i) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [star_mul, star_star]
  have hsecond :
      (∑ i, χ i * star (φ i)) =
        star (∑ i, φ i * star (χ i)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [star_mul, star_star]
  have hthird :
      (∑ i, φ i * star (ψ i)) =
        star (∑ i, ψ i * star (φ i)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [star_mul, star_star]
  rw [hfirst, hsecond, hthird, star_mul, star_mul]
  ring


/-- Swapping the first two finite pure-kernel operators conjugates
their cyclic triple trace. This is the adjacent-transposition form of
the orientation reversal law.

**Assumptions:** three arbitrary finite complex feature vectors.
No normalization, nonvanishing, or coordinatewise support
assumption is imposed. -/
theorem finiteComplexPureKernelOperator_triple_compose_trace_adjacent_swap_eq_star
    {N : ℕ} (ψ φ χ : Fin N → ℂ) :
    (∑ i, ∑ j, ∑ k,
      finiteComplexPureKernel φ i j *
        finiteComplexPureKernel ψ j k *
        finiteComplexPureKernel χ k i) =
      star (∑ i, ∑ j, ∑ k,
        finiteComplexPureKernel ψ i j *
          finiteComplexPureKernel φ j k *
          finiteComplexPureKernel χ k i) := by
  have hpair (u v : Fin N → ℂ) :
      (∑ i, u i * star (v i)) =
        star (∑ i, star (u i) * v i) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [star_mul, star_star]
    ring
  have hfirst :
      (∑ i, star (φ i) * χ i) =
        star (∑ i, φ i * star (χ i)) := by
    simpa [mul_comm] using hpair χ φ
  have hsecond :
      (∑ i, φ i * star (ψ i)) =
        star (∑ i, ψ i * star (φ i)) := by
    simpa [mul_comm] using hpair φ ψ
  have hthird :
      (∑ i, ψ i * star (χ i)) =
        star (∑ i, star (ψ i) * χ i) := by
    exact hpair ψ χ
  rw [finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization,
    finiteComplexPureKernelOperator_triple_compose_trace_cyclic_factorization]
  rw [hfirst, hsecond, hthird, star_mul, star_mul]
  ring

end CRPCRD.Omnidirectional
