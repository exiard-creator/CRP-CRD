import Mathlib

open scoped Matrix ComplexOrder

/-!
# Finite arbitrary-branch decoherence by apparatus overlaps

Finite-dimensional, arbitrary-finite-branch formulation of the
premeasurement calculation in Proposition 8.21. The system and
apparatus are indexed by finite types. The reduced matrix entries are
the explicit finite partial-trace sums over apparatus coordinates.
This is a finite pure-branch model, not an infinite-dimensional
trace-class theorem.
-/

namespace CRPCRD

/-- Amplitude of branch k and apparatus coordinate x after
premeasurement correlation. -/
def finiteMultiBranchCorrelatedAmplitude
    {K E : Type*} (c : K → ℂ) (A : K → E → ℂ)
    (k : K) (x : E) : ℂ :=
  c k * A k x

/-- Apparatus overlap with the orientation appearing in the
(k,l) reduced-system matrix entry. -/
noncomputable def finiteMultiBranchApparatusOverlap
    {K E : Type*} [Fintype E]
    (A : K → E → ℂ) (k l : K) : ℂ :=
  ∑ x, A k x * star (A l x)

/-- The (k,l) matrix entry after the finite partial trace over the
apparatus coordinates. -/
noncomputable def finiteMultiBranchReducedEntry
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k l : K) : ℂ :=
  ∑ x, finiteMultiBranchCorrelatedAmplitude c A k x *
    star (finiteMultiBranchCorrelatedAmplitude c A l x)

/-- The finite partial-trace entry factors into branch coherence and
the apparatus-record overlap. -/
theorem finiteMultiBranchReducedEntry_factor
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k l : K) :
    finiteMultiBranchReducedEntry c A k l =
      c k * star (c l) *
        finiteMultiBranchApparatusOverlap A k l := by
  simp only [finiteMultiBranchReducedEntry,
    finiteMultiBranchCorrelatedAmplitude,
    finiteMultiBranchApparatusOverlap]
  calc
    (∑ x, (c k * A k x) * star (c l * A l x)) =
        ∑ x, (c k * star (c l)) * (A k x * star (A l x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [star_mul]
          ring
    _ = c k * star (c l) * (∑ x, A k x * star (A l x)) := by
          rw [← Finset.mul_sum]

/-- Orthogonal apparatus records eliminate the corresponding
off-diagonal reduced coherence, for any finite number of branches. -/
theorem finiteMultiBranchReducedEntry_eq_zero_of_orthogonal
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k l : K)
    (horth : finiteMultiBranchApparatusOverlap A k l = 0) :
    finiteMultiBranchReducedEntry c A k l = 0 := by
  rw [finiteMultiBranchReducedEntry_factor, horth]
  ring


/-- The finite apparatus-overlap kernel is positive semidefinite.
It is a Gram matrix: its feature coordinate at x and branch k is
the conjugate of the apparatus amplitude A k x. -/
theorem finiteMultiBranchApparatusOverlap_posSemidef
    {K E : Type*} [Fintype K] [DecidableEq K] [Fintype E]
    (A : K → E → ℂ) :
    Matrix.PosSemidef
      (fun k l => finiteMultiBranchApparatusOverlap A k l) := by
  classical
  let C : Matrix E K ℂ := fun x k => star (A k x)
  have hC : Matrix.PosSemidef (C.conjTranspose * C) :=
    Matrix.posSemidef_conjTranspose_mul_self C
  have hEq :
      (fun k l => finiteMultiBranchApparatusOverlap A k l) =
        C.conjTranspose * C := by
    ext k l
    simp [finiteMultiBranchApparatusOverlap, C, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [hEq]
  exact hC

/-- The finite reduced branch kernel is positive semidefinite.
It is the Gram matrix of the correlated branch-amplitude coordinate
vectors, so positivity follows directly from the finite partial-trace
construction. -/
theorem finiteMultiBranchReducedKernel_posSemidef
    {K E : Type*} [Fintype K] [DecidableEq K] [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) :
    Matrix.PosSemidef
      (fun k l => finiteMultiBranchReducedEntry c A k l) := by
  classical
  let C : Matrix E K ℂ :=
    fun x k => star (finiteMultiBranchCorrelatedAmplitude c A k x)
  have hC : Matrix.PosSemidef (C.conjTranspose * C) :=
    Matrix.posSemidef_conjTranspose_mul_self C
  have hEq :
      (fun k l => finiteMultiBranchReducedEntry c A k l) =
        C.conjTranspose * C := by
    ext k l
    simp [finiteMultiBranchReducedEntry,
      finiteMultiBranchCorrelatedAmplitude, C, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [hEq]
  exact hC

/-- The finite apparatus-overlap kernel is Hermitian: exchanging the
two branch labels conjugates the overlap. -/
theorem finiteMultiBranchApparatusOverlap_conj_symm
    {K E : Type*} [Fintype E]
    (A : K → E → ℂ) (k l : K) :
    finiteMultiBranchApparatusOverlap A l k =
      star (finiteMultiBranchApparatusOverlap A k l) := by
  simp [finiteMultiBranchApparatusOverlap, star_sum, star_mul,
    mul_comm]

/-- The finite reduced branch matrix is Hermitian. This follows
directly from conjugate symmetry of the apparatus overlap and the
branch-amplitude factors. -/
theorem finiteMultiBranchReducedEntry_conj_symm
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k l : K) :
    finiteMultiBranchReducedEntry c A l k =
      star (finiteMultiBranchReducedEntry c A k l) := by
  simp [finiteMultiBranchReducedEntry,
    finiteMultiBranchCorrelatedAmplitude, star_sum, star_mul,
    mul_comm]



/-- Exact finite decoherence criterion for two populated branches:
their reduced off-diagonal entry vanishes exactly when the apparatus
records are orthogonal. The nonzero branch-amplitude assumptions are
necessary, since an empty branch has no coherence regardless of the
apparatus overlap. -/
theorem finiteMultiBranchReducedEntry_eq_zero_iff_overlap_eq_zero
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k l : K)
    (hck : c k ≠ 0) (hcl : c l ≠ 0) :
    finiteMultiBranchReducedEntry c A k l = 0 ↔
      finiteMultiBranchApparatusOverlap A k l = 0 := by
  rw [finiteMultiBranchReducedEntry_factor]
  constructor
  · intro h
    have hcoef : c k * star (c l) ≠ 0 :=
      mul_ne_zero hck (star_ne_zero.mpr hcl)
    exact (mul_eq_zero.mp h).resolve_left hcoef
  · intro h
    rw [h]
    ring


/-- Simultaneous finite-branch decoherence criterion: every
off-diagonal reduced entry vanishes exactly when all apparatus
records belonging to populated, distinct branches are pairwise
orthogonal. Branches with zero amplitude impose no orthogonality
condition. -/
theorem finiteMultiBranch_all_offDiagonal_zero_iff_populated_records_pairwise_orthogonal
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) :
    (∀ k l, k ≠ l →
      finiteMultiBranchReducedEntry c A k l = 0) ↔
    (∀ k l, k ≠ l → c k ≠ 0 → c l ≠ 0 →
      finiteMultiBranchApparatusOverlap A k l = 0) := by
  constructor
  · intro h k l hkl hck hcl
    exact
      (finiteMultiBranchReducedEntry_eq_zero_iff_overlap_eq_zero
        c A k l hck hcl).mp (h k l hkl)
  · intro h k l hkl
    by_cases hck : c k = 0
    · rw [finiteMultiBranchReducedEntry_factor, hck]
      simp
    · by_cases hcl : c l = 0
      · rw [finiteMultiBranchReducedEntry_factor, hcl]
        simp
      · exact
          (finiteMultiBranchReducedEntry_eq_zero_iff_overlap_eq_zero
            c A k l hck hcl).mpr (h k l hkl hck hcl)


/--
The diagonal entry of the reduced branch kernel is the branch
amplitude population multiplied by the squared norm of that
branch's apparatus record. This identity does not assume normalized
apparatus vectors, so it also quantifies trace loss or gain when the
apparatus records are not normalized.
-/
theorem finiteMultiBranchReducedEntry_diagonal_eq_amplitudeNormSq_mul_apparatusNormSq
    {K E : Type*} [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) (k : K) :
    finiteMultiBranchReducedEntry c A k k =
      (Complex.normSq (c k) : ℂ) *
        ∑ x, (Complex.normSq (A k x) : ℂ) := by
  rw [finiteMultiBranchReducedEntry_factor]
  simp only [finiteMultiBranchApparatusOverlap,
    Complex.normSq_eq_conj_mul_self, RCLike.star_def]
  calc
    c k * star (c k) * (∑ x, A k x * star (A k x)) =
        (star (c k) * c k) *
          (∑ x, star (A k x) * A k x) := by
            congr 1
            · ring
            · apply Finset.sum_congr rfl
              intro x hx
              ring


/--
The trace of the finite reduced branch kernel is the total
amplitude-weighted apparatus norm. In particular, normalization of
the reduced state is equivalent to the corresponding total weighted
apparatus norm being one; no branchwise normalization is assumed.
-/
theorem finiteMultiBranchReducedKernel_trace_eq_totalAmplitudeWeightedApparatusNormSq
    {K E : Type*} [Fintype K] [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) :
    Matrix.trace (fun k l => finiteMultiBranchReducedEntry c A k l) =
      ∑ k, (Complex.normSq (c k) : ℂ) *
        ∑ x, (Complex.normSq (A k x) : ℂ) := by
  classical
  simp [Matrix.trace,
    finiteMultiBranchReducedEntry_diagonal_eq_amplitudeNormSq_mul_apparatusNormSq]


/-- Trace preservation for a finite branch decomposition with normalized
apparatus records. If every branch record has squared norm one, then
tracing out the apparatus leaves the total branch-amplitude population
unchanged. No normalization of the branch amplitudes themselves is
assumed.

**Assumptions:** finite branch and apparatus coordinate types, arbitrary
complex branch amplitudes and apparatus records, and unit squared norm
for each apparatus record. -/
theorem finiteMultiBranchReducedKernel_trace_eq_branchAmplitudeNormSq_sum_of_normalized_records
    {K E : Type*} [Fintype K] [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ)
    (hA : ∀ k, ∑ x, (Complex.normSq (A k x) : ℂ) = 1) :
    Matrix.trace (fun k l => finiteMultiBranchReducedEntry c A k l) =
      ∑ k, (Complex.normSq (c k) : ℂ) := by
  rw [finiteMultiBranchReducedKernel_trace_eq_totalAmplitudeWeightedApparatusNormSq]
  calc
    (∑ k, (Complex.normSq (c k) : ℂ) *
        ∑ x, (Complex.normSq (A k x) : ℂ)) =
      ∑ k, (Complex.normSq (c k) : ℂ) * 1 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hA k]
    _ = ∑ k, (Complex.normSq (c k) : ℂ) := by simp


/-- The deviation of the finite reduced-kernel trace from the total
branch population is exactly the branch-amplitude-weighted sum of
apparatus-record norm defects. This separates trace loss and trace
gain branch by branch, without assuming normalized records.

**Assumptions:** finite branch and apparatus coordinate types,
arbitrary complex branch amplitudes, and arbitrary apparatus records.
No normalization or positivity assumption is required. -/
theorem finiteMultiBranchReducedKernel_trace_defect_eq_weighted_apparatus_norm_defect
    {K E : Type*} [Fintype K] [Fintype E]
    (c : K → ℂ) (A : K → E → ℂ) :
    Matrix.trace (fun k l => finiteMultiBranchReducedEntry c A k l) -
        ∑ k, (Complex.normSq (c k) : ℂ) =
      ∑ k, (Complex.normSq (c k) : ℂ) *
        ((∑ x, (Complex.normSq (A k x) : ℂ)) - 1) := by
  rw [finiteMultiBranchReducedKernel_trace_eq_totalAmplitudeWeightedApparatusNormSq]
  calc
    (∑ k, (Complex.normSq (c k) : ℂ) *
        ∑ x, (Complex.normSq (A k x) : ℂ)) -
        ∑ k, (Complex.normSq (c k) : ℂ) =
      ∑ k, ((Complex.normSq (c k) : ℂ) *
        (∑ x, (Complex.normSq (A k x) : ℂ)) -
        (Complex.normSq (c k) : ℂ)) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ k, (Complex.normSq (c k) : ℂ) *
        ((∑ x, (Complex.normSq (A k x) : ℂ)) - 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring


/-- Universal trace preservation characterizes branchwise normalization
of the apparatus records. Unlike a trace identity for one fixed
amplitude profile, requiring preservation for every complex branch
amplitude forces each individual record to have unit squared norm.

**Assumptions:** finite branch and apparatus coordinate types and
arbitrary complex apparatus records. The equivalence quantifies over
all complex branch-amplitude profiles; no prior normalization is
assumed. -/
theorem finiteMultiBranchReducedKernel_trace_preserved_for_all_amplitudes_iff_normalized_records
    {K E : Type*} [Fintype K] [Fintype E]
    (A : K → E → ℂ) :
    (∀ c : K → ℂ,
      Matrix.trace (fun k l => finiteMultiBranchReducedEntry c A k l) =
        ∑ k, (Complex.normSq (c k) : ℂ)) ↔
      ∀ k, ∑ x, (Complex.normSq (A k x) : ℂ) = 1 := by
  constructor
  · intro hTrace k
    classical
    let e : K → ℂ := fun j => if j = k then 1 else 0
    have hDefect :=
      finiteMultiBranchReducedKernel_trace_defect_eq_weighted_apparatus_norm_defect
        e A
    have hZero :
        Matrix.trace (fun i j =>
          finiteMultiBranchReducedEntry e A i j) -
          ∑ i, (Complex.normSq (e i) : ℂ) = 0 := by
      rw [hTrace e]
      simp
    rw [hZero] at hDefect
    have hsum :
        (∑ j, (Complex.normSq (e j) : ℂ) *
          ((∑ x, (Complex.normSq (A j x) : ℂ)) - 1)) =
          (∑ x, (Complex.normSq (A k x) : ℂ)) - 1 := by
      refine Eq.trans (Finset.sum_eq_single (s := Finset.univ)
        (f := fun j => (Complex.normSq (e j) : ℂ) *
          ((∑ x, (Complex.normSq (A j x) : ℂ)) - 1)) k ?_ ?_) ?_
      · intro j _ hjk
        simp [e, hjk]
      · simp
      · simp [e]
    rw [hsum] at hDefect
    exact sub_eq_zero.mp hDefect.symm
  · intro hA c
    exact finiteMultiBranchReducedKernel_trace_eq_branchAmplitudeNormSq_sum_of_normalized_records
      c A hA


end CRPCRD
