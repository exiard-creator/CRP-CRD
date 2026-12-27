import Mathlib
import CRPCRD.FiniteProductPointerCoupling
import CRPCRD.FiniteNondegeneratePointerEigenvector
import CRPCRD.FiniteGeneralMixedInstrument

/-!
# Finite rank-one pointer classification and mixed spectrum-broadcast records

Finite-dimensional extensions of Proposition 8.23 and the operational
content of Theorem 8.28 / Proposition 8.29.

The pointer result classifies a rank-one projector represented by a
normalized vector through its support: the commutant condition forces
at most one nonzero coordinate, hence its ray is a coordinate
eigenvector ray of the nondegenerate diagonal observable.

The controlled-evolution declaration records the finite conditional
environment propagators and their block-diagonal controlled action.
It is a finite matrix formulation of (70)-(71); no analytic
infinite-dimensional functional calculus is claimed.

For spectrum broadcasting, each branch carries an arbitrary finite
density matrix on each fragment, together with orthogonal support
projectors. Theorems prove perfect local discrimination and
nonselective nondisturbance branch by branch. The global finite
pointer × fragment matrix is also proved positive from the local
density matrices and nonnegative branch weights, and trace-one is
derived separately. This is a finite-dimensional matrix construction,
not a general infinite-dimensional spectrum-broadcast theorem.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι ε : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ε] [DecidableEq ε]

/-- A rank-one pointer matrix presented by its generating vector. -/
def finiteProductPointerRankOneMatrix (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- Under the nonzero product-coupling commutant condition, every
off-diagonal entry of a rank-one pointer matrix vanishes. -/
theorem finiteProductPointer_rankOne_offDiagonal_zero
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (v : ι → ℂ)
    (hcomm : ∀ i j x y,
      finiteProductPointerCommutatorEntry D g
        (finiteProductPointerRankOneMatrix v) i j x y = 0) :
    ∀ i j, i ≠ j → v i * star (v j) = 0 := by
  have hdiag :=
    (finiteProductPointer_commutator_iff_diagonal D g hg
      (finiteProductPointerRankOneMatrix v)).mp hcomm
  intro i j hij
  have h := hdiag i j hij
  simpa [finiteProductPointerRankOneMatrix, Matrix.vecMulVec] using h

/-- A rank-one pointer vector satisfying the product-coupling
commutant condition cannot have two distinct nonzero coordinates. -/
theorem finiteProductPointer_rankOne_support_subsingleton
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (v : ι → ℂ)
    (hcomm : ∀ i j x y,
      finiteProductPointerCommutatorEntry D g
        (finiteProductPointerRankOneMatrix v) i j x y = 0) :
    ∀ i j, i ≠ j → v i ≠ 0 → v j = 0 := by
  intro i j hij hvi
  have hzero :=
    finiteProductPointer_rankOne_offDiagonal_zero D g hg v hcomm i j hij
  rcases mul_eq_zero.mp hzero with hleft | hright
  · exact (hvi hleft).elim
  · exact (star_eq_zero.mp hright)

/-- A normalized rank-one pointer vector has exactly one nonzero
coordinate. Combined with the preceding support theorem, its ray is
one of the eigenvector rays of the nondegenerate diagonal observable. -/
theorem finiteProductPointer_rankOne_exists_unique_coordinate
    [Nonempty ι]
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (v : ι → ℂ)
    (hnorm : ∑ i, Complex.normSq (v i) = 1)
    (hcomm : ∀ i j x y,
      finiteProductPointerCommutatorEntry D g
        (finiteProductPointerRankOneMatrix v) i j x y = 0) :
    ∃ i, v i ≠ 0 ∧ ∀ j, j ≠ i → v j = 0 := by
  have hnonzero : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    have : ∑ i, Complex.normSq (v i) = 0 := by
      simp [h]
    linarith
  obtain ⟨i, hi⟩ := hnonzero
  refine ⟨i, hi, ?_⟩
  intro j hji
  exact finiteProductPointer_rankOne_support_subsingleton
    D g hg v hcomm i j hji.symm hi

/-- In the eigenbasis of the finite nondegenerate diagonal observable,
the spectral projector for coordinate k is the corresponding diagonal
matrix unit. -/
def finiteProductPointerSpectralProjector
    (D : FiniteProductPointerCoupling ι ε) (k : ι) :
    Matrix ι ι ℂ :=
  Matrix.stdBasisMatrix k k (1 : ℂ)

/-- A normalized rank-one pointer satisfying the product-coupling
commutant condition is exactly one of the coordinate spectral
projectors of the nondegenerate diagonal observable.

The hypotheses are the finite-coordinate form of the assumptions used
here: distinct real eigenvalues, a nonzero environment matrix entry,
nonzero coupling, and a normalized rank-one vector. -/
theorem finiteProductPointer_rankOne_eq_spectralProjector
    [Nonempty ι]
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (v : ι → ℂ)
    (hnorm : ∑ i, Complex.normSq (v i) = 1)
    (hcomm : ∀ i j x y,
      finiteProductPointerCommutatorEntry D g
        (finiteProductPointerRankOneMatrix v) i j x y = 0) :
    ∃ k, finiteProductPointerRankOneMatrix v =
      finiteProductPointerSpectralProjector D k := by
  obtain ⟨k, hk, hzero⟩ :=
    finiteProductPointer_rankOne_exists_unique_coordinate
      D g hg v hnorm hcomm
  have hsum :
      (∑ i, Complex.normSq (v i)) = Complex.normSq (v k) := by
    calc
      (∑ i, Complex.normSq (v i)) =
          ∑ i, if i = k then Complex.normSq (v k) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hik : i = k
            · simp [hik]
            · simp [hik, hzero i hik]
      _ = Complex.normSq (v k) := by simp
  have hnormK : Complex.normSq (v k) = 1 := by
    rw [← hsum]
    exact hnorm
  have hdiag : v k * star (v k) = 1 := by
    calc
      v k * star (v k) = star (v k) * v k := mul_comm _ _
      _ = (Complex.normSq (v k) : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
      _ = 1 := by exact_mod_cast hnormK
  refine ⟨k, ?_⟩
  ext i j
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j
      simp only [finiteProductPointerRankOneMatrix,
        finiteProductPointerSpectralProjector, Matrix.vecMulVec_apply,
        Matrix.stdBasisMatrix]
      simp only [Matrix.of_apply]
      simp only [and_self, if_true]
      exact hdiag
    · have hvj : v j = 0 := hzero j hjk
      simp only [finiteProductPointerRankOneMatrix,
        finiteProductPointerSpectralProjector, Matrix.vecMulVec_apply,
        Matrix.stdBasisMatrix]
      simp only [Matrix.of_apply]
      simp [Ne.symm hjk, hvj]
  · have hvi : v i = 0 := hzero i hik
    simp only [finiteProductPointerRankOneMatrix,
      finiteProductPointerSpectralProjector, Matrix.vecMulVec_apply,
      Matrix.stdBasisMatrix]
    simp only [Matrix.of_apply]
    simp [Ne.symm hik, hvi]

/-- Finite controlled evolution data for a nondegenerate diagonal
observable A and a finite self-adjoint environment coupling B. -/
structure FiniteControlledPointerEvolution where
  coupling : ℝ
  coupling_ne_zero : coupling ≠ 0
  hbar : ℝ
  hbar_ne_zero : hbar ≠ 0
  eigenvalue : ι → ℝ
  eigenvalue_injective : Function.Injective eigenvalue
  environment : Matrix ε ε ℂ
  environment_hermitian : environmentᴴ = environment
  conditional : ι → Matrix ε ε ℂ
  conditional_formula : ∀ i,
    conditional i =
      NormedSpace.exp ℂ
        ((((-Complex.I) * (coupling * eigenvalue i / hbar)) : ℂ) •
          environment)

/-- The controlled propagator on system × environment coordinates:
the system pointer label is preserved and the environment evolves
with the corresponding conditional matrix. -/
def finiteControlledPointerMatrix
    (D : FiniteControlledPointerEvolution (ι := ι) (ε := ε)) :
    Matrix (ι × ε) (ι × ε) ℂ :=
  fun p q =>
    if p.1 = q.1 then D.conditional p.1 p.2 q.2 else 0

/-- The finite controlled propagator has no matrix entries connecting
different pointer labels. -/
theorem finiteControlledPointerMatrix_offBlock_zero
    (D : FiniteControlledPointerEvolution (ι := ι) (ε := ε))
    (i j : ι) (x y : ε) (hij : i ≠ j) :
    finiteControlledPointerMatrix D (i, x) (j, y) = 0 := by
  simp [finiteControlledPointerMatrix, hij]

/-- Conditional environment states obtained by the branch propagators. -/
def finiteControlledEnvironmentState
    (D : FiniteControlledPointerEvolution (ι := ι) (ε := ε))
    (initial : ε → ℂ) (i : ι) : ε → ℂ :=
  D.conditional i *ᵥ initial

/-- The controlled action preserves the pointer label and attaches
the corresponding conditional environment state to each branch. -/
def finiteControlledBranchAmplitude
    (D : FiniteControlledPointerEvolution (ι := ι) (ε := ε))
    (c : ι → ℂ) (initial : ε → ℂ) (i : ι) (x : ε) : ℂ :=
  c i * finiteControlledEnvironmentState D initial i x


/-- Exact finite state-vector record-generation formula for a
controlled pointer interaction. Acting on a product input whose
system amplitudes are c and whose environment state is initial, the
controlled propagator preserves each pointer amplitude and replaces
the common environment factor by that branch's conditional record.

**Assumptions:** finite pointer and environment coordinate types and
the existing finite controlled-evolution data. The identity itself
does not require normalized input vectors, orthogonality of the
conditional records, or any distinct-eigenvalue hypothesis beyond
those already packaged in the data structure. -/
theorem finiteControlledPointerMatrix_productState_action
    (D : FiniteControlledPointerEvolution (ι := ι) (ε := ε))
    (c : ι → ℂ) (initial : ε → ℂ) :
    finiteControlledPointerMatrix D *ᵥ
        (fun q : ι × ε => c q.1 * initial q.2) =
      fun q => finiteControlledBranchAmplitude D c initial q.1 q.2 := by
  funext q
  rcases q with ⟨i, x⟩
  simp only [Matrix.mulVec, finiteControlledPointerMatrix,
    finiteControlledBranchAmplitude, finiteControlledEnvironmentState,
    Matrix.of_apply, dotProduct, Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The conditional environment record is perfectly distinguishable
from another record precisely under the orthogonality condition
used by the finite projective readout. -/
def finiteEnvironmentRecordsOrthogonal
    (e f : ε → ℂ) : Prop :=
  dotProduct (star e) f = 0

theorem finiteEnvironmentRecords_perfectly_distinguishable_of_orthogonal
    (e f : ε → ℂ)
    (horth : finiteEnvironmentRecordsOrthogonal e f) :
    dotProduct (star e) f = 0 := horth

/-- The rank-one operator associated with a finite conditional
environment record ray. -/
def finiteEnvironmentRecordRayProjector (e : ε → ℂ) :
    Matrix ε ε ℂ :=
  Matrix.vecMulVec e (star e)

/-- The rank-one record operator acts on a vector by its overlap
with the selected record ray. -/
theorem finiteEnvironmentRecordRayProjector_mulVec
    (e f : ε → ℂ) :
    finiteEnvironmentRecordRayProjector e *ᵥ f =
      fun x => e x * dotProduct (star e) f := by
  funext x
  simp [finiteEnvironmentRecordRayProjector, Matrix.mulVec,
    Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- A normalized finite conditional record ray is perfectly
distinguishable from every orthogonal record ray by its rank-one
projector: the selected ray is fixed and the orthogonal ray is
annihilated.

**Assumptions:** a finite environment coordinate type; a selected
record vector with unit inner product; and zero overlap with the
other record. The other vector need not be normalized for the
annihilation conclusion. This is a finite-dimensional projective
measurement statement only. -/
theorem finiteEnvironmentRecords_rankOneProjector_perfectly_distinguishes
    (e f : ε → ℂ)
    (hnorm : dotProduct (star e) e = 1)
    (horth : finiteEnvironmentRecordsOrthogonal e f) :
    finiteEnvironmentRecordRayProjector e *ᵥ e = e ∧
      finiteEnvironmentRecordRayProjector e *ᵥ f = 0 := by
  constructor
  · rw [finiteEnvironmentRecordRayProjector_mulVec]
    funext x
    simp [hnorm]
  · rw [finiteEnvironmentRecordRayProjector_mulVec]
    have hzero : dotProduct (star e) f = 0 := horth
    funext x
    simp [hzero]

/-- Finite spectrum-broadcast data with arbitrary mixed density
operators on each fragment and orthogonal support projectors. -/
structure FiniteSpectrumBroadcastDensityData
    (K R : Type*) [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] where
  weight : K → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum_one : ∑ k, weight k = 1
  record : R → K → FiniteGeneralDensityState ι
  supportProjector : R → K → Matrix ι ι ℂ
  support_idempotent : ∀ r k,
    supportProjector r k * supportProjector r k =
      supportProjector r k
  support_selfAdjoint : ∀ r k,
    (supportProjector r k)ᴴ = supportProjector r k
  support_orthogonal : ∀ r k l, k ≠ l →
    supportProjector r k * supportProjector r l = 0
  -- The projectors need not exhaust the fragment space; the orthogonal
  -- complement can be represented as a residual measurement outcome.
  record_supported_left : ∀ r k,
    supportProjector r k * (record r k).matrix =
      (record r k).matrix
  record_supported_right : ∀ r k,
    (record r k).matrix * supportProjector r k =
      (record r k).matrix

/-- A fragment observer's outcome j has conditional probability
δ(j,k) on branch k, expressed as the trace of its support projector
against the arbitrary mixed record density matrix. -/
theorem finiteSpectrumBroadcastDensity_readout
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) (j k : K) :
    Matrix.trace
      (S.supportProjector r j * (S.record r k).matrix) =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst j
    rw [S.record_supported_left]
    simp [(S.record r k).trace_one]
  · have hzero :
      S.supportProjector r j * (S.record r k).matrix = 0 := by
      calc
        S.supportProjector r j * (S.record r k).matrix =
            S.supportProjector r j *
              (S.supportProjector r k * (S.record r k).matrix) := by
                rw [S.record_supported_left]
        _ = (S.supportProjector r j * S.supportProjector r k) *
              (S.record r k).matrix := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [S.support_orthogonal r j k hjk]; simp
    rw [hzero]
    simp [hjk]

/-- For every branch and every fragment, the nonselective local
projective measurement leaves its arbitrary mixed record state
unchanged. -/
theorem finiteSpectrumBroadcastDensity_nondisturbing
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) (k : K) :
    (∑ j, S.supportProjector r j *
      (S.record r k).matrix * S.supportProjector r j) =
      (S.record r k).matrix := by
  classical
  let Q := fun j => S.supportProjector r j
  let ρ := (S.record r k).matrix
  have hterm : ∀ j,
      Q j * ρ * Q j = if j = k then ρ else 0 := by
    intro j
    by_cases hjk : j = k
    · subst j
      rw [S.record_supported_left, S.record_supported_right]
      simp [ρ]
    · have hleft : Q j * ρ = 0 := by
        calc
          Q j * ρ = Q j * (Q k * ρ) := by
            rw [S.record_supported_left]
          _ = (Q j * Q k) * ρ := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [S.support_orthogonal r j k hjk]; simp
      simp [hleft, hjk]
  calc
    (∑ j, Q j * ρ * Q j) = ∑ j, if j = k then ρ else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j
    _ = ρ := by simp [ρ]


/-- Joint readout consensus for arbitrary finite mixed spectrum-broadcast
records. For every nonempty finite family of fragments, the product
of the fragments' conditional readout probabilities is one exactly
on the matching branch and zero on every other branch. Averaging
over the normalized branch weights therefore recovers the same
pointer distribution for the joint readout of all fragments.

**Assumptions:** finite branch and fragment types, with at least one
fragment; nonnegative branch weights summing to one; finite-dimensional
trace-one mixed record states; and pairwise orthogonal, self-adjoint
idempotent support projectors with each record supported on its own
projector. No purity, rank-one support, or completeness of the
support projectors is required. -/
theorem finiteSpectrumBroadcastDensity_allFragmentConsensus
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (j : K) :
    (∑ k, (S.weight k : ℂ) *
      ∏ r, Matrix.trace
        (S.supportProjector r j * (S.record r k).matrix)) =
      (S.weight j : ℂ) := by
  classical
  have hproduct (k : K) :
      (∏ r, Matrix.trace
        (S.supportProjector r j * (S.record r k).matrix)) =
        if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst j
      simp only [if_true]
      apply Finset.prod_eq_one
      intro r hr
      simpa using
        (finiteSpectrumBroadcastDensity_readout S r k k)
    · obtain ⟨r₀⟩ := ‹Nonempty R›
      have hzero :
          Matrix.trace
            (S.supportProjector r₀ j * (S.record r₀ k).matrix) = 0 := by
        simpa [hjk] using
          (finiteSpectrumBroadcastDensity_readout S r₀ j k)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero]
      simp [hjk]
  calc
    (∑ k, (S.weight k : ℂ) *
        ∏ r, Matrix.trace
          (S.supportProjector r j * (S.record r k).matrix)) =
        ∑ k, (S.weight k : ℂ) * (if j = k then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hproduct k]
    _ = (S.weight j : ℂ) := by
          simp




/-- The coarse-grained pointer event on one fragment is the sum of
its orthogonal branch-support projectors. -/
def finiteSpectrumBroadcastDensityCoarseProjector
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) (A : Finset K) : Matrix ι ι ℂ :=
  ∑ j ∈ A, S.supportProjector r j

/-- Exact finite mixed-state readout for an arbitrary coarse-grained
fragment event: its probability is one on branches in the selected
set and zero on branches outside it. This does not require the support
projectors to exhaust the fragment space. -/
theorem finiteSpectrumBroadcastDensity_coarseGrained_readout
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) (A : Finset K) (k : K) :
    Matrix.trace
      (finiteSpectrumBroadcastDensityCoarseProjector S r A *
        (S.record r k).matrix) =
      if k ∈ A then 1 else 0 := by
  classical
  have hterm (j : K) :
      Matrix.trace
        (S.supportProjector r j * (S.record r k).matrix) =
        if j = k then 1 else 0 :=
    finiteSpectrumBroadcastDensity_readout S r j k
  calc
    Matrix.trace
        (finiteSpectrumBroadcastDensityCoarseProjector S r A *
          (S.record r k).matrix) =
        ∑ j ∈ A, Matrix.trace
          (S.supportProjector r j * (S.record r k).matrix) := by
            simp [finiteSpectrumBroadcastDensityCoarseProjector,
              Matrix.sum_mul, Matrix.trace_sum]
    _ = ∑ j ∈ A, (if j = k then (1 : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j
    _ = if k ∈ A then 1 else 0 := by
          by_cases hk : k ∈ A
          · rw [if_pos hk, Finset.sum_eq_single k]
            · simp
            · intro j hj hjk
              simp [hjk]
            · simp [hk]
          · rw [if_neg hk]
            apply Finset.sum_eq_zero
            intro j hj
            have hjk : j ≠ k := by
              intro h
              apply hk
              simpa [h] using hj
            simp [hjk]


/-- Joint coarse-grained readout consensus for arbitrary finite mixed
spectrum-broadcast records. Every fragment measures the same selected
branch event, and the product of their conditional event probabilities
is exactly the indicator of membership in that event. Averaging over
the normalized branch weights therefore returns the total weight of
the selected branches.

**Assumptions:** finite branch and fragment types, with at least one
fragment; the existing nonnegative normalized branch weights;
finite-dimensional trace-one mixed record states; and pairwise
orthogonal self-adjoint idempotent support projectors with each record
supported on its own projector. No purity, rank-one support, or
completeness of the support projectors is assumed. -/
theorem finiteSpectrumBroadcastDensity_coarseGrained_allFragmentConsensus
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (A : Finset K) :
    (∑ k, (S.weight k : ℂ) *
      ∏ r, Matrix.trace
        (finiteSpectrumBroadcastDensityCoarseProjector S r A *
          (S.record r k).matrix)) =
      ∑ k ∈ A, (S.weight k : ℂ) := by
  classical
  have hproduct (k : K) :
      (∏ r, Matrix.trace
        (finiteSpectrumBroadcastDensityCoarseProjector S r A *
          (S.record r k).matrix)) =
        if k ∈ A then 1 else 0 := by
    by_cases hk : k ∈ A
    · simp only [if_pos hk]
      apply Finset.prod_eq_one
      intro r hr
      simpa [hk] using
        (finiteSpectrumBroadcastDensity_coarseGrained_readout S r A k)
    · obtain ⟨r₀⟩ := ‹Nonempty R›
      have hzero :
          Matrix.trace
            (finiteSpectrumBroadcastDensityCoarseProjector S r₀ A *
              (S.record r₀ k).matrix) = 0 := by
        simpa [hk] using
          (finiteSpectrumBroadcastDensity_coarseGrained_readout S r₀ A k)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero]
      simp [hk]
  calc
    (∑ k, (S.weight k : ℂ) *
        ∏ r, Matrix.trace
          (finiteSpectrumBroadcastDensityCoarseProjector S r A *
            (S.record r k).matrix)) =
      ∑ k, (S.weight k : ℂ) * (if k ∈ A then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hproduct k]
    _ = ∑ k ∈ A, (S.weight k : ℂ) := by
        simp [Finset.sum_filter]




/-- Joint coarse-grained readout for fragment-dependent branch events.
Each fragment may select a different finite set of pointer branches.
The product of their conditional event probabilities is one exactly
when the branch belongs to every selected set, and zero otherwise.
Averaging over the branch weights therefore gives the weight of the
intersection of all fragment-selected events.

**Assumptions:** finite branch and fragment types, with at least one
fragment; the existing finite trace-one mixed record states and
pairwise orthogonal self-adjoint idempotent support projectors, with
each record supported on its own projector. The event family is an
arbitrary function from fragments to finite branch subsets. No purity,
rank-one support, or completeness of support projectors is required.
-/
theorem finiteSpectrumBroadcastDensity_fragmentwiseCoarseGrained_allFragmentConsensus
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (A : R → Finset K) :
    (∑ k, (S.weight k : ℂ) *
      ∏ r, Matrix.trace
        (finiteSpectrumBroadcastDensityCoarseProjector S r (A r) *
          (S.record r k).matrix)) =
      ∑ k ∈ Finset.univ.filter (fun k => ∀ r, k ∈ A r),
        (S.weight k : ℂ) := by
  classical
  have hproduct (k : K) :
      (∏ r, Matrix.trace
        (finiteSpectrumBroadcastDensityCoarseProjector S r (A r) *
          (S.record r k).matrix)) =
        if ∀ r, k ∈ A r then 1 else 0 := by
    by_cases hk : ∀ r, k ∈ A r
    · simp only [if_pos hk]
      apply Finset.prod_eq_one
      intro r hr
      simpa [hk r] using
        (finiteSpectrumBroadcastDensity_coarseGrained_readout S r (A r) k)
    · obtain ⟨r₀, hr₀⟩ := not_forall.mp hk
      have hzero :
          Matrix.trace
            (finiteSpectrumBroadcastDensityCoarseProjector S r₀ (A r₀) *
              (S.record r₀ k).matrix) = 0 := by
        simpa [hr₀] using
          (finiteSpectrumBroadcastDensity_coarseGrained_readout
            S r₀ (A r₀) k)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero]
      simp [hk]
  calc
    (∑ k, (S.weight k : ℂ) *
        ∏ r, Matrix.trace
          (finiteSpectrumBroadcastDensityCoarseProjector S r (A r) *
            (S.record r k).matrix)) =
      ∑ k, (S.weight k : ℂ) *
        (if ∀ r, k ∈ A r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hproduct k]
    _ = ∑ k ∈ Finset.univ.filter (fun k => ∀ r, k ∈ A r),
        (S.weight k : ℂ) := by
          simp [Finset.sum_filter]



/-- Joint coarse-grained readout consensus on an arbitrary selected
finite subset of fragments. Each retained fragment may choose its own
finite branch event. For a fixed branch, the product of the selected
fragments' conditional event probabilities is one exactly when that
branch belongs to every selected event, and zero otherwise. Averaging
over the branch weights therefore gives the total weight of the
intersection over the selected fragments.

**Assumptions:** finite branch, fragment, and local-coordinate types;
the existing nonnegative normalized branch weights; trace-one finite
mixed record states; and pairwise orthogonal self-adjoint idempotent
support projectors with each record supported on its own projector.
The selected fragment set may be empty; no nonempty-fragment premise,
purity, rank-one support, or support-projector completeness is needed. -/
theorem finiteSpectrumBroadcastDensity_selectedFragmentwiseCoarseGrained_consensus
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (T : Finset R) (A : R → Finset K) :
    (∑ k, (S.weight k : ℂ) *
      ∏ r : {r // r ∈ T},
        Matrix.trace
          (finiteSpectrumBroadcastDensityCoarseProjector S r.1 (A r.1) *
            (S.record r.1 k).matrix)) =
      ∑ k ∈ Finset.univ.filter
        (fun k => ∀ r : {r // r ∈ T}, k ∈ A r.1),
        (S.weight k : ℂ) := by
  classical
  have hproduct (k : K) :
      (∏ r : {r // r ∈ T},
        Matrix.trace
          (finiteSpectrumBroadcastDensityCoarseProjector S r.1 (A r.1) *
            (S.record r.1 k).matrix)) =
        if ∀ r : {r // r ∈ T}, k ∈ A r.1 then 1 else 0 := by
    by_cases hk : ∀ r : {r // r ∈ T}, k ∈ A r.1
    · simp only [if_pos hk]
      apply Finset.prod_eq_one
      intro r hr
      simpa [hk r] using
        (finiteSpectrumBroadcastDensity_coarseGrained_readout
          S r.1 (A r.1) k)
    · obtain ⟨r₀, hr₀⟩ := not_forall.mp hk
      have hzero :
          Matrix.trace
            (finiteSpectrumBroadcastDensityCoarseProjector
              S r₀.1 (A r₀.1) * (S.record r₀.1 k).matrix) = 0 := by
        simpa [hr₀] using
          (finiteSpectrumBroadcastDensity_coarseGrained_readout
            S r₀.1 (A r₀.1) k)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero]
      simp [hk]
  calc
    (∑ k, (S.weight k : ℂ) *
        ∏ r : {r // r ∈ T},
          Matrix.trace
            (finiteSpectrumBroadcastDensityCoarseProjector S r.1 (A r.1) *
              (S.record r.1 k).matrix)) =
      ∑ k, (S.weight k : ℂ) *
        (if ∀ r : {r // r ∈ T}, k ∈ A r.1 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hproduct k]
    _ = ∑ k ∈ Finset.univ.filter
        (fun k => ∀ r : {r // r ∈ T}, k ∈ A r.1),
        (S.weight k : ℂ) := by
          simp [Finset.sum_filter]


/-- Matrix entries of the global finite spectrum-broadcast state on
the pointer system and all finite environment fragments. The matrix
is block diagonal in the pointer label and each diagonal block is the
tensor product of the corresponding fragment density matrices. -/
def finiteSpectrumBroadcastGlobalMatrix
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R) :
    Matrix (K × (R → ι)) (K × (R → ι)) ℂ :=
  fun a b =>
    if a.1 = b.1 then
      (S.weight a.1 : ℂ) *
        ∏ r, (S.record r a.1).matrix (a.2 r) (b.2 r)
    else 0

/-- The trace of the global block-product matrix is one. This is
derived from the normalized branch weights and the trace-one condition
of each local mixed record; it is not a field supplied by the caller. -/
theorem finiteSpectrumBroadcastGlobalMatrix_trace_one
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R) :
    Matrix.trace (finiteSpectrumBroadcastGlobalMatrix S) = 1 := by
  classical
  have hfragment (k : K) :
      (∑ x : R → ι, ∏ r,
        (S.record r k).matrix (x r) (x r)) = 1 := by
    calc
      (∑ x : R → ι, ∏ r,
          (S.record r k).matrix (x r) (x r)) =
          ∏ r, ∑ i, (S.record r k).matrix i i := by
            exact (Fintype.prod_sum
              (f := fun r i => (S.record r k).matrix i i)).symm
      _ = ∏ r, Matrix.trace (S.record r k).matrix := by
        apply Fintype.prod_congr
        intro r
        rfl
      _ = ∏ r, (1 : ℂ) := by
        apply Fintype.prod_congr
        intro r
        simpa [Matrix.trace] using (S.record r k).trace_one
      _ = 1 := by simp
  calc
    Matrix.trace (finiteSpectrumBroadcastGlobalMatrix S) =
        ∑ k, ∑ x : R → ι,
          (S.weight k : ℂ) *
            ∏ r, (S.record r k).matrix (x r) (x r) := by
      simp [Matrix.trace, finiteSpectrumBroadcastGlobalMatrix,
        Fintype.sum_prod_type]
    _ = ∑ k, (S.weight k : ℂ) *
          (∑ x : R → ι,
            ∏ r, (S.record r k).matrix (x r) (x r)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_sum]
    _ = ∑ k, (S.weight k : ℂ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfragment k]
      simp
    _ = 1 := by
      exact_mod_cast S.weight_sum_one

/-- The global finite broadcast density matrix has no coherence
between distinct pointer labels. -/
theorem finiteSpectrumBroadcastGlobalMatrix_offDiagonal_pointer_zero
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (k l : K) (x y : R → ι) (hkl : k ≠ l) :
    finiteSpectrumBroadcastGlobalMatrix S (k, x) (l, y) = 0 := by
  simp [finiteSpectrumBroadcastGlobalMatrix, hkl]


/-- Marginalizing all fragment coordinates from the global
finite spectrum-broadcast matrix recovers the classical pointer
distribution. The off-diagonal pointer entries vanish, while the
diagonal entry is exactly the corresponding branch weight.

**Assumptions:** finite nonempty or empty index types as already
supported by the data structure; nonnegative normalized branch
weights; and each local mixed record is a trace-one density matrix.
The result uses the full product-coordinate construction above.

**Scope:** finite tensor-coordinate spectrum-broadcast states only;
no infinite-dimensional partial-trace or measurement theorem is
claimed. -/
theorem finiteSpectrumBroadcastGlobalMatrix_pointerMarginal
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (k l : K) :
    (∑ x : R → ι,
      finiteSpectrumBroadcastGlobalMatrix S (k, x) (l, x)) =
      if k = l then (S.weight k : ℂ) else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    have hfragment (k : K) :
        (∑ x : R → ι, ∏ r,
          (S.record r k).matrix (x r) (x r)) = 1 := by
      calc
        (∑ x : R → ι, ∏ r,
            (S.record r k).matrix (x r) (x r)) =
            ∏ r, ∑ i, (S.record r k).matrix i i := by
              exact (Fintype.prod_sum
                (f := fun r i => (S.record r k).matrix i i)).symm
        _ = ∏ r, Matrix.trace (S.record r k).matrix := by
          apply Fintype.prod_congr
          intro r
          rfl
        _ = ∏ r, (1 : ℂ) := by
          apply Fintype.prod_congr
          intro r
          simpa [Matrix.trace] using (S.record r k).trace_one
        _ = 1 := by simp
    calc
      (∑ x : R → ι,
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)) =
          ∑ x : R → ι,
            (S.weight k : ℂ) *
              ∏ r, (S.record r k).matrix (x r) (x r) := by
                apply Finset.sum_congr rfl
                intro x hx
                simp [finiteSpectrumBroadcastGlobalMatrix]
      _ = (S.weight k : ℂ) *
            (∑ x : R → ι,
              ∏ r, (S.record r k).matrix (x r) (x r)) := by
                rw [← Finset.mul_sum]
      _ = (S.weight k : ℂ) := by rw [hfragment k]; simp
      _ = if k = k then (S.weight k : ℂ) else 0 := by simp
  · have hzero : ∀ x : R → ι,
        finiteSpectrumBroadcastGlobalMatrix S (k, x) (l, x) = 0 := by
      intro x
      exact finiteSpectrumBroadcastGlobalMatrix_offDiagonal_pointer_zero
        S k l x x hkl
    simp [hkl, hzero]

/-- Embed one fragment coordinate into a fixed pointer block
of the full pointer × fragment-coordinate space. -/
def finiteSpectrumBroadcastBranchEmbedding
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (r : R) (k : K) : Matrix ι (K × (R → ι)) ℂ :=
  fun i a => if a.1 = k ∧ a.2 r = i then 1 else 0

/-- The zero-extended copy of a local matrix in one pointer block,
defined as a congruence. -/
def finiteSpectrumBroadcastBranchLift
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (A : Matrix ι ι ℂ) (r : R) (k : K) :
    Matrix (K × (R → ι)) (K × (R → ι)) ℂ :=
  (finiteSpectrumBroadcastBranchEmbedding (ι := ι) r k)ᴴ *
    A * finiteSpectrumBroadcastBranchEmbedding (ι := ι) r k

/-- Congruence preserves positivity, so a local positive matrix can
be embedded as a positive matrix supported in one pointer block. -/
theorem finiteSpectrumBroadcastBranchLift_posSemidef
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) (r : R) (k : K) :
    Matrix.PosSemidef
      (finiteSpectrumBroadcastBranchLift (ι := ι) A r k) := by
  exact hA.conjTranspose_mul_mul_same
    (finiteSpectrumBroadcastBranchEmbedding (ι := ι) r k)

/-- Entries of a branch lift are the original fragment matrix inside
its selected pointer block and zero outside that block. -/
theorem finiteSpectrumBroadcastBranchLift_apply
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (A : Matrix ι ι ℂ) (r : R) (k l m : K)
    (x y : R → ι) :
    finiteSpectrumBroadcastBranchLift (ι := ι) A r k (l, x) (m, y) =
      if l = k ∧ m = k then A (x r) (y r) else 0 := by
  classical
  by_cases hl : l = k <;> by_cases hm : m = k
  · subst l
    subst m
    simp [finiteSpectrumBroadcastBranchLift,
      finiteSpectrumBroadcastBranchEmbedding, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  · subst l
    simp [finiteSpectrumBroadcastBranchLift,
      finiteSpectrumBroadcastBranchEmbedding, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hm]
  · subst m
    simp [finiteSpectrumBroadcastBranchLift,
      finiteSpectrumBroadcastBranchEmbedding, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hl]
  · simp [finiteSpectrumBroadcastBranchLift,
      finiteSpectrumBroadcastBranchEmbedding, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hl, hm]

/-- The sum of all branch-local lifts of one fragment's density
operators is positive semidefinite. -/
def finiteSpectrumBroadcastFragmentLiftSum
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) : Matrix (K × (R → ι)) (K × (R → ι)) ℂ :=
  ∑ k, finiteSpectrumBroadcastBranchLift (ι := ι)
    (S.record r k).matrix r k

theorem finiteSpectrumBroadcastFragmentLiftSum_posSemidef
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) :
    Matrix.PosSemidef (finiteSpectrumBroadcastFragmentLiftSum S r) := by
  classical
  unfold finiteSpectrumBroadcastFragmentLiftSum
  have hsum : ∀ s : Finset K,
      Matrix.PosSemidef
        (∑ k ∈ s, finiteSpectrumBroadcastBranchLift (ι := ι)
          (S.record r k).matrix r k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (finiteSpectrumBroadcastBranchLift_posSemidef
          (ι := ι) (S.record r a).matrix
          (S.record r a).positive r a).add ih
  exact hsum Finset.univ

/-- Finite Schur product theorem for complex positive
semidefinite matrices. The proof factors both matrices as Gram
matrices and uses the tensor product of their Gram feature indices. -/
theorem finiteSpectrumBroadcast_hadamard_posSemidef
    {X : Type*} [Fintype X] [DecidableEq X]
    (A B : Matrix X X ℂ)
    (hA : Matrix.PosSemidef A) (hB : Matrix.PosSemidef B) :
    Matrix.PosSemidef (Matrix.hadamard A B) := by
  classical
  obtain ⟨C, hC⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  obtain ⟨D, hD⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  let E : Matrix (X × X) X ℂ := fun p i => C p.1 i * D p.2 i
  have hE : Matrix.PosSemidef (Eᴴ * E) :=
    Matrix.posSemidef_conjTranspose_mul_self E
  have heq : Matrix.hadamard A B = Eᴴ * E := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, E, hC, hD, star_mul]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x, star (C x i) * C x j) *
          (∑ y, star (D y i) * D y j) =
        ∑ x, (star (C x i) * C x j) *
          (∑ y, star (D y i) * D y j) := by
            rw [Finset.sum_mul]
      _ = ∑ x, ∑ y,
          (star (C x i) * C x j) * (star (D y i) * D y j) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _ = ∑ x, ∑ y,
          star (D (x, y).2 i) * star (C (x, y).1 i) *
            (C (x, y).1 j * D (x, y).2 j) := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              ring
  rw [heq]
  exact hE

/-- The entrywise product of the lifted fragment matrices is positive.
This is the finite Schur-product step. -/
theorem finiteSpectrumBroadcastFragmentProduct_posSemidef
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R) :
    Matrix.PosSemidef
      (fun a b => ∏ r, finiteSpectrumBroadcastFragmentLiftSum S r a b) := by
  classical
  let L := finiteSpectrumBroadcastFragmentLiftSum S
  have hsum : ∀ s : Finset R,
      Matrix.PosSemidef (fun a b => ∏ x ∈ s, L x a b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        change Matrix.PosSemidef
          (fun a b => (∅ : Finset R).prod (fun x => L x a b))
        simp only [Finset.prod_empty]
        let B : Matrix Unit (K × (R → ι)) ℂ := fun _ _ => 1
        have hone :
            (fun _ _ : K × (R → ι) => (1 : ℂ)) = Bᴴ * B := by
          ext a b
          simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hone]
        exact Matrix.posSemidef_conjTranspose_mul_self B
    | @insert r s hrs ih =>
        have hprod :
            (fun a b => ∏ x ∈ insert r s, L x a b) =
              Matrix.hadamard (L r) (fun a b => ∏ x ∈ s, L x a b) := by
          funext a
          funext b
          simp only [Matrix.hadamard_apply]
          exact Finset.prod_insert hrs
        rw [hprod]
        have hr := finiteSpectrumBroadcastFragmentLiftSum_posSemidef S r
        exact finiteSpectrumBroadcast_hadamard_posSemidef _ _ hr ih
  simpa [L] using hsum Finset.univ

/-- The pointer weight matrix is positive semidefinite. -/
theorem finiteSpectrumBroadcastPointerWeightMatrix_posSemidef
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R) :
    Matrix.PosSemidef
      ((Matrix.diagonal (fun k : K => (S.weight k : ℂ))).submatrix
        (fun a : K × (R → ι) => a.1) (fun a => a.1)) := by
  have hd : ∀ k : K, 0 ≤ (S.weight k : ℂ) := by
    intro k
    change (0 : ℂ) ≤ (S.weight k : ℂ)
    exact_mod_cast S.weight_nonneg k
  exact (Matrix.PosSemidef.diagonal hd).submatrix
    (fun a : K × (R → ι) => a.1)

/-- The global block-product matrix is positive semidefinite, derived
from the local density matrices and the nonnegative branch weights. -/
theorem finiteSpectrumBroadcastGlobalMatrix_posSemidef
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R) :
    Matrix.PosSemidef (finiteSpectrumBroadcastGlobalMatrix S) := by
  classical
  have hpointer :=
    finiteSpectrumBroadcastPointerWeightMatrix_posSemidef S
  have hfragments :=
    finiteSpectrumBroadcastFragmentProduct_posSemidef S
  have h := finiteSpectrumBroadcast_hadamard_posSemidef _ _ hpointer hfragments
  have hfragmentEntry (r : R) (a b : K × (R → ι))
      (hab : a.1 = b.1) :
      finiteSpectrumBroadcastFragmentLiftSum S r a b =
        (S.record r a.1).matrix (a.2 r) (b.2 r) := by
    classical
    -- Expose the product coordinates: the branch-entry lemma is stated
    -- on explicit pairs, and cannot rewrite abstract variables a and b.
    rcases a with ⟨ka, xa⟩
    rcases b with ⟨kb, xb⟩
    -- Reduce the projected pair equality to the coordinate equality
    -- needed by the selected branch's right-hand pointer condition.
    change ka = kb at hab
    unfold finiteSpectrumBroadcastFragmentLiftSum
    -- Convert the entry of the matrix-valued sum to a scalar sum.
    rw [Matrix.sum_apply]
    rw [Fintype.sum_eq_single ka]
    · -- The selected summand has both pointer coordinates in block ka.
      rw [finiteSpectrumBroadcastBranchLift_apply]
      have hblock : ka = ka ∧ kb = ka := ⟨rfl, hab.symm⟩
      rw [if_pos hblock]
    · intro k hka
      -- Exclude k from both coordinates, using equality of the
      -- external pointer labels; hence this entire branch entry is zero.
      have hleft : ka ≠ k := Ne.symm hka
      have hright : kb ≠ k := by
        intro hbk
        apply hka
        calc
          k = kb := hbk.symm
          _ = ka := hab.symm
      rw [finiteSpectrumBroadcastBranchLift_apply]
      simp [hleft, hright]
  have heq :
      finiteSpectrumBroadcastGlobalMatrix S =
        Matrix.hadamard
          ((Matrix.diagonal (fun k : K => (S.weight k : ℂ))).submatrix
            (fun a : K × (R → ι) => a.1) (fun a => a.1))
          (fun a b => ∏ r, finiteSpectrumBroadcastFragmentLiftSum S r a b) := by
    ext a b
    by_cases hab : a.1 = b.1
    · have hprod :
        (∏ r, finiteSpectrumBroadcastFragmentLiftSum S r a b) =
          ∏ r, (S.record r a.1).matrix (a.2 r) (b.2 r) := by
        apply Fintype.prod_congr
        intro r
        exact hfragmentEntry r a b hab
      simp [Matrix.hadamard, Matrix.hadamard_apply, Matrix.diagonal,
        Matrix.submatrix, finiteSpectrumBroadcastGlobalMatrix, hab, hprod]
    · simp [Matrix.hadamard, Matrix.hadamard_apply, Matrix.diagonal,
        Matrix.submatrix, finiteSpectrumBroadcastGlobalMatrix, hab]
  rw [heq]
  exact h

/-- A finite-dimensional global density operator in spectrum-broadcast
form. Positivity is derived from the local density matrices and normalized
branch weights; it is not an input obligation. -/
structure FiniteSpectrumBroadcastGlobalDensity
    (K R : Type*) [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] where
  data : FiniteSpectrumBroadcastDensityData (ι := ι) K R

/-- The global spectrum-broadcast matrix is a finite density state. -/
def finiteSpectrumBroadcastGlobalDensityState
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastGlobalDensity (ι := ι) K R) :
    FiniteGeneralDensityState (K × (R → ι)) where
  matrix := finiteSpectrumBroadcastGlobalMatrix S.data
  positive := finiteSpectrumBroadcastGlobalMatrix_posSemidef S.data
  trace_one := finiteSpectrumBroadcastGlobalMatrix_trace_one S.data

/-- A nonzero eigenvector of a nondegenerate finite diagonal
observable determines a rank-one matrix with no off-diagonal
entries. Thus the rank-one ray is supported in the corresponding
single coordinate sector. This is a finite-coordinate consequence
of the eigenvector support theorem, not a general spectral theorem. -/
theorem finiteNondegenerateDiagonal_rankOne_offDiagonal_zero
    (a : ι → ℝ) (v : ι → ℂ) (μ : ℂ)
    (ha : Function.Injective a)
    (heigen :
      finiteNondegenerateDiagonalAction a v = fun i => μ * v i)
    (hne : ∃ i, v i ≠ 0) :
    ∀ i j, i ≠ j →
      finiteProductPointerRankOneMatrix v i j = 0 := by
  obtain ⟨k, hk, hzero⟩ :=
    finiteNondegenerateDiagonal_eigenvector_support a v μ ha heigen hne
  intro i j hij
  by_cases hi : i = k
  · subst i
    simp [finiteProductPointerRankOneMatrix, Matrix.vecMulVec,
      hzero j (Ne.symm hij)]
  · simp [finiteProductPointerRankOneMatrix, Matrix.vecMulVec,
      hzero i hi]


/-- The reduced state of one fragment obtained by tracing out the
pointer and all other fragments. The row coordinate of the retained
fragment is fixed by the indicator, while all discarded coordinates
are summed over exactly once. -/
def finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) : Matrix ι ι ℂ :=
  fun i j =>
    ∑ k, ∑ x : R → ι,
      if x r = i then
        finiteSpectrumBroadcastGlobalMatrix S
          (k, x) (k, Function.update x r j)
      else 0

/-- The one-fragment reduced density matrix of the global mixed
spectrum-broadcast state is the branch-weighted mixture of that
fragment's conditional record states.

**Assumptions:** finite pointer, fragment, and local coordinate types;
nonnegative normalized branch weights; and arbitrary finite
trace-one mixed record density matrices. The support-projector
orthogonality assumptions in the data structure are not needed for
this marginal identity. The result is a finite partial-trace formula,
not an infinite-dimensional statement. -/
theorem finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace_eq_mixture
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r : R) :
    finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace S r =
      ∑ k, (S.weight k : ℂ) • (S.record r k).matrix := by
  classical
  ext i j
  simp only [finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace,
    finiteSpectrumBroadcastGlobalMatrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  change
    (∑ k, ∑ x : R → ι,
      if x r = i then
        (S.weight k : ℂ) *
          ∏ s, (S.record s k).matrix (x s)
            (Function.update x r j s)
      else 0) =
    ∑ k, (S.weight k : ℂ) * (S.record r k).matrix i j
  have hinner (k : K) :
      (∑ x : R → ι,
        if x r = i then
          (S.weight k : ℂ) *
            ∏ s, (S.record s k).matrix (x s)
              (Function.update x r j s)
        else 0) =
        (S.weight k : ℂ) * (S.record r k).matrix i j := by
    let g : R → ι → ℂ := fun s a =>
      if s = r then
        if a = i then (S.record r k).matrix i j else 0
      else (S.record s k).matrix a a
    have hprod (x : R → ι) :
        (if x r = i then
          ∏ s, (S.record s k).matrix (x s)
            (Function.update x r j s)
        else 0) =
          ∏ s, g s (x s) := by
      by_cases hx : x r = i
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro s
        by_cases hs : s = r
        · subst s
          simp [g, hx]
        · simp [g, hs]
      · rw [if_neg hx]
        have hz : g r (x r) = 0 := by simp [g, hx]
        rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
    have hfactor (s : R) :
        (∑ a, g s a) =
          if s = r then (S.record r k).matrix i j else 1 := by
      by_cases hs : s = r
      · subst s
        simp [g]
      · have htr := (S.record s k).trace_one
        simpa [g, hs, Matrix.trace] using htr
    calc
      (∑ x : R → ι,
          if x r = i then
            (S.weight k : ℂ) *
              ∏ s, (S.record s k).matrix (x s)
                (Function.update x r j s)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if x r = i then
              ∏ s, (S.record s k).matrix (x s)
                (Function.update x r j s)
            else 0 := by
              calc
                _ = ∑ x : R → ι,
                    (S.weight k : ℂ) *
                      (if x r = i then
                        ∏ s, (S.record s k).matrix (x s)
                          (Function.update x r j s)
                       else 0) := by
                         apply Finset.sum_congr rfl
                         intro x hx
                         by_cases hxi : x r = i <;> simp [hxi]
                _ = _ := by rw [Finset.mul_sum]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ s, g s (x s) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) *
          ∏ s, ∑ a, g s a := by
            congr 1
            exact (Fintype.prod_sum
              (f := fun s a => g s a)).symm
      _ = (S.weight k : ℂ) *
          ∏ s, if s = r then (S.record r k).matrix i j else 1 := by
            congr 1
            apply Fintype.prod_congr
            intro s
            exact hfactor s
      _ = (S.weight k : ℂ) * (S.record r k).matrix i j := by
            simp
  apply Finset.sum_congr rfl
  intro k hk
  exact hinner k


/-- The joint diagonal marginal of two distinct fragments is the
classical branch mixture of the products of their conditional
diagonal distributions. This is the two-fragment correlation law
obtained after tracing out the pointer and all other fragments.

**Assumptions:** finite branch, fragment, and local coordinate types;
two distinct retained fragments; nonnegative normalized branch
weights; and trace-one finite mixed record states. No purity,
rank-one support, or completeness of support projectors is required.
The conditional product form is asserted branchwise; correlations
between the two fragments can still arise through the shared
classical branch mixture. -/
theorem finiteSpectrumBroadcastGlobalMatrix_twoFragmentJointDiagonal
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s : R) (hrs : r ≠ s) (i j : ι) :
    (∑ k, ∑ x : R → ι,
      if x r = i ∧ x s = j then
        finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
      else 0) =
      ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j := by
  classical
  have hinner (k : K) :
      (∑ x : R → ι,
        if x r = i ∧ x s = j then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
        (S.weight k : ℂ) *
          (S.record r k).matrix i i *
          (S.record s k).matrix j j := by
    let g : R → ι → ℂ := fun t a =>
      if t = r then
        if a = i then (S.record r k).matrix i i else 0
      else if t = s then
        if a = j then (S.record s k).matrix j j else 0
      else (S.record t k).matrix a a
    have hprod (x : R → ι) :
        (if x r = i ∧ x s = j then
          ∏ t, (S.record t k).matrix (x t) (x t)
        else 0) = ∏ t, g t (x t) := by
      by_cases hx : x r = i ∧ x s = j
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro t
        by_cases htr : t = r
        · subst t
          simp [g, hx.1]
        · by_cases hts : t = s
          · subst t
            simp [g, Ne.symm hrs, hx.2]
          · simp [g, htr, hts]
      · rw [if_neg hx]
        rcases not_and_or.mp hx with hri | hsj
        · have hz : g r (x r) = 0 := by simp [g, hri]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
        · have hz : g s (x s) = 0 := by
            simp [g, Ne.symm hrs, hsj]
          rw [Finset.prod_eq_zero (Finset.mem_univ s) hz]
    have hfactor (t : R) :
        (∑ a, g t a) =
          if t = r then (S.record r k).matrix i i
          else if t = s then (S.record s k).matrix j j else 1 := by
      by_cases htr : t = r
      · subst t
        simp [g]
      · by_cases hts : t = s
        · subst t
          simp [g, hrs, Ne.symm hrs]
        · have htrace := (S.record t k).trace_one
          simpa [g, htr, hts, Matrix.trace] using htrace
    calc
      (∑ x : R → ι,
          if x r = i ∧ x s = j then
            finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if x r = i ∧ x s = j then
              ∏ t, (S.record t k).matrix (x t) (x t)
            else 0 := by
              simp only [finiteSpectrumBroadcastGlobalMatrix]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hcond : x r = i ∧ x s = j <;> simp [hcond]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ t, g t (x t) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) *
          ∏ t, ∑ a, g t a := by
            congr 1
            exact (Fintype.prod_sum
              (f := fun t a => g t a)).symm
      _ = (S.weight k : ℂ) *
          ((S.record r k).matrix i i *
            (S.record s k).matrix j j) := by
              congr 1
              rw [Finset.prod_congr rfl (fun t _ => hfactor t)]
              have hprod2 :
                  (∏ t, if t = r then (S.record r k).matrix i i
                    else if t = s then (S.record s k).matrix j j else 1) =
                    (S.record r k).matrix i i *
                      (S.record s k).matrix j j := by
                rw [← Finset.prod_erase_mul Finset.univ
                  (fun t => if t = r then (S.record r k).matrix i i
                    else if t = s then (S.record s k).matrix j j else 1)
                  (Finset.mem_univ r)]
                have herase :
                    (∏ t ∈ Finset.univ.erase r,
                      if t = r then (S.record r k).matrix i i
                      else if t = s then (S.record s k).matrix j j else 1) =
                      (S.record s k).matrix j j := by
                  have hs_mem : s ∈ Finset.univ.erase r := by
                    simp [Ne.symm hrs]
                  rw [Finset.prod_eq_single s]
                  · simp [Ne.symm hrs]
                  · intro t ht hts
                    have htr : t ≠ r := by
                      simpa using (Finset.mem_erase.mp ht).1
                    simp [htr, hts]
                  · intro hnot
                    exact (hnot hs_mem).elim
                rw [herase]
                simp [mul_comm]
              exact hprod2
      _ = (S.weight k : ℂ) *
          (S.record r k).matrix i i *
          (S.record s k).matrix j j := by ring
  calc
    (∑ k, ∑ x : R → ι,
        if x r = i ∧ x s = j then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
      ∑ k, ((S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hinner k
    _ = ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j := rfl


/-- The joint diagonal marginal of three pairwise distinct fragments
is a classical mixture of branchwise product distributions. The shared
branch label can create genuine three-fragment correlations, although
the conditional distribution factorizes inside each branch.

**Assumptions:** finite branch, fragment, and local-coordinate types;
three pairwise distinct retained fragments; the existing nonnegative
normalized branch weights; and trace-one finite mixed record states.
No purity, rank-one support, or completeness of support projectors is
required. -/
theorem finiteSpectrumBroadcastGlobalMatrix_threeFragmentJointDiagonal
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s t : R) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (i j l : ι) :
    (∑ k, ∑ x : R → ι,
      if x r = i ∧ x s = j ∧ x t = l then
        finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
      else 0) =
      ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j *
        (S.record t k).matrix l l := by
  classical
  have hinner (k : K) :
      (∑ x : R → ι,
        if x r = i ∧ x s = j ∧ x t = l then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
        (S.weight k : ℂ) *
          ((S.record r k).matrix i i *
            (S.record s k).matrix j j *
            (S.record t k).matrix l l) := by
    let g : R → ι → ℂ := fun u a =>
      if u = r then
        if a = i then (S.record r k).matrix i i else 0
      else if u = s then
        if a = j then (S.record s k).matrix j j else 0
      else if u = t then
        if a = l then (S.record t k).matrix l l else 0
      else (S.record u k).matrix a a
    have hprod (x : R → ι) :
        (if x r = i ∧ x s = j ∧ x t = l then
          ∏ u, (S.record u k).matrix (x u) (x u)
        else 0) = ∏ u, g u (x u) := by
      by_cases hx : x r = i ∧ x s = j ∧ x t = l
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro u
        by_cases hur : u = r
        · subst u
          simp [g, hrs, hrt, hx.1]
        · by_cases hus : u = s
          · subst u
            simp [g, Ne.symm hrs, hst, hx.2.1]
          · by_cases hut : u = t
            · subst u
              simp [g, Ne.symm hrt, Ne.symm hst, hx.2.2]
            · simp [g, hur, hus, hut]
      · rw [if_neg hx]
        rcases not_and_or.mp hx with hri | hrest
        · have hz : g r (x r) = 0 := by simp [g, hri]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
        · rcases not_and_or.mp hrest with hsj | htl
          · have hz : g s (x s) = 0 := by
              simp [g, Ne.symm hrs, hsj]
            rw [Finset.prod_eq_zero (Finset.mem_univ s) hz]
          · have hz : g t (x t) = 0 := by
              simp [g, Ne.symm hrt, Ne.symm hst, htl]
            rw [Finset.prod_eq_zero (Finset.mem_univ t) hz]
    have hfactor (u : R) :
        (∑ a, g u a) =
          if u = r then (S.record r k).matrix i i
          else if u = s then (S.record s k).matrix j j
          else if u = t then (S.record t k).matrix l l else 1 := by
      by_cases hur : u = r
      · subst u
        simp [g]
      · by_cases hus : u = s
        · subst u
          simp [g, hrs, Ne.symm hrs]
        · by_cases hut : u = t
          · subst u
            simp [g, hrt, hst, Ne.symm hrt, Ne.symm hst]
          · have htrace := (S.record u k).trace_one
            simpa [g, hur, hus, hut, Matrix.trace] using htrace
    calc
      (∑ x : R → ι,
          if x r = i ∧ x s = j ∧ x t = l then
            finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if x r = i ∧ x s = j ∧ x t = l then
              ∏ u, (S.record u k).matrix (x u) (x u)
            else 0 := by
              simp only [finiteSpectrumBroadcastGlobalMatrix]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hcond : x r = i ∧ x s = j ∧ x t = l <;>
                simp [hcond]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ u, g u (x u) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) * ∏ u, ∑ a, g u a := by
            congr 1
            exact (Fintype.prod_sum
              (f := fun u a => g u a)).symm
      _ = (S.weight k : ℂ) *
          ((S.record r k).matrix i i *
            (S.record s k).matrix j j *
            (S.record t k).matrix l l) := by
              congr 1
              rw [Finset.prod_congr rfl (fun u _ => hfactor u)]
              let f : R → ℂ := fun u =>
                if u = r then (S.record r k).matrix i i
                else if u = s then (S.record s k).matrix j j
                else if u = t then (S.record t k).matrix l l else 1
              have hprod3 :
                  (∏ u, f u) =
                    (S.record r k).matrix i i *
                      (S.record s k).matrix j j *
                      (S.record t k).matrix l l := by
                rw [← Finset.prod_erase_mul Finset.univ f
                  (Finset.mem_univ r)]
                have hs_mem : s ∈ Finset.univ.erase r := by
                  simp [Ne.symm hrs]
                rw [← Finset.prod_erase_mul
                  (Finset.univ.erase r) f hs_mem]
                have ht_mem :
                    t ∈ (Finset.univ.erase r).erase s := by
                  simp [Ne.symm hrt, Ne.symm hst]
                have htail :
                    (∏ u ∈ (Finset.univ.erase r).erase s, f u) =
                      (S.record t k).matrix l l := by
                  rw [Finset.prod_eq_single t]
                  · simp [f, Ne.symm hrt, Ne.symm hst]
                  · intro u hu hut
                    have hus' : u ≠ s :=
                      (Finset.mem_erase.mp hu).1
                    have hur' : u ≠ r :=
                      (Finset.mem_erase.mp
                        (Finset.mem_erase.mp hu).2).1
                    simp [f, hur', hus', hut]
                  · intro hnot
                    exact (hnot ht_mem).elim
                rw [htail]
                simp only [f, if_neg (Ne.symm hrs), if_neg (Ne.symm hrt),
                  if_neg (Ne.symm hst), if_true]
                ring
              simpa [f] using hprod3
  calc
    (∑ k, ∑ x : R → ι,
        if x r = i ∧ x s = j ∧ x t = l then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
      ∑ k, ((S.weight k : ℂ) *
        ((S.record r k).matrix i i *
          (S.record s k).matrix j j *
          (S.record t k).matrix l l)) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hinner k
    _ = ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j *
        (S.record t k).matrix l l := by
          apply Finset.sum_congr rfl
          intro k hk
          ring


/-- The full two-fragment reduced matrix, obtained by tracing out the
pointer and every other fragment. The retained row coordinates are
fixed by the row pair, and the retained column coordinates are
inserted independently into the two distinct fragment slots. -/
def finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s : R) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q =>
    ∑ k, ∑ x : R → ι,
      if x r = p.1 ∧ x s = p.2 then
        finiteSpectrumBroadcastGlobalMatrix S
          (k, x) (k, Function.update (Function.update x r q.1) s q.2)
      else 0

/-- The complete (including off-diagonal entries) two-fragment
partial trace is the classical branch mixture of the tensor products
of the two conditional record density matrices.

**Assumptions:** finite branch, fragment, and local-coordinate types;
two distinct retained fragments; nonnegative normalized branch
weights; and trace-one finite mixed record density matrices. No
purity, rank-one support, or support-projector completeness is
required. The equality is for the full reduced matrix, not merely its
joint diagonal distribution. -/
theorem finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace_eq_tensor_product
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s : R) (hrs : r ≠ s) :
    finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace S r s =
      ∑ k, (S.weight k : ℂ) •
        (fun p q =>
          (S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2 q.2) := by
  classical
  ext p q
  simp only [finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hinner (k : K) :
      (∑ x : R → ι,
        if x r = p.1 ∧ x s = p.2 then
          finiteSpectrumBroadcastGlobalMatrix S
            (k, x) (k, Function.update (Function.update x r q.1) s q.2)
        else 0) =
        (S.weight k : ℂ) *
          ((S.record r k).matrix p.1 q.1 *
            (S.record s k).matrix p.2 q.2) := by
    let g : R → ι → ℂ := fun t a =>
      if t = r then
        if a = p.1 then (S.record r k).matrix p.1 q.1 else 0
      else if t = s then
        if a = p.2 then (S.record s k).matrix p.2 q.2 else 0
      else (S.record t k).matrix a a
    have hprod (x : R → ι) :
        (if x r = p.1 ∧ x s = p.2 then
          ∏ t, (S.record t k).matrix (x t)
            (Function.update (Function.update x r q.1) s q.2 t)
        else 0) = ∏ t, g t (x t) := by
      by_cases hx : x r = p.1 ∧ x s = p.2
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro t
        by_cases htr : t = r
        · subst t
          simp [g, hrs, Ne.symm hrs, hx.1]
        · by_cases hts : t = s
          · subst t
            simp [g, hrs, Ne.symm hrs, hx.2]
          · simp [g, htr, hts]
      · rw [if_neg hx]
        rcases not_and_or.mp hx with hri | hsj
        · have hz : g r (x r) = 0 := by simp [g, hri]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
        · have hz : g s (x s) = 0 := by
            simp [g, Ne.symm hrs, hsj]
          rw [Finset.prod_eq_zero (Finset.mem_univ s) hz]
    have hfactor (t : R) :
        (∑ a, g t a) =
          if t = r then (S.record r k).matrix p.1 q.1
          else if t = s then (S.record s k).matrix p.2 q.2 else 1 := by
      by_cases htr : t = r
      · subst t
        simp [g]
      · by_cases hts : t = s
        · subst t
          simp [g, hrs]
        · have htrace := (S.record t k).trace_one
          simpa [g, htr, hts, Matrix.trace] using htrace
    calc
      (∑ x : R → ι,
          if x r = p.1 ∧ x s = p.2 then
            finiteSpectrumBroadcastGlobalMatrix S
              (k, x) (k, Function.update (Function.update x r q.1) s q.2)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if x r = p.1 ∧ x s = p.2 then
              ∏ t, (S.record t k).matrix (x t)
                (Function.update (Function.update x r q.1) s q.2 t)
            else 0 := by
              simp only [finiteSpectrumBroadcastGlobalMatrix]
              calc
                _ = ∑ x : R → ι,
                    (S.weight k : ℂ) *
                      (if x r = p.1 ∧ x s = p.2 then
                        ∏ t, (S.record t k).matrix (x t)
                          (Function.update (Function.update x r q.1) s q.2 t)
                       else 0) := by
                         apply Finset.sum_congr rfl
                         intro x hx
                         by_cases hcond : x r = p.1 ∧ x s = p.2 <;>
                           simp [hcond]
                _ = _ := by rw [Finset.mul_sum]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ t, g t (x t) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) * ∏ t, ∑ a, g t a := by
            congr 1
            exact (Fintype.prod_sum (f := fun t a => g t a)).symm
      _ = (S.weight k : ℂ) *
          ((S.record r k).matrix p.1 q.1 *
            (S.record s k).matrix p.2 q.2) := by
              congr 1
              rw [Finset.prod_congr rfl (fun t _ => hfactor t)]
              have hprod2 :
                  (∏ t, if t = r then (S.record r k).matrix p.1 q.1
                    else if t = s then (S.record s k).matrix p.2 q.2 else 1) =
                    (S.record r k).matrix p.1 q.1 *
                      (S.record s k).matrix p.2 q.2 := by
                rw [← Finset.prod_erase_mul Finset.univ
                  (fun t => if t = r then (S.record r k).matrix p.1 q.1
                    else if t = s then (S.record s k).matrix p.2 q.2 else 1)
                  (Finset.mem_univ r)]
                have herase :
                    (∏ t ∈ Finset.univ.erase r,
                      if t = r then (S.record r k).matrix p.1 q.1
                      else if t = s then (S.record s k).matrix p.2 q.2 else 1) =
                      (S.record s k).matrix p.2 q.2 := by
                  have hs_mem : s ∈ Finset.univ.erase r := by
                    simp [Ne.symm hrs]
                  rw [Finset.prod_eq_single s]
                  · simp [Ne.symm hrs]
                  · intro t ht hts
                    have htr : t ≠ r := by
                      simpa using (Finset.mem_erase.mp ht).1
                    simp [htr, hts]
                  · intro hnot
                    exact (hnot hs_mem).elim
                rw [herase]
                simp [mul_comm]
              exact hprod2
  calc
    (∑ k, ∑ x : R → ι,
        if x r = p.1 ∧ x s = p.2 then
          finiteSpectrumBroadcastGlobalMatrix S
            (k, x) (k, Function.update (Function.update x r q.1) s q.2)
        else 0) =
      ∑ k, (S.weight k : ℂ) *
        ((S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2 q.2) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hinner k
    _ = (∑ k, (S.weight k : ℂ) •
        (fun p q =>
          (S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2 q.2)) p q := by
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]


/-- The full three-fragment reduced matrix, obtained by tracing out
the pointer and every other fragment. The retained row and column
coordinates are inserted independently into three pairwise distinct
fragment slots. -/
def finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s u : R) : Matrix (ι × ι × ι) (ι × ι × ι) ℂ :=
  fun p q =>
    ∑ k, ∑ x : R → ι,
      if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
        finiteSpectrumBroadcastGlobalMatrix S
          (k, x)
          (k, Function.update
            (Function.update (Function.update x r q.1) s q.2.1) u q.2.2)
      else 0

/-- The full three-fragment partial trace is the classical branch
mixture of tensor products of the three conditional record density
matrices. Unlike the joint-diagonal marginal formula, this identity
retains all off-diagonal coherences in all three fragments.

**Assumptions:** finite branch, fragment, and local-coordinate types;
three pairwise distinct retained fragments; the existing nonnegative
normalized branch weights; and trace-one finite mixed record states.
No purity, rank-one support, or support-projector completeness is
assumed. -/
theorem finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace_eq_tensor_product
    {K R : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s u : R) (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u) :
    finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace S r s u =
      ∑ k, (S.weight k : ℂ) •
        (fun p q =>
          (S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2.1 q.2.1 *
          (S.record u k).matrix p.2.2 q.2.2) := by
  classical
  ext p q
  simp only [finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hinner (k : K) :
      (∑ x : R → ι,
        if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
          finiteSpectrumBroadcastGlobalMatrix S
            (k, x)
            (k, Function.update
              (Function.update (Function.update x r q.1) s q.2.1) u q.2.2)
        else 0) =
        (S.weight k : ℂ) *
          ((S.record r k).matrix p.1 q.1 *
            (S.record s k).matrix p.2.1 q.2.1 *
            (S.record u k).matrix p.2.2 q.2.2) := by
    let g : R → ι → ℂ := fun v a =>
      if v = r then
        if a = p.1 then (S.record r k).matrix p.1 q.1 else 0
      else if v = s then
        if a = p.2.1 then (S.record s k).matrix p.2.1 q.2.1 else 0
      else if v = u then
        if a = p.2.2 then (S.record u k).matrix p.2.2 q.2.2 else 0
      else (S.record v k).matrix a a
    have hprod (x : R → ι) :
        (if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
          ∏ v, (S.record v k).matrix (x v)
            (Function.update
              (Function.update (Function.update x r q.1) s q.2.1) u q.2.2 v)
        else 0) = ∏ v, g v (x v) := by
      by_cases hx : x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro v
        by_cases hvr : v = r
        · subst v
          simp [g, hrs, Ne.symm hrs, hru, Ne.symm hru, hx.1]
        · by_cases hvs : v = s
          · subst v
            simp [g, hrs, Ne.symm hrs, hsu, Ne.symm hsu, hx.2.1]
          · by_cases hvu : v = u
            · subst v
              simp [g, hru, Ne.symm hru, hsu, Ne.symm hsu, hx.2.2]
            · simp [g, hvr, hvs, hvu]
      · rw [if_neg hx]
        rcases not_and_or.mp hx with hri | hrest
        · have hz : g r (x r) = 0 := by simp [g, hri]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
        · rcases not_and_or.mp hrest with hsj | hut
          · have hz : g s (x s) = 0 := by
              simp [g, Ne.symm hrs, hsj]
            rw [Finset.prod_eq_zero (Finset.mem_univ s) hz]
          · have hz : g u (x u) = 0 := by
              simp [g, Ne.symm hru, Ne.symm hsu, hut]
            rw [Finset.prod_eq_zero (Finset.mem_univ u) hz]
    have hfactor (v : R) :
        (∑ a, g v a) =
          if v = r then (S.record r k).matrix p.1 q.1
          else if v = s then (S.record s k).matrix p.2.1 q.2.1
          else if v = u then (S.record u k).matrix p.2.2 q.2.2 else 1 := by
      by_cases hvr : v = r
      · subst v
        simp [g, hrs, hru]
      · by_cases hvs : v = s
        · subst v
          simp [g, Ne.symm hrs, hsu]
        · by_cases hvu : v = u
          · subst v
            simp [g, Ne.symm hru, Ne.symm hsu]
          · have htrace := (S.record v k).trace_one
            simpa [g, hvr, hvs, hvu, Matrix.trace] using htrace
    have hprod3 :
        (∏ v, if v = r then (S.record r k).matrix p.1 q.1
          else if v = s then (S.record s k).matrix p.2.1 q.2.1
          else if v = u then (S.record u k).matrix p.2.2 q.2.2 else 1) =
          (S.record r k).matrix p.1 q.1 *
            (S.record s k).matrix p.2.1 q.2.1 *
            (S.record u k).matrix p.2.2 q.2.2 := by
      let f : R → ℂ := fun v =>
        if v = r then (S.record r k).matrix p.1 q.1
        else if v = s then (S.record s k).matrix p.2.1 q.2.1
        else if v = u then (S.record u k).matrix p.2.2 q.2.2 else 1
      have hrs_mem : s ∈ Finset.univ.erase r := by simp [Ne.symm hrs]
      have hru_mem : u ∈ (Finset.univ.erase r).erase s := by
        simp [Ne.symm hru, Ne.symm hsu]
      have hrest :
          ∏ v ∈ (Finset.univ.erase r).erase s, f v =
            (S.record u k).matrix p.2.2 q.2.2 := by
        rw [Finset.prod_eq_single u]
        · simp [f, Ne.symm hru, Ne.symm hsu]
        · intro v hv hvu
          have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
          have hvr : v ≠ r :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [f, hvr, hvs, hvu]
        · intro hnot
          exact (hnot hru_mem).elim
      rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ r)]
      rw [← Finset.prod_erase_mul (Finset.univ.erase r) f hrs_mem]
      have hfr : f r = (S.record r k).matrix p.1 q.1 := by
        simp [f, hrs, hru]
      have hfs : f s = (S.record s k).matrix p.2.1 q.2.1 := by
        simp [f, Ne.symm hrs, hsu]
      rw [hfr, hfs, hrest]
      ring
    calc
      (∑ x : R → ι,
          if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
            finiteSpectrumBroadcastGlobalMatrix S
              (k, x)
              (k, Function.update
                (Function.update (Function.update x r q.1) s q.2.1) u q.2.2)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
              ∏ v, (S.record v k).matrix (x v)
                (Function.update
                  (Function.update (Function.update x r q.1) s q.2.1) u q.2.2 v)
            else 0 := by
              simp only [finiteSpectrumBroadcastGlobalMatrix]
              calc
                _ = ∑ x : R → ι,
                    (S.weight k : ℂ) *
                      (if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
                        ∏ v, (S.record v k).matrix (x v)
                          (Function.update
                            (Function.update (Function.update x r q.1) s q.2.1) u q.2.2 v)
                       else 0) := by
                         apply Finset.sum_congr rfl
                         intro x hx
                         by_cases hcond : x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 <;>
                           simp [hcond]
                _ = _ := by rw [Finset.mul_sum]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ v, g v (x v) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) * ∏ v, ∑ a, g v a := by
            congr 1
            exact (Fintype.prod_sum (f := fun v a => g v a)).symm
      _ = (S.weight k : ℂ) *
          ((S.record r k).matrix p.1 q.1 *
            (S.record s k).matrix p.2.1 q.2.1 *
            (S.record u k).matrix p.2.2 q.2.2) := by
              congr 1
              rw [Finset.prod_congr rfl (fun v _ => hfactor v)]
              rw [hprod3]
  calc
    (∑ k, ∑ x : R → ι,
        if x r = p.1 ∧ x s = p.2.1 ∧ x u = p.2.2 then
          finiteSpectrumBroadcastGlobalMatrix S
            (k, x)
            (k, Function.update
              (Function.update (Function.update x r q.1) s q.2.1) u q.2.2)
        else 0) =
      ∑ k, (S.weight k : ℂ) *
        ((S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2.1 q.2.1 *
          (S.record u k).matrix p.2.2 q.2.2) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hinner k
    _ = (∑ k, (S.weight k : ℂ) •
        (fun p q =>
          (S.record r k).matrix p.1 q.1 *
          (S.record s k).matrix p.2.1 q.2.1 *
          (S.record u k).matrix p.2.2 q.2.2)) p q := by
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end


/-- Marginal consistency of the finite three-fragment joint diagonal:
summing over the third retained fragment's local coordinate recovers
the two-fragment joint diagonal marginal.

**Assumptions:** a finite spectrum-broadcast density data structure,
three pairwise distinct fragment labels, and finite local coordinates.
The trace-one condition on the third fragment's conditional density
matrix is used to perform the marginalization. No purity or
rank-one-support assumption is required. -/
theorem finiteSpectrumBroadcastGlobalMatrix_threeFragmentJointDiagonal_marginalize
    {ι K R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (r s t : R) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (i j : ι) :
    (∑ l : ι, ∑ k, ∑ x : R → ι,
      if x r = i ∧ x s = j ∧ x t = l then
        finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
      else 0) =
      ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j := by
  classical
  rw [Finset.sum_congr rfl (fun l _ =>
    finiteSpectrumBroadcastGlobalMatrix_threeFragmentJointDiagonal
      S r s t hrs hrt hst i j l)]
  calc
    (∑ l : ι, ∑ k,
        (S.weight k : ℂ) *
          (S.record r k).matrix i i *
          (S.record s k).matrix j j *
          (S.record t k).matrix l l) =
      ∑ k, ∑ l : ι,
        (S.weight k : ℂ) *
          (S.record r k).matrix i i *
          (S.record s k).matrix j j *
          (S.record t k).matrix l l := by
            rw [Finset.sum_comm]
    _ = ∑ k,
        ((S.weight k : ℂ) *
          (S.record r k).matrix i i *
          (S.record s k).matrix j j) *
          (∑ l : ι, (S.record t k).matrix l l) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← Finset.mul_sum]
    _ = ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j := by
          apply Finset.sum_congr rfl
          intro k hk
          have htrace :
              (∑ l : ι, (S.record t k).matrix l l) = 1 := by
            simpa [Matrix.trace] using (S.record t k).trace_one
          rw [htrace, mul_one]
    _ = ∑ k, (S.weight k : ℂ) *
        (S.record r k).matrix i i *
        (S.record s k).matrix j j := rfl


/-- Joint diagonal law for an arbitrary selected finite family of
spectrum-broadcast fragments. Fixing the outcome on each fragment in
a finite set T and summing over all unobserved fragment coordinates
gives, branch by branch, the product of the selected conditional
diagonal probabilities. Averaging this product over the classical
branch weights gives the global joint outcome probability.

**Assumptions:** finite branch, fragment, and local-coordinate types;
the normalized nonnegative branch weights and trace-one mixed record
states packaged in FiniteSpectrumBroadcastDensityData; an arbitrary
finite selected fragment set T and an arbitrary outcome assignment.
No nonemptiness of T, purity, rank-one support, or completeness of
the support projectors is required. The result is a finite diagonal
marginal identity; it makes no independence claim after averaging
over the shared branch. -/
theorem finiteSpectrumBroadcastGlobalMatrix_finiteFragmentJointDiagonal
    {ι K R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (T : Finset R) (a : R → ι) :
    (∑ k, ∑ x : R → ι,
      if ∀ r, r ∈ T → x r = a r then
        finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
      else 0) =
      ∑ k, (S.weight k : ℂ) *
        ∏ r, if r ∈ T then
          (S.record r k).matrix (a r) (a r) else 1 := by
  classical
  have hinner (k : K) :
      (∑ x : R → ι,
        if ∀ r, r ∈ T → x r = a r then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
        (S.weight k : ℂ) *
          ∏ r, if r ∈ T then
            (S.record r k).matrix (a r) (a r) else 1 := by
    let g : R → ι → ℂ := fun t b =>
      if t ∈ T then
        if b = a t then (S.record t k).matrix (a t) (a t) else 0
      else (S.record t k).matrix b b
    have hprod (x : R → ι) :
        (if ∀ r, r ∈ T → x r = a r then
          ∏ r, (S.record r k).matrix (x r) (x r)
        else 0) = ∏ r, g r (x r) := by
      by_cases hx : ∀ r, r ∈ T → x r = a r
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro r
        by_cases hr : r ∈ T
        · have hxr := hx r hr
          simp [g, hr, hxr]
        · simp [g, hr]
      · rw [if_neg hx]
        push_neg at hx
        obtain ⟨r, hr, hxr⟩ := hx
        have hz : g r (x r) = 0 := by
          simp [g, hr, hxr]
        rw [Finset.prod_eq_zero (Finset.mem_univ r) hz]
    have hfactor (r : R) :
        (∑ b, g r b) =
          if r ∈ T then (S.record r k).matrix (a r) (a r) else 1 := by
      by_cases hr : r ∈ T
      · simp [g, hr]
      · have htrace := (S.record r k).trace_one
        simpa [g, hr, Matrix.trace] using htrace
    calc
      (∑ x : R → ι,
          if ∀ r, r ∈ T → x r = a r then
            finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if ∀ r, r ∈ T → x r = a r then
              ∏ r, (S.record r k).matrix (x r) (x r)
            else 0 := by
              simp only [finiteSpectrumBroadcastGlobalMatrix]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hcond : ∀ r, r ∈ T → x r = a r <;>
                simp [hcond]
      _ = (S.weight k : ℂ) *
          ∑ x : R → ι, ∏ r, g r (x r) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) *
          ∏ r, ∑ b, g r b := by
            congr 1
            exact (Fintype.prod_sum
              (f := fun r b => g r b)).symm
      _ = (S.weight k : ℂ) *
          ∏ r, (if r ∈ T then
            (S.record r k).matrix (a r) (a r) else 1) := by
            congr 1
            apply Fintype.prod_congr
            intro r
            exact hfactor r
  calc
    (∑ k, ∑ x : R → ι,
        if ∀ r, r ∈ T → x r = a r then
          finiteSpectrumBroadcastGlobalMatrix S (k, x) (k, x)
        else 0) =
      ∑ k, (S.weight k : ℂ) *
        ∏ r, if r ∈ T then
          (S.record r k).matrix (a r) (a r) else 1 := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hinner k


/-- The full reduced matrix on an arbitrary finite selected family of
spectrum-broadcast fragments, obtained by tracing out the pointer and
all unselected fragments. The row assignment is fixed on the selected
fragments, while the column assignment is inserted independently there.

This is a finite matrix partial trace, with the retained tensor
coordinates represented by functions on the selected subtype. -/
noncomputable def finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : Type*}
    [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (T : Finset R) :
    Matrix ({r // r ∈ T} → ι) ({r // r ∈ T} → ι) ℂ :=
  fun p q =>
    ∑ k, ∑ x : R → ι,
      if ∀ r : {r // r ∈ T}, x r.1 = p r then
        finiteSpectrumBroadcastGlobalMatrix S
          (k, x)
          (k, fun r => if hr : r ∈ T then q ⟨r, hr⟩ else x r)
      else 0

/-- For any finite selected set of fragments, the complete reduced
matrix (including off-diagonal coherences) is the branch-weighted
mixture of tensor products of the selected conditional record
density matrices.

**Assumptions:** finite pointer, fragment, and local-coordinate types;
the normalized nonnegative branch weights and trace-one mixed record
states packaged in `FiniteSpectrumBroadcastDensityData`; and an
arbitrary finite selected fragment set. No nonemptiness of the selected
set, purity, rank-one support, or support-projector completeness is
required.

**Scope:** this is an exact finite-dimensional partial-trace identity.
It identifies the retained multi-fragment state as a mixture of
branchwise tensor-product matrices. It does not assert statistical
independence after averaging over the shared classical branch, and it
does not claim an infinite-dimensional result. -/
theorem finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace_eq_tensor_product
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : Type*}
    [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    (S : FiniteSpectrumBroadcastDensityData (ι := ι) K R)
    (T : Finset R) :
    finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace S T =
      ∑ k, (S.weight k : ℂ) •
        (fun p q =>
          ∏ r : R, if hr : r ∈ T then
            (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
          else 1) := by
  classical
  ext p q
  simp only [finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace,
    finiteSpectrumBroadcastGlobalMatrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hinner (k : K) :
      (∑ x : R → ι,
        if ∀ r : {r // r ∈ T}, x r.1 = p r then
          (S.weight k : ℂ) *
            ∏ r, (S.record r k).matrix (x r)
              (if hr : r ∈ T then q ⟨r, hr⟩ else x r)
        else 0) =
        (S.weight k : ℂ) *
          ∏ r : R, if hr : r ∈ T then
            (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
          else 1 := by
    let g : R → ι → ℂ := fun t b =>
      if ht : t ∈ T then
        if b = p ⟨t, ht⟩ then
          (S.record t k).matrix (p ⟨t, ht⟩) (q ⟨t, ht⟩)
        else 0
      else (S.record t k).matrix b b
    have hprod (x : R → ι) :
        (if ∀ r : {r // r ∈ T}, x r.1 = p r then
          ∏ r, (S.record r k).matrix (x r)
            (if hr : r ∈ T then q ⟨r, hr⟩ else x r)
        else 0) = ∏ r, g r (x r) := by
      by_cases hx : ∀ r : {r // r ∈ T}, x r.1 = p r
      · rw [if_pos hx]
        apply Fintype.prod_congr
        intro r
        by_cases hr : r ∈ T
        · have hxr : x r = p ⟨r, hr⟩ := hx ⟨r, hr⟩
          simp [g, hr, hxr]
        · simp [g, hr]
      · rw [if_neg hx]
        push_neg at hx
        obtain ⟨r, hxr⟩ := hx
        have hz : g r.1 (x r.1) = 0 := by
          simp [g, r.2, hxr]
        rw [Finset.prod_eq_zero (Finset.mem_univ r.1) hz]
    have hfactor (r : R) :
        (∑ b, g r b) =
          if hr : r ∈ T then
            (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
          else 1 := by
      by_cases hr : r ∈ T
      · simp [g, hr]
      · have htrace := (S.record r k).trace_one
        simpa [g, hr, Matrix.trace] using htrace
    calc
      (∑ x : R → ι,
          if ∀ r : {r // r ∈ T}, x r.1 = p r then
            (S.weight k : ℂ) *
              ∏ r, (S.record r k).matrix (x r)
                (if hr : r ∈ T then q ⟨r, hr⟩ else x r)
          else 0) =
        (S.weight k : ℂ) *
          ∑ x : R → ι,
            if ∀ r : {r // r ∈ T}, x r.1 = p r then
              ∏ r, (S.record r k).matrix (x r)
                (if hr : r ∈ T then q ⟨r, hr⟩ else x r)
            else 0 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hcond : ∀ r : {r // r ∈ T}, x r.1 = p r <;>
                simp [hcond]
      _ = (S.weight k : ℂ) * ∑ x : R → ι, ∏ r, g r (x r) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            exact hprod x
      _ = (S.weight k : ℂ) * ∏ r, ∑ b, g r b := by
            congr 1
            exact (Fintype.prod_sum (f := fun r b => g r b)).symm
      _ = (S.weight k : ℂ) *
          ∏ r : R, if hr : r ∈ T then
            (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
          else 1 := by
              congr 1
              apply Fintype.prod_congr
              intro r
              exact hfactor r
  calc
    (∑ k, ∑ x : R → ι,
        if ∀ r : {r // r ∈ T}, x r.1 = p r then
          (S.weight k : ℂ) *
            ∏ r, (S.record r k).matrix (x r)
              (if hr : r ∈ T then q ⟨r, hr⟩ else x r)
        else 0) =
      ∑ k, (S.weight k : ℂ) *
        ∏ r : R, if hr : r ∈ T then
          (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
        else 1 := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hinner k
    _ = (∑ k, (S.weight k : ℂ) •
          (fun p q =>
            ∏ r : R, if hr : r ∈ T then
              (S.record r k).matrix (p ⟨r, hr⟩) (q ⟨r, hr⟩)
            else 1)) p q := by
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end CRPCRD
