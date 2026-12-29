import Mathlib
import CRPCRD.FiniteGeneralMixedInstrument

/-!
# Finite pure branching and mixed spectrum-broadcast extensions

The pure result is the finite-dimensional form of Proposition 8.29.
There is one retained fragment (which may itself be a composite of
several retained fragments) and one discarded fragment. The retained
and discarded record vectors are normalized; the discarded records
are pairwise orthogonal. The partial trace is defined by summing the
discarded diagonal coordinate.

The mixed extension is deliberately separate. It is a finite classical
mixture of pure branching inputs with common retained record vectors.
This common-record condition prevents correlations in the mixing
variable from turning the retained product record into a correlated
non-product state.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {K H D : Type*}
variable [Fintype K] [DecidableEq K]
variable [Fintype H] [DecidableEq H]
variable [Fintype D] [DecidableEq D]

/-- A rank-one outer product is positive semidefinite. -/
private theorem finiteBranchingOuterProduct_posSemidef
    {E : Type*} [Fintype E] (v : E → ℂ) :
    Matrix.PosSemidef (Matrix.vecMulVec v (star v)) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [Matrix.vecMulVec, Matrix.conjTranspose_apply, star_mul,
      mul_comm]
  · intro x
    let z : ℂ := ∑ i, star (v i) * x i
    have hquad :
        dotProduct (star x)
          ((Matrix.vecMulVec v (star v)) *ᵥ x) = star z * z := by
      simp [z, Matrix.vecMulVec, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul, map_sum, star_mul,
        mul_assoc, mul_left_comm, mul_comm]
      rw [Finset.sum_comm]
    rw [hquad]
    exact star_mul_self_nonneg z

/-- Finite pure branching data. The retained space H may represent a
tensor product of several retained fragments after a finite basis
identification. -/
structure FinitePureBranchingData where
  coefficient : K → ℂ
  coefficient_normalized : ∑ k, Complex.normSq (coefficient k) = 1
  retainedRecord : K → H → ℂ
  retained_normalized : ∀ k,
    dotProduct (star (retainedRecord k)) (retainedRecord k) = 1
  discardedRecord : K → D → ℂ
  discarded_gram : ∀ k l,
    dotProduct (star (discardedRecord l)) (discardedRecord k) =
      if k = l then 1 else 0

/-- Pure rank-one density matrix of one retained record. -/
def finitePureRetainedRecordMatrix
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) : Matrix H H ℂ :=
  Matrix.vecMulVec (P.retainedRecord k) (star (P.retainedRecord k))

/-- The retained pure record is a density matrix; positivity is
derived from its vector and trace one from vector normalization. -/
def finitePureRetainedRecordDensity
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) : FiniteGeneralDensityState H where
  matrix := finitePureRetainedRecordMatrix P k
  positive := finiteBranchingOuterProduct_posSemidef _
  trace_one := by
    have hn := P.retained_normalized k
    have hcomm : ∑ x, P.retainedRecord k x * star (P.retainedRecord k x) =
        ∑ x, star (P.retainedRecord k x) * P.retainedRecord k x := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    simpa [finitePureRetainedRecordMatrix, Matrix.trace,
      Matrix.vecMulVec, dotProduct] using hcomm.trans hn

/-- Pure rank-one density matrix of one discarded record. -/
def finitePureDiscardedRecordMatrix
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) : Matrix D D ℂ :=
  Matrix.vecMulVec (P.discardedRecord k) (star (P.discardedRecord k))

/-- The discarded record is itself a normalized pure density state. -/
def finitePureDiscardedRecordDensity
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) : FiniteGeneralDensityState D where
  matrix := finitePureDiscardedRecordMatrix P k
  positive := finiteBranchingOuterProduct_posSemidef _
  trace_one := by
    have hn := P.discarded_gram k k
    have hcomm : ∑ x, P.discardedRecord k x * star (P.discardedRecord k x) =
        ∑ x, star (P.discardedRecord k x) * P.discardedRecord k x := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    simpa [finitePureDiscardedRecordMatrix, Matrix.trace,
      Matrix.vecMulVec, dotProduct] using hcomm.trans hn

/-- The full pure branching amplitude on pointer × retained ×
discarded coordinates. -/
def finitePureBranchingAmplitude
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) (x : H) (z : D) : ℂ :=
  P.coefficient k * P.retainedRecord k x * P.discardedRecord k z

/-- The full pre-trace pure-state density matrix. -/
def finitePureBranchingGlobalMatrix
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    Matrix ((K × H) × D) ((K × H) × D) ℂ :=
  Matrix.vecMulVec
    (fun a => finitePureBranchingAmplitude P a.1.1 a.1.2 a.2)
    (star fun a => finitePureBranchingAmplitude P a.1.1 a.1.2 a.2)

/-- Partial trace over the discarded fragment: sum the diagonal
discarded-coordinate matrix entries. -/
def finitePartialTraceDiscarded
    (M : Matrix ((K × H) × D) ((K × H) × D) ℂ) :
    Matrix (K × H) (K × H) ℂ :=
  fun a b => ∑ z, M ((a.1, a.2), z) ((b.1, b.2), z)

/-- A branch vector embedded in its pointer sector of the retained
system. -/
def finitePureRetainedBranchVector
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) : K × H → ℂ :=
  fun a => if a.1 = k then P.coefficient k * P.retainedRecord k a.2 else 0

/-- The trace of a rank-one outer product is its vector norm
squared, expressed as a dot product. -/
private theorem finiteBranching_trace_vecMulVec
    {E : Type*} [Fintype E] (v : E → ℂ) :
    Matrix.trace (Matrix.vecMulVec v (star v)) =
      dotProduct (star v) v := by
  simp [Matrix.trace, Matrix.vecMulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The pointer-retained branch vector has squared norm equal to
the branch weight, because the retained record is normalized. -/
private theorem finitePureRetainedBranchVector_norm
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (k : K) :
    dotProduct (star (finitePureRetainedBranchVector P k))
      (finitePureRetainedBranchVector P k) =
        Complex.normSq (P.coefficient k) := by
  classical
  simp [finitePureRetainedBranchVector, dotProduct,
    Fintype.sum_prod_type, Finset.sum_ite_eq',
    mul_assoc, mul_left_comm, mul_comm]
  have hret :
      (∑ x, P.retainedRecord k x *
        star (P.retainedRecord k x)) = 1 := by
    simpa [dotProduct, mul_comm] using P.retained_normalized k
  calc
    (∑ x, P.coefficient k *
      (P.retainedRecord k x *
        (star (P.coefficient k) * star (P.retainedRecord k x)))) =
      ∑ x, (P.coefficient k * star (P.coefficient k)) *
        (P.retainedRecord k x * star (P.retainedRecord k x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = (P.coefficient k * star (P.coefficient k)) *
        ∑ x, P.retainedRecord k x * star (P.retainedRecord k x) := by
          rw [← Finset.mul_sum]
    _ = Complex.normSq (P.coefficient k) := by
          rw [hret]
          simp [Complex.normSq_eq_conj_mul_self, mul_comm]

/-- The reduced state after discarding the orthogonal record fragment.
It is written as a sum of rank-one branch matrices. -/
def finitePureSpectrumBroadcastMatrix
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    Matrix (K × H) (K × H) ℂ :=
  ∑ k, Matrix.vecMulVec
    (finitePureRetainedBranchVector P k)
    (star (finitePureRetainedBranchVector P k))

private theorem finitePureSpectrumBroadcastMatrix_entry
    (P : FinitePureBranchingData (K := K) (H := H) (D := D))
    (a b : K × H) :
    finitePureSpectrumBroadcastMatrix P a b =
      if a.1 = b.1 then
        P.coefficient a.1 * P.retainedRecord a.1 a.2 *
          star (P.coefficient b.1 * P.retainedRecord b.1 b.2)
      else 0 := by
  classical
  unfold finitePureSpectrumBroadcastMatrix
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply,
    finitePureRetainedBranchVector]
  by_cases hab : a.1 = b.1
  · rw [Finset.sum_eq_single a.1]
    · simp [finitePureRetainedBranchVector, hab]
    · intro k hk hne
      have hne' : a.1 ≠ k := fun h => hne h.symm
      simp [finitePureRetainedBranchVector, hne']
    · simp
  · simp only [if_neg hab]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hak : a.1 = k
    · subst k
      have hba : b.1 ≠ a.1 := fun h => hab h.symm
      simp [finitePureRetainedBranchVector, hba]
    · simp [finitePureRetainedBranchVector, hak]

/-- The partial trace of the full branching pure state is exactly the
finite spectrum-broadcast matrix. The discarded-fragment Gram
orthogonality removes all k ≠ l coherences. -/
theorem finitePureBranching_partialTrace_eq_spectrumBroadcast
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    finitePartialTraceDiscarded (finitePureBranchingGlobalMatrix P) =
      finitePureSpectrumBroadcastMatrix P := by
  classical
  ext a b
  have hgram :
      (∑ z, P.discardedRecord a.1 z *
        star (P.discardedRecord b.1 z)) =
        if a.1 = b.1 then 1 else 0 := by
    simpa [dotProduct, mul_comm] using P.discarded_gram a.1 b.1
  let c : ℂ := P.coefficient a.1 * P.retainedRecord a.1 a.2 *
    star (P.coefficient b.1 * P.retainedRecord b.1 b.2)
  have hleft :
      (∑ z, finitePureBranchingAmplitude P a.1 a.2 z *
        star (finitePureBranchingAmplitude P b.1 b.2 z)) =
      c * (∑ z, P.discardedRecord a.1 z *
        star (P.discardedRecord b.1 z)) := by
    calc
      (∑ z, finitePureBranchingAmplitude P a.1 a.2 z *
          star (finitePureBranchingAmplitude P b.1 b.2 z)) =
        ∑ z, c * (P.discardedRecord a.1 z *
          star (P.discardedRecord b.1 z)) := by
            apply Finset.sum_congr rfl
            intro z hz
            simp only [c, finitePureBranchingAmplitude, star_mul]
            ring
      _ = c * (∑ z, P.discardedRecord a.1 z *
          star (P.discardedRecord b.1 z)) := by
            rw [Finset.mul_sum]
  have hright :
      finitePureSpectrumBroadcastMatrix P a b =
        if a.1 = b.1 then
          P.coefficient a.1 * P.retainedRecord a.1 a.2 *
            star (P.coefficient b.1 * P.retainedRecord b.1 b.2)
        else 0 :=
    finitePureSpectrumBroadcastMatrix_entry P a b
  change (∑ z, finitePureBranchingAmplitude P a.1 a.2 z *
      star (finitePureBranchingAmplitude P b.1 b.2 z)) =
    finitePureSpectrumBroadcastMatrix P a b
  rw [hleft, hgram, hright]
  by_cases hab : a.1 = b.1 <;> simp [hab, c]

/-- The finite reduced spectrum-broadcast matrix is positive
semidefinite, derived as a finite sum of rank-one positive matrices. -/
theorem finitePureSpectrumBroadcast_positive
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    Matrix.PosSemidef (finitePureSpectrumBroadcastMatrix P) := by
  classical
  have hsum : ∀ s : Finset K,
      Matrix.PosSemidef
        (∑ k ∈ s, Matrix.vecMulVec
          (finitePureRetainedBranchVector P k)
          (star (finitePureRetainedBranchVector P k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert k s hks ih =>
        rw [Finset.sum_insert hks]
        exact Matrix.PosSemidef.add
          (finiteBranchingOuterProduct_posSemidef _)
          ih
  simpa [finitePureSpectrumBroadcastMatrix] using hsum Finset.univ

/-- The reduced spectrum-broadcast matrix has trace one. This is
derived from the normalized branch amplitudes and normalized retained
record vectors, not assumed as a global-state field. -/
theorem finitePureSpectrumBroadcast_trace_one
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    Matrix.trace (finitePureSpectrumBroadcastMatrix P) = 1 := by
  classical
  rw [finitePureSpectrumBroadcastMatrix, Matrix.trace_sum]
  simp_rw [finiteBranching_trace_vecMulVec,
    finitePureRetainedBranchVector_norm]
  exact_mod_cast P.coefficient_normalized

/-- The reduced state is a finite density matrix, with positivity and
normalization proved from the branch and local record vectors. -/
def finitePureSpectrumBroadcastDensity
    (P : FinitePureBranchingData (K := K) (H := H) (D := D)) :
    FiniteGeneralDensityState (K × H) where
  matrix := finitePureSpectrumBroadcastMatrix P
  positive := finitePureSpectrumBroadcast_positive P
  trace_one := finitePureSpectrumBroadcast_trace_one P

/-- Finite classical mixture of pure branching inputs. All components
share the same retained branch records; each component may have its
own normalized amplitudes and orthogonal discarded records. -/
structure FiniteMixedBranchingExtension
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ] where
  weight : Λ → ℝ
  weight_nonneg : ∀ ℓ, 0 ≤ weight ℓ
  weight_normalized : ∑ ℓ, weight ℓ = 1
  component : Λ → FinitePureBranchingData (K := K) (H := H) (D := D)
  retainedRecord : K → H → ℂ
  component_retained : ∀ ℓ k x,
    (component ℓ).retainedRecord k x = retainedRecord k x

/-- The pre-trace mixed state is the convex mixture of the component
pure branching states. -/
def finiteMixedBranchingGlobalMatrix
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    Matrix ((K × H) × D) ((K × H) × D) ℂ :=
  ∑ ℓ, (M.weight ℓ : ℂ) •
    finitePureBranchingGlobalMatrix (M.component ℓ)

/-- The partial trace of a finite matrix mixture is defined
componentwise, preserving the classical mixture weights. -/
def finiteMixedPartialTraceDiscarded
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    Matrix (K × H) (K × H) ℂ :=
  finitePartialTraceDiscarded (finiteMixedBranchingGlobalMatrix M)

/-- The mixed reduced state is the convex mixture of the pure
spectrum-broadcast outputs. -/
def finiteMixedSpectrumBroadcastMatrix
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    Matrix (K × H) (K × H) ℂ :=
  ∑ ℓ, (M.weight ℓ : ℂ) •
    finitePureSpectrumBroadcastMatrix (M.component ℓ)

/-- The mixed partial trace is the corresponding convex mixture of
the pure spectrum-broadcast states. -/
theorem finiteMixedBranching_partialTrace_eq_spectrumBroadcast
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    finiteMixedPartialTraceDiscarded M =
      finiteMixedSpectrumBroadcastMatrix M := by
  classical
  ext a b
  simp only [finiteMixedPartialTraceDiscarded, finitePartialTraceDiscarded,
    finiteMixedBranchingGlobalMatrix, finiteMixedSpectrumBroadcastMatrix,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hentry :
      (∑ z, finitePureBranchingGlobalMatrix (M.component ℓ)
        ((a.1, a.2), z) ((b.1, b.2), z)) =
        finitePureSpectrumBroadcastMatrix (M.component ℓ) a b := by
    simpa [finitePartialTraceDiscarded] using
      congrArg (fun X : Matrix (K × H) (K × H) ℂ => X a b)
        (finitePureBranching_partialTrace_eq_spectrumBroadcast
          (M.component ℓ))
  calc
    (∑ z, (M.weight ℓ : ℂ) *
        finitePureBranchingGlobalMatrix (M.component ℓ)
          ((a.1, a.2), z) ((b.1, b.2), z)) =
      (M.weight ℓ : ℂ) *
        (∑ z, finitePureBranchingGlobalMatrix (M.component ℓ)
          ((a.1, a.2), z) ((b.1, b.2), z)) := by
            rw [← Finset.mul_sum]
    _ = (M.weight ℓ : ℂ) *
        finitePureSpectrumBroadcastMatrix (M.component ℓ) a b := by
          rw [hentry]



/-- A finite classical mixture of pure branching inputs with no
cross-component identification of retained records. Each component
has its own normalized retained and discarded records. -/
structure FiniteUnrestrictedMixedBranchingData
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ] where
  weight : Λ → ℝ
  weight_nonneg : ∀ ℓ, 0 ≤ weight ℓ
  weight_normalized : ∑ ℓ, weight ℓ = 1
  component : Λ → FinitePureBranchingData (K := K) (H := H) (D := D)

/-- The global matrix of an unrestricted finite classical mixture
of pure branching components. -/
def finiteUnrestrictedMixedBranchingGlobalMatrix
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix ((K × H) × D) ((K × H) × D) ℂ :=
  ∑ ℓ, (M.weight ℓ : ℂ) •
    finitePureBranchingGlobalMatrix (M.component ℓ)

/-- The reduced matrix of an unrestricted finite mixture, defined
as the sum of its componentwise pure reductions. -/
def finiteUnrestrictedMixedBranchingReducedMatrix
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix (K × H) (K × H) ℂ :=
  ∑ ℓ, (M.weight ℓ : ℂ) •
    finitePureSpectrumBroadcastMatrix (M.component ℓ)

/-- Partial trace commutes with an arbitrary finite classical mixture
of pure branching inputs. Unlike the common-record extension above,
the retained record may depend on the mixture component. -/
theorem finiteUnrestrictedMixedBranching_partialTrace_eq_mixture
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    finitePartialTraceDiscarded
      (finiteUnrestrictedMixedBranchingGlobalMatrix M) =
        finiteUnrestrictedMixedBranchingReducedMatrix M := by
  classical
  ext a b
  simp only [finitePartialTraceDiscarded,
    finiteUnrestrictedMixedBranchingGlobalMatrix,
    finiteUnrestrictedMixedBranchingReducedMatrix,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hentry :
      (∑ z, finitePureBranchingGlobalMatrix (M.component ℓ)
        ((a.1, a.2), z) ((b.1, b.2), z)) =
        finitePureSpectrumBroadcastMatrix (M.component ℓ) a b := by
    simpa [finitePartialTraceDiscarded] using
      congrArg (fun X : Matrix (K × H) (K × H) ℂ => X a b)
        (finitePureBranching_partialTrace_eq_spectrumBroadcast
          (M.component ℓ))
  calc
    (∑ z, (M.weight ℓ : ℂ) *
        finitePureBranchingGlobalMatrix (M.component ℓ)
          ((a.1, a.2), z) ((b.1, b.2), z)) =
      (M.weight ℓ : ℂ) *
        (∑ z, finitePureBranchingGlobalMatrix (M.component ℓ)
          ((a.1, a.2), z) ((b.1, b.2), z)) := by
            rw [← Finset.mul_sum]
    _ = (M.weight ℓ : ℂ) *
        finitePureSpectrumBroadcastMatrix (M.component ℓ) a b := by
          rw [hentry]

/-- Entrywise form of the reduced unrestricted mixture: distinct
pointer sectors have zero coherence, while within one sector the
retained-record matrix is averaged component by component. -/
theorem finiteUnrestrictedMixedBranchingReducedMatrix_entry
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ)
    (a b : K × H) :
    finiteUnrestrictedMixedBranchingReducedMatrix M a b =
      if a.1 = b.1 then
        ∑ ℓ, (M.weight ℓ : ℂ) *
          Complex.normSq ((M.component ℓ).coefficient a.1) *
          (M.component ℓ).retainedRecord a.1 a.2 *
          star ((M.component ℓ).retainedRecord b.1 b.2)
      else 0 := by
  classical
  by_cases hab : a.1 = b.1
  · simp only [finiteUnrestrictedMixedBranchingReducedMatrix,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, if_pos hab]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [finitePureSpectrumBroadcastMatrix_entry]
    simp only [if_pos hab]
    rw [← hab]
    simp only [star_mul]
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [RCLike.star_def]
    ring
  · simp only [finiteUnrestrictedMixedBranchingReducedMatrix,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, if_neg hab]
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    have h := finitePureSpectrumBroadcastMatrix_entry
      (M.component ℓ) a b
    rw [if_neg hab] at h
    rw [h]
    simp

/-- The reduced unrestricted mixture is a normalized finite density
matrix; no common retained-record hypothesis is needed. -/
theorem finiteUnrestrictedMixedBranchingReducedMatrix_positive
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix.PosSemidef (finiteUnrestrictedMixedBranchingReducedMatrix M) := by
  classical
  have hsum : ∀ s : Finset Λ,
      Matrix.PosSemidef
        (∑ ℓ ∈ s, (M.weight ℓ : ℂ) •
          finitePureSpectrumBroadcastMatrix (M.component ℓ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert ℓ s hℓ ih =>
        rw [Finset.sum_insert hℓ]
        exact Matrix.PosSemidef.add
          (finitePosSemidef_ofReal_smul _
            (finitePureSpectrumBroadcast_positive (M.component ℓ))
            (M.weight ℓ) (M.weight_nonneg ℓ))
          ih
  simpa [finiteUnrestrictedMixedBranchingReducedMatrix] using
    hsum Finset.univ

theorem finiteUnrestrictedMixedBranchingReducedMatrix_trace_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix.trace (finiteUnrestrictedMixedBranchingReducedMatrix M) = 1 := by
  classical
  rw [finiteUnrestrictedMixedBranchingReducedMatrix, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, finitePureSpectrumBroadcast_trace_one]
  simp only [smul_eq_mul, mul_one]
  exact_mod_cast M.weight_normalized

/-- Density-state packaging for the unrestricted finite mixture. -/
def finiteUnrestrictedMixedBranchingDensity
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    FiniteGeneralDensityState (K × H) where
  matrix := finiteUnrestrictedMixedBranchingReducedMatrix M
  positive := finiteUnrestrictedMixedBranchingReducedMatrix_positive M
  trace_one := finiteUnrestrictedMixedBranchingReducedMatrix_trace_one M


/-- The mixed output has the explicit spectrum-broadcast block form:
the branch probabilities are averaged over the classical mixing
variable, while the common retained record in each branch is unchanged. -/
def finiteMixedBranchWeight
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ)
    (k : K) : ℝ :=
  ∑ ℓ, M.weight ℓ * Complex.normSq ((M.component ℓ).coefficient k)

theorem finiteMixedSpectrumBroadcastMatrix_spectrumBroadcast_form
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ)
    (a b : K × H) :
    finiteMixedSpectrumBroadcastMatrix M a b =
      if a.1 = b.1 then
        (finiteMixedBranchWeight M a.1 : ℂ) *
          M.retainedRecord a.1 a.2 *
          star (M.retainedRecord a.1 b.2)
      else 0 := by
  classical
  by_cases hab : a.1 = b.1
  · have hcomponent (ℓ : Λ) :
        finitePureSpectrumBroadcastMatrix (M.component ℓ) a b =
          (Complex.normSq ((M.component ℓ).coefficient a.1) : ℂ) *
            M.retainedRecord a.1 a.2 *
              star (M.retainedRecord a.1 b.2) := by
      rw [finitePureSpectrumBroadcastMatrix_entry]
      simp only [if_pos hab]
      simp_rw [M.component_retained]
      rw [← hab]
      simp only [star_mul]
      calc
        ((M.component ℓ).coefficient a.1 *
            M.retainedRecord a.1 a.2) *
            (star (M.retainedRecord a.1 b.2) *
              star ((M.component ℓ).coefficient a.1)) =
          (star ((M.component ℓ).coefficient a.1) *
            (M.component ℓ).coefficient a.1) *
            M.retainedRecord a.1 a.2 *
              star (M.retainedRecord a.1 b.2) := by ring
        _ = (Complex.normSq ((M.component ℓ).coefficient a.1) : ℂ) *
            M.retainedRecord a.1 a.2 *
              star (M.retainedRecord a.1 b.2) := by
                exact congrArg
                  (fun z : ℂ =>
                    z * M.retainedRecord a.1 a.2 *
                      star (M.retainedRecord a.1 b.2))
                  (Complex.normSq_eq_conj_mul_self.symm)
    simp only [finiteMixedSpectrumBroadcastMatrix, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, finiteMixedBranchWeight]
    simp only [if_pos hab]
    calc
      (∑ ℓ, (M.weight ℓ : ℂ) *
          finitePureSpectrumBroadcastMatrix (M.component ℓ) a b) =
        ∑ ℓ, (↑(M.weight ℓ *
          Complex.normSq ((M.component ℓ).coefficient a.1) : ℝ) : ℂ) *
          (M.retainedRecord a.1 a.2 *
            star (M.retainedRecord a.1 b.2)) := by
              apply Finset.sum_congr rfl
              intro ℓ hℓ
              rw [hcomponent ℓ]
              push_cast
              ring
      _ = (∑ ℓ, (↑(M.weight ℓ *
          Complex.normSq ((M.component ℓ).coefficient a.1) : ℝ) : ℂ)) *
          (M.retainedRecord a.1 a.2 *
            star (M.retainedRecord a.1 b.2)) := by
              rw [Finset.sum_mul]
      _ = (finiteMixedBranchWeight M a.1 : ℂ) *
          M.retainedRecord a.1 a.2 *
            star (M.retainedRecord a.1 b.2) := by
              simp only [finiteMixedBranchWeight]
              push_cast
              ring
  · simp only [finiteMixedSpectrumBroadcastMatrix, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, if_neg hab]
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    rw [finitePureSpectrumBroadcastMatrix_entry]
    simp [hab]

/-- The mixed branch weights form a normalized probability
distribution. This follows by exchanging the two finite sums and
using normalization of every component's input amplitudes. -/
theorem finiteMixedBranchWeight_sum_eq_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    (∑ k, finiteMixedBranchWeight M k) = 1 := by
  classical
  simp only [finiteMixedBranchWeight]
  rw [Finset.sum_comm]
  calc
    (∑ ℓ, ∑ k, M.weight ℓ *
        Complex.normSq ((M.component ℓ).coefficient k)) =
      ∑ ℓ, M.weight ℓ *
        ∑ k, Complex.normSq ((M.component ℓ).coefficient k) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [← Finset.mul_sum]
    _ = ∑ ℓ, M.weight ℓ * 1 := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [(M.component ℓ).coefficient_normalized]
    _ = 1 := by
        simp [M.weight_normalized]

/-- Positivity of the mixed reduced state follows from positivity of
each pure component and nonnegative mixture weights. -/
theorem finiteMixedSpectrumBroadcast_positive
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    Matrix.PosSemidef (finiteMixedSpectrumBroadcastMatrix M) := by
  classical
  have hsum : ∀ s : Finset Λ,
      Matrix.PosSemidef
        (∑ ℓ ∈ s, (M.weight ℓ : ℂ) •
          finitePureSpectrumBroadcastMatrix (M.component ℓ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert ℓ s hξs ih =>
        rw [Finset.sum_insert hξs]
        exact Matrix.PosSemidef.add
          (finitePosSemidef_ofReal_smul _
            (finitePureSpectrumBroadcast_positive (M.component ℓ))
            (M.weight ℓ) (M.weight_nonneg ℓ))
          ih
  simpa [finiteMixedSpectrumBroadcastMatrix] using hsum Finset.univ

/-- The mixed reduced state has trace one, derived from normalized
mixture weights and the pure-component trace theorem. -/
theorem finiteMixedSpectrumBroadcast_trace_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    Matrix.trace (finiteMixedSpectrumBroadcastMatrix M) = 1 := by
  classical
  rw [finiteMixedSpectrumBroadcastMatrix, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, finitePureSpectrumBroadcast_trace_one]
  simp only [smul_eq_mul, mul_one]
  exact_mod_cast M.weight_normalized

/-- The mixed extension is itself a finite density state. -/
def finiteMixedSpectrumBroadcastDensity
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteMixedBranchingExtension (K := K) (H := H) (D := D) Λ) :
    FiniteGeneralDensityState (K × H) where
  matrix := finiteMixedSpectrumBroadcastMatrix M
  positive := finiteMixedSpectrumBroadcast_positive M
  trace_one := finiteMixedSpectrumBroadcast_trace_one M


/-- Partial trace over the discarded finite coordinate preserves the
matrix trace. This is the finite-dimensional trace-preservation
identity, with no positivity or normalization assumption on the
input matrix. -/
private theorem finitePartialTraceDiscarded_trace
    (M : Matrix ((K × H) × D) ((K × H) × D) ℂ) :
    Matrix.trace (finitePartialTraceDiscarded M) = Matrix.trace M := by
  simp [Matrix.trace, finitePartialTraceDiscarded, Fintype.sum_prod_type]

/-- The full pre-trace state of an arbitrary finite classical mixture
of pure branching components has trace one. The retained records may
vary freely between mixture components; only each component's
normalized branch amplitudes, normalized retained records, and
orthonormal discarded records are required.

This is a finite-coordinate statement. It does not assume a common
retained-record family across the classical mixture and does not
assert an infinite-dimensional partial-trace theorem. -/
theorem finiteUnrestrictedMixedBranchingGlobalMatrix_trace_one
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix.trace (finiteUnrestrictedMixedBranchingGlobalMatrix M) = 1 := by
  rw [← finitePartialTraceDiscarded_trace
    (finiteUnrestrictedMixedBranchingGlobalMatrix M)]
  rw [finiteUnrestrictedMixedBranching_partialTrace_eq_mixture]
  exact finiteUnrestrictedMixedBranchingReducedMatrix_trace_one M


/-- The pre-trace global matrix of an arbitrary finite classical
mixture of pure branching components is positive semidefinite.
Each component is a rank-one outer product of its full branching
amplitude, and the nonnegative classical weights preserve positivity.

**Assumptions:** finite pointer, retained, discarded, and mixture
index types; each component has the finite branching data above; and
the classical mixture weights are nonnegative. Weight normalization,
record normalization, and discarded-record orthogonality are not
needed for positivity itself. -/
theorem finiteUnrestrictedMixedBranchingGlobalMatrix_positive
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    Matrix.PosSemidef (finiteUnrestrictedMixedBranchingGlobalMatrix M) := by
  classical
  have hcomponent (ℓ : Λ) :
      Matrix.PosSemidef
        (finitePureBranchingGlobalMatrix (M.component ℓ)) := by
    simpa [finitePureBranchingGlobalMatrix] using
      (finiteBranchingOuterProduct_posSemidef
        (fun a : (K × H) × D =>
          finitePureBranchingAmplitude (M.component ℓ)
            a.1.1 a.1.2 a.2))
  have hsum : ∀ s : Finset Λ,
      Matrix.PosSemidef
        (∑ ℓ ∈ s, (M.weight ℓ : ℂ) •
          finitePureBranchingGlobalMatrix (M.component ℓ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert ℓ s hℓs ih =>
        rw [Finset.sum_insert hℓs]
        exact Matrix.PosSemidef.add
          (finitePosSemidef_ofReal_smul _
            (hcomponent ℓ) (M.weight ℓ) (M.weight_nonneg ℓ))
          ih
  simpa [finiteUnrestrictedMixedBranchingGlobalMatrix] using
    hsum Finset.univ


/-- The full pre-trace state of an arbitrary finite classical mixture
of pure branching components is itself a normalized density state.
The retained record vectors may vary between mixture components:
normalization follows from the componentwise normalized amplitudes
and record vectors, while positivity follows from the nonnegative
mixture weights.

**Assumptions:** finite pointer, retained, discarded, and mixture
index types; each component has normalized branch amplitudes and
retained records, together with orthonormal discarded records; and
the classical mixture weights are nonnegative and sum to one. No
common retained-record family across mixture components is required. -/
theorem finiteUnrestrictedMixedBranchingGlobalMatrix_densityState
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (M : FiniteUnrestrictedMixedBranchingData
      (K := K) (H := H) (D := D) Λ) :
    FiniteGeneralDensityState (((K × H) × D)) where
  matrix := finiteUnrestrictedMixedBranchingGlobalMatrix M
  positive := finiteUnrestrictedMixedBranchingGlobalMatrix_positive M
  trace_one := finiteUnrestrictedMixedBranchingGlobalMatrix_trace_one M

end

end CRPCRD
