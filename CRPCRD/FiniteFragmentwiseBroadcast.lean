import Mathlib
import CRPCRD.FinitePureBranchingBroadcast

/-!
# Fragmentwise finite tensor-product branching and local observers

This module keeps every fragment coordinate separate. Each local record is
represented in an orthonormal computational basis. This is a finite
coordinate normal form for the orthogonality hypotheses: every retained
fragment has pairwise orthogonal records, and one designated discarded
fragment has pairwise orthogonal records. The discarded tensor record is
therefore orthogonal for distinct branch labels.

Each observer's local projective outcome is represented by its diagonal
effect on the full retained tensor-coordinate space. Such effects act
only on their own fragment coordinate; their actions commute and identify
the same branch label without disturbing its branch vector.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {K R D I : Type*}
variable [Fintype K] [DecidableEq K]
variable [Fintype R] [DecidableEq R]
variable [Fintype D] [DecidableEq D]
variable [Fintype I] [DecidableEq I]

/-- Fragmentwise pure branching data. R indexes individually retained
fragments and D individually discarded fragments. Local records are
computational-basis vectors, so their orthogonality is exactly
inequality of their basis labels. -/
structure FiniteFragmentwiseBranchingData where
  coefficient : K → ℂ
  coefficient_normalized : ∑ k, Complex.normSq (coefficient k) = 1
  retainedRecord : R → K → I
  retained_injective : ∀ r k l,
    retainedRecord r k = retainedRecord r l → k = l
  discardedRecord : D → K → I
  discardedWitness : D
  discarded_injective : ∀ k l,
    discardedRecord discardedWitness k =
      discardedRecord discardedWitness l → k = l

/-- The retained product record of branch k, as a basis vector in
the tensor-coordinate space R → I. -/
def finiteFragmentwiseRetainedMatch
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (k : K) (x : R → I) : Prop :=
  x = (fun r => P.retainedRecord r k)

/-- The discarded product record of branch k, as a basis vector in
the tensor-coordinate space D → I. -/
def finiteFragmentwiseDiscardedRecord
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (k : K) : D → I :=
  fun d => P.discardedRecord d k

/-- Different branches have orthogonal discarded tensor records.
The designated discarded fragment is the factor that enforces
orthogonality of the full product record. -/
theorem finiteFragmentwise_discarded_tensor_records_orthogonal
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    {k l : K} (hkl : k ≠ l) :
    finiteFragmentwiseDiscardedRecord P k ≠
      finiteFragmentwiseDiscardedRecord P l := by
  intro h
  apply hkl
  have hw := congrFun h P.discardedWitness
  exact P.discarded_injective k l (by
    simpa [finiteFragmentwiseDiscardedRecord] using hw)

/-- The full pure branching amplitude on system × all retained
fragment coordinates × all discarded fragment coordinates. -/
def finiteFragmentwiseBranchingAmplitude
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (k : K) (x : R → I) (z : D → I) : ℂ :=
  by
    classical
    exact P.coefficient k *
      (if finiteFragmentwiseRetainedMatch P k x then 1 else 0) *
      (if z = finiteFragmentwiseDiscardedRecord P k then 1 else 0)

/-- The pre-trace pure-state matrix on the system and every individual
retained and discarded fragment coordinate. -/
def finiteFragmentwiseGlobalMatrix
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    Matrix ((K × (R → I)) × (D → I))
      ((K × (R → I)) × (D → I)) ℂ :=
  Matrix.vecMulVec
    (fun a => finiteFragmentwiseBranchingAmplitude P a.1.1 a.1.2 a.2)
    (star fun a => finiteFragmentwiseBranchingAmplitude P a.1.1 a.1.2 a.2)

/-- Partial trace over the tensor product of all individually
discarded fragments. The retained fragment coordinates remain separate. -/
def finiteFragmentwisePartialTraceDiscarded
    (M : Matrix ((K × (R → I)) × (D → I))
      ((K × (R → I)) × (D → I)) ℂ) :
    Matrix (K × (R → I)) (K × (R → I)) ℂ :=
  fun a b => ∑ z, M ((a.1, a.2), z) ((b.1, b.2), z)

/-- A branch vector in the system × retained-fragment tensor space. -/
def finiteFragmentwiseRetainedBranchVector
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (k : K) : K × (R → I) → ℂ :=
  by
    classical
    exact fun a =>
      if a.1 = k ∧ finiteFragmentwiseRetainedMatch P k a.2
      then P.coefficient k else 0

/-- The reduced matrix in explicit spectrum-broadcast form: it is a
sum of branch rank-one matrices, each carrying a product record over
the individually retained fragments. -/
def finiteFragmentwiseSpectrumBroadcastMatrix
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    Matrix (K × (R → I)) (K × (R → I)) ℂ :=
  ∑ k, Matrix.vecMulVec
    (finiteFragmentwiseRetainedBranchVector P k)
    (star (finiteFragmentwiseRetainedBranchVector P k))

/-- The discarded tensor-record overlap is the Kronecker delta in
branch labels. -/
theorem finiteFragmentwise_discarded_tensor_overlap
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (k l : K) :
    (if finiteFragmentwiseDiscardedRecord P k =
        finiteFragmentwiseDiscardedRecord P l then (1 : ℂ) else 0) =
      if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst l
    simp
  · have hne := finiteFragmentwise_discarded_tensor_records_orthogonal P h
    simp [hne, h]

/-- Tracing all discarded fragment coordinates removes every
off-diagonal branch term and yields the product-record spectrum-broadcast
matrix on the individually retained fragments. -/
theorem finiteFragmentwise_partialTrace_eq_spectrumBroadcast
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    finiteFragmentwisePartialTraceDiscarded
      (finiteFragmentwiseGlobalMatrix P) =
      finiteFragmentwiseSpectrumBroadcastMatrix P := by
  classical
  ext a b
  simp [finiteFragmentwisePartialTraceDiscarded,
    finiteFragmentwiseGlobalMatrix, finiteFragmentwiseBranchingAmplitude,
    finiteFragmentwiseSpectrumBroadcastMatrix,
    finiteFragmentwiseRetainedBranchVector, Matrix.vecMulVec,
    finiteFragmentwise_discarded_tensor_overlap,
    Fintype.sum_prod_type, Fintype.sum_ite_eq',
    mul_assoc, mul_left_comm, mul_comm]


/-- A rank-one outer product is positive semidefinite. -/
private theorem finiteFragmentwiseOuterProduct_posSemidef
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

/-- Positivity of the fragmentwise reduced spectrum-broadcast matrix,
derived as a finite sum of rank-one positive matrices. -/
theorem finiteFragmentwiseSpectrumBroadcast_positive
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    Matrix.PosSemidef (finiteFragmentwiseSpectrumBroadcastMatrix P) := by
  classical
  have hsum : ∀ s : Finset K,
      Matrix.PosSemidef
        (∑ k ∈ s, Matrix.vecMulVec
          (finiteFragmentwiseRetainedBranchVector P k)
          (star (finiteFragmentwiseRetainedBranchVector P k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert k s hks ih =>
        rw [Finset.sum_insert hks]
        exact Matrix.PosSemidef.add
          (finiteFragmentwiseOuterProduct_posSemidef _)
          ih
  simpa [finiteFragmentwiseSpectrumBroadcastMatrix] using hsum Finset.univ

/-- The trace of the reduced fragmentwise state is one, derived from
the normalized branch coefficients and the unique retained product
basis vector in each branch. -/
theorem finiteFragmentwiseSpectrumBroadcast_trace_one
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    Matrix.trace (finiteFragmentwiseSpectrumBroadcastMatrix P) = 1 := by
  classical
  simp [finiteFragmentwiseSpectrumBroadcastMatrix, Matrix.trace,
    Matrix.vecMulVec, finiteFragmentwiseRetainedBranchVector,
    finiteFragmentwiseRetainedMatch, P.coefficient_normalized,
    Fintype.sum_prod_type, Fintype.sum_ite_eq',
    Complex.normSq, Finset.sum_comm,
    Finset.mul_sum, Finset.sum_mul]

/-- The fragmentwise partial-trace output is a finite density state. -/
def finiteFragmentwiseSpectrumBroadcastDensity
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I)) :
    FiniteGeneralDensityState (K × (R → I)) where
  matrix := finiteFragmentwiseSpectrumBroadcastMatrix P
  positive := finiteFragmentwiseSpectrumBroadcast_positive P
  trace_one := finiteFragmentwiseSpectrumBroadcast_trace_one P

/-- One observer's local outcome-k effect, lifted diagonally to the
full retained tensor-coordinate space. -/
def finiteFragmentwiseObserverEffect
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) : (R → I) → ℂ :=
  fun x => if x r = P.retainedRecord r k then 1 else 0


/-- The residual "no recorded label" outcome completes one observer's
family of local projectors. -/
def finiteFragmentwiseObserverResidualEffect
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) : (R → I) → ℂ :=
  by
    classical
    exact fun x => if ∃ k, x r = P.retainedRecord r k then 0 else 1

/-- The label outcomes together with the residual outcome sum to the
identity at every local coordinate. -/
theorem finiteFragmentwiseObserverMeasurement_complete
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (x : R → I) :
    (∑ k, finiteFragmentwiseObserverEffect P r k x) +
      finiteFragmentwiseObserverResidualEffect P r x = 1 := by
  classical
  by_cases hex : ∃ k, x r = P.retainedRecord r k
  · obtain ⟨k, hk⟩ := hex
    have hunique : ∀ l, (x r = P.retainedRecord r l) ↔ l = k := by
      intro l
      constructor
      · intro hl
        apply P.retained_injective r l k
        exact hl.symm.trans hk
      · rintro rfl
        exact hk
    simp [finiteFragmentwiseObserverEffect,
      finiteFragmentwiseObserverResidualEffect, hex, hunique,
      Fintype.sum_ite_eq']
  · simp [finiteFragmentwiseObserverEffect,
      finiteFragmentwiseObserverResidualEffect, hex]

/-- Each observer's local projectors are self-adjoint. -/
theorem finiteFragmentwiseObserverEffect_selfAdjoint
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) (x : R → I) :
    star (finiteFragmentwiseObserverEffect P r k x) =
      finiteFragmentwiseObserverEffect P r k x := by
  simp [finiteFragmentwiseObserverEffect]

/-- The residual local outcome is a self-adjoint projection. -/
theorem finiteFragmentwiseObserverResidualEffect_idempotent
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (x : R → I) :
    finiteFragmentwiseObserverResidualEffect P r x *
      finiteFragmentwiseObserverResidualEffect P r x =
      finiteFragmentwiseObserverResidualEffect P r x := by
  simp [finiteFragmentwiseObserverResidualEffect]


/-- The residual local outcome is self-adjoint. -/
theorem finiteFragmentwiseObserverResidualEffect_selfAdjoint
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (x : R → I) :
    star (finiteFragmentwiseObserverResidualEffect P r x) =
      finiteFragmentwiseObserverResidualEffect P r x := by
  simp [finiteFragmentwiseObserverResidualEffect]

/-- A state-space view exposing the retained fragment coordinates. -/
class FiniteFragmentwiseCoordinateView (X R I : Type*) where
  coordinates : X → R → I

instance : FiniteFragmentwiseCoordinateView (R → I) R I where
  coordinates := fun x r => x r

instance : FiniteFragmentwiseCoordinateView (K × (R → I)) R I where
  coordinates := fun a r => a.2 r

/-- The local observer effect acts through the retained-coordinate view.
On the system × retained space it leaves the system label unchanged
and reads only the selected fragment coordinate. -/
def finiteFragmentwiseObserverAction
    {X : Type*} [FiniteFragmentwiseCoordinateView X R I]
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) (ψ : X → ℂ) : X → ℂ :=
  fun x => finiteFragmentwiseObserverEffect P r k
    (FiniteFragmentwiseCoordinateView.coordinates x r) * ψ x

/-- Each local observer effect is idempotent (a projection). -/
theorem finiteFragmentwiseObserverEffect_idempotent
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) (x : R → I) :
    finiteFragmentwiseObserverEffect P r k x *
      finiteFragmentwiseObserverEffect P r k x =
      finiteFragmentwiseObserverEffect P r k x := by
  simp [finiteFragmentwiseObserverEffect]

/-- Different outcomes of one observer are mutually orthogonal
projections. -/
theorem finiteFragmentwiseObserverEffect_orthogonal
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) {k l : K} (hkl : k ≠ l) (x : R → I) :
    finiteFragmentwiseObserverEffect P r k x *
      finiteFragmentwiseObserverEffect P r l x = 0 := by
  classical
  by_cases hk : x r = P.retainedRecord r k
  · by_cases hl : x r = P.retainedRecord r l
    · have hrec : P.retainedRecord r k = P.retainedRecord r l :=
        hk.symm.trans hl
      exact (hkl (P.retained_injective r k l hrec)).elim
    · simp [finiteFragmentwiseObserverEffect, hk, hl]
  · simp [finiteFragmentwiseObserverEffect, hk]

/-- Effects belonging to distinct observers commute pointwise on the
full retained tensor space. -/
theorem finiteFragmentwiseObserverEffect_comm
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r s : R) (k l : K) (x : R → I) :
    finiteFragmentwiseObserverEffect P r k x *
      finiteFragmentwiseObserverEffect P s l x =
      finiteFragmentwiseObserverEffect P s l x *
        finiteFragmentwiseObserverEffect P r k x := by
  exact mul_comm _ _

/-- The lifted measurement actions of any two observers commute. -/
theorem finiteFragmentwiseObserverAction_comm
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r s : R) (k l : K) (ψ : (R → I) → ℂ) :
    finiteFragmentwiseObserverAction P r k
      (fun x => finiteFragmentwiseObserverAction P s l ψ x) =
    finiteFragmentwiseObserverAction P s l
      (fun x => finiteFragmentwiseObserverAction P r k ψ x) := by
  funext x
  simp [finiteFragmentwiseObserverAction, mul_assoc, mul_left_comm, mul_comm]

/-- An observer measuring fragment r obtains the correct label k with
certainty on the k-th retained branch vector. -/
theorem finiteFragmentwiseObserverAction_correct
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) :
    finiteFragmentwiseObserverAction P r k
      (finiteFragmentwiseRetainedBranchVector P k) =
      finiteFragmentwiseRetainedBranchVector P k := by
  funext a
  by_cases h : finiteFragmentwiseRetainedMatch P k a.2
  · have hr : a.2 r = P.retainedRecord r k := congrFun h r
    simp [finiteFragmentwiseObserverAction,
      finiteFragmentwiseObserverEffect,
      finiteFragmentwiseRetainedBranchVector, h, hr]
  · simp [finiteFragmentwiseObserverAction,
      finiteFragmentwiseObserverEffect,
      finiteFragmentwiseRetainedBranchVector, h]

/-- An observer's outcome for a different label annihilates the
k-th branch vector. -/
theorem finiteFragmentwiseObserverAction_rejects_other_branch
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) {k l : K} (hkl : k ≠ l) :
    finiteFragmentwiseObserverAction P r k
      (finiteFragmentwiseRetainedBranchVector P l) =
      0 := by
  funext a
  by_cases hm : finiteFragmentwiseRetainedMatch P l a.2
  · by_cases he : a.2 r = P.retainedRecord r k
    · have hl : a.2 r = P.retainedRecord r l := congrFun hm r
      have hrec : P.retainedRecord r k = P.retainedRecord r l :=
        he.symm.trans hl
      exact (hkl (P.retained_injective r k l hrec)).elim
    · simp [finiteFragmentwiseObserverAction,
        finiteFragmentwiseObserverEffect,
        finiteFragmentwiseRetainedBranchVector, hm, he]
  · simp [finiteFragmentwiseObserverAction,
      finiteFragmentwiseObserverEffect,
      finiteFragmentwiseRetainedBranchVector, hm]

/-- The retained local record states are pairwise orthogonal at each
fragment, expressed by the orthogonality of their basis labels. -/
theorem finiteFragmentwise_retained_records_pairwise_orthogonal
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) {k l : K} (hkl : k ≠ l) :
    P.retainedRecord r k ≠ P.retainedRecord r l := by
  intro h
  exact hkl (P.retained_injective r k l h)

/-- The discarded records are pairwise orthogonal on the designated
discarded fragment. -/
theorem finiteFragmentwise_discarded_records_pairwise_orthogonal
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    {k l : K} (hkl : k ≠ l) :
    P.discardedRecord P.discardedWitness k ≠
      P.discardedRecord P.discardedWitness l := by
  intro h
  exact hkl (P.discarded_injective k l h)

end

end CRPCRD
