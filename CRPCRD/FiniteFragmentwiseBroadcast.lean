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

/-- Summing two computational-basis indicators over the discarded
tensor coordinates gives their Kronecker overlap. -/
private theorem finiteFragmentwise_discarded_indicator_sum
    (u v : D → I) :
    (∑ z, (if z = u then (1 : ℂ) else 0) *
      star (if z = v then (1 : ℂ) else 0)) =
      if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst v
    simp only [if_pos rfl]
    calc
      (∑ z, (if z = u then (1 : ℂ) else 0) *
          star (if z = u then (1 : ℂ) else 0)) =
        (if u = u then (1 : ℂ) else 0) *
          star (if u = u then (1 : ℂ) else 0) := by
            apply Finset.sum_eq_single u
            · intro z hz hzu
              simp [hzu]
            · simp
      _ = 1 := by
            simp
  · simp only [if_neg huv]
    calc
      (∑ z, (if z = u then (1 : ℂ) else 0) *
          star (if z = v then (1 : ℂ) else 0)) =
        (if u = u then (1 : ℂ) else 0) *
          star (if u = v then (1 : ℂ) else 0) := by
            apply Finset.sum_eq_single u
            · intro z hz hzu
              simp [hzu]
            · simp
      _ = 0 := by
            simp only [if_pos rfl, if_neg huv, star_zero, mul_zero]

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
  let ca := P.coefficient a.1 *
    (if finiteFragmentwiseRetainedMatch P a.1 a.2 then 1 else 0)
  let cb := P.coefficient b.1 *
    (if finiteFragmentwiseRetainedMatch P b.1 b.2 then 1 else 0)
  have hleft :
      (∑ z, finiteFragmentwiseBranchingAmplitude P a.1 a.2 z *
        star (finiteFragmentwiseBranchingAmplitude P b.1 b.2 z)) =
        ca * star cb *
          (if finiteFragmentwiseDiscardedRecord P a.1 =
              finiteFragmentwiseDiscardedRecord P b.1 then 1 else 0) := by
    simp [ca, cb, finiteFragmentwiseBranchingAmplitude,
      finiteFragmentwise_discarded_indicator_sum,
      Finset.mul_sum, Finset.sum_mul, star_mul,
      mul_assoc, mul_left_comm, mul_comm]
    split_ifs <;> simp_all
  have hright :
      (∑ k, finiteFragmentwiseRetainedBranchVector P k a *
        star (finiteFragmentwiseRetainedBranchVector P k b)) =
        if a.1 = b.1 then ca * star cb else 0 := by
    by_cases hab : a.1 = b.1
    · rw [Finset.sum_eq_single a.1]
      · simp [ca, cb, finiteFragmentwiseRetainedBranchVector,
          finiteFragmentwiseRetainedMatch, hab]
      · intro x hx hxa
        have hnot : ¬ (a.1 = x ∧ finiteFragmentwiseRetainedMatch P x a.2) := by
          intro h
          exact hxa h.1.symm
        simp only [finiteFragmentwiseRetainedBranchVector, if_neg hnot,
          zero_mul, star_zero]
      · simp
    · simp only [if_neg hab]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hka : a.1 = k
      · have hkb : b.1 ≠ k := by
          intro hbk
          exact hab (hka.trans hbk.symm)
        simp [finiteFragmentwiseRetainedBranchVector, hka, hkb]
      · simp [finiteFragmentwiseRetainedBranchVector, hka]
  simp only [finiteFragmentwisePartialTraceDiscarded,
    finiteFragmentwiseGlobalMatrix, finiteFragmentwiseSpectrumBroadcastMatrix,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hleft, hright, finiteFragmentwise_discarded_tensor_overlap]
  by_cases hab : a.1 = b.1 <;> simp [hab, ca, cb, mul_assoc]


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
  have hbranch (k : K) :
      (∑ a, Complex.normSq (finiteFragmentwiseRetainedBranchVector P k a)) =
        Complex.normSq (P.coefficient k) := by
    let a₀ : K × (R → I) :=
      (k, fun r => P.retainedRecord r k)
    have hzero : ∀ a, a ≠ a₀ →
        finiteFragmentwiseRetainedBranchVector P k a = 0 := by
      intro a ha
      by_cases h₁ : a.1 = k
      · by_cases h₂ : finiteFragmentwiseRetainedMatch P k a.2
        · have hpair : a = a₀ :=
            Prod.ext h₁ (by simpa [finiteFragmentwiseRetainedMatch] using h₂)
          exact (ha hpair).elim
        · simp [finiteFragmentwiseRetainedBranchVector, h₁, h₂]
      · simp [finiteFragmentwiseRetainedBranchVector, h₁]
    have hvalue :
        finiteFragmentwiseRetainedBranchVector P k a₀ =
          P.coefficient k := by
      simp [a₀, finiteFragmentwiseRetainedBranchVector,
        finiteFragmentwiseRetainedMatch]
    calc
      (∑ a, Complex.normSq (finiteFragmentwiseRetainedBranchVector P k a)) =
          Complex.normSq (finiteFragmentwiseRetainedBranchVector P k a₀) := by
            apply Finset.sum_eq_single a₀
            · intro a ha hne
              rw [hzero a hne]
              simp
            · intro hnot
              exact (hnot (Finset.mem_univ a₀)).elim
      _ = Complex.normSq (P.coefficient k) := by rw [hvalue]
  have houter (v : K × (R → I) → ℂ) :
      (Matrix.vecMulVec v (star v)).trace =
        (∑ a, Complex.normSq (v a) : ℂ) := by
    simp only [Matrix.trace, Matrix.vecMulVec_apply, Matrix.diag]
    calc
      (∑ a, v a * star (v a)) =
          ∑ a, (Complex.normSq (v a) : ℂ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Complex.normSq_eq_conj_mul_self]
        simp [mul_comm]
      _ = (∑ a, Complex.normSq (v a) : ℂ) := by simp
  have htraceSum :
      (∑ k, Matrix.vecMulVec
          (finiteFragmentwiseRetainedBranchVector P k)
          (star (finiteFragmentwiseRetainedBranchVector P k))).trace =
      ∑ k, (Matrix.vecMulVec (finiteFragmentwiseRetainedBranchVector P k)
          (star (finiteFragmentwiseRetainedBranchVector P k))).trace := by
    simp only [Matrix.trace, Matrix.sum_apply, Matrix.diag]
    rw [Finset.sum_comm]
  change Matrix.trace
    (∑ k, Matrix.vecMulVec
      (finiteFragmentwiseRetainedBranchVector P k)
      (star (finiteFragmentwiseRetainedBranchVector P k))) = 1
  rw [htraceSum]
  calc
    (∑ k, (Matrix.vecMulVec (finiteFragmentwiseRetainedBranchVector P k)
        (star (finiteFragmentwiseRetainedBranchVector P k))).trace) =
        ∑ k, (Complex.normSq (P.coefficient k) : ℂ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [houter]
          exact_mod_cast hbranch k
    _ = 1 := by
          exact_mod_cast P.coefficient_normalized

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
    have hex' : ∃ l, x r = P.retainedRecord r l := ⟨k, hk⟩
    have hres :
        finiteFragmentwiseObserverResidualEffect P r x = 0 := by
      simp [finiteFragmentwiseObserverResidualEffect, hex']
    rw [hres]
    simp [finiteFragmentwiseObserverEffect, hunique, Fintype.sum_ite_eq']
  · have hnone : ∀ k, x r ≠ P.retainedRecord r k := by
      intro k hk
      exact hex ⟨k, hk⟩
    simp [finiteFragmentwiseObserverEffect,
      finiteFragmentwiseObserverResidualEffect, hnone]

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
  classical
  by_cases hex : ∃ k, x r = P.retainedRecord r k <;>
    simp [finiteFragmentwiseObserverResidualEffect, hex]


/-- The residual local outcome is self-adjoint. -/
theorem finiteFragmentwiseObserverResidualEffect_selfAdjoint
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (x : R → I) :
    star (finiteFragmentwiseObserverResidualEffect P r x) =
      finiteFragmentwiseObserverResidualEffect P r x := by
  classical
  by_cases hex : ∃ k, x r = P.retainedRecord r k <;>
    simp [finiteFragmentwiseObserverResidualEffect, hex]

/-- The residual "no recorded label" outcome is orthogonal to
every recorded-label outcome of the same observer. Together with
measurement completeness, this makes the residual outcome the
orthogonal complement of the finite family of branch-label effects. -/
theorem finiteFragmentwiseObserverResidualEffect_orthogonal
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) (x : R → I) :
    finiteFragmentwiseObserverResidualEffect P r x *
      finiteFragmentwiseObserverEffect P r k x = 0 := by
  classical
  by_cases h : x r = P.retainedRecord r k
  · have hex : ∃ l, x r = P.retainedRecord r l := ⟨k, h⟩
    simp [finiteFragmentwiseObserverResidualEffect,
      finiteFragmentwiseObserverEffect, hex, h]
  · simp [finiteFragmentwiseObserverResidualEffect,
      finiteFragmentwiseObserverEffect, h]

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
    (FiniteFragmentwiseCoordinateView.coordinates x) * ψ x

/-- Each local observer effect is idempotent (a projection). -/
theorem finiteFragmentwiseObserverEffect_idempotent
    (P : FiniteFragmentwiseBranchingData (K := K) (R := R) (D := D) (I := I))
    (r : R) (k : K) (x : R → I) :
    finiteFragmentwiseObserverEffect P r k x *
      finiteFragmentwiseObserverEffect P r k x =
      finiteFragmentwiseObserverEffect P r k x := by
  by_cases h : x r = P.retainedRecord r k
  · simp [finiteFragmentwiseObserverEffect, h]
  · simp only [finiteFragmentwiseObserverEffect, if_neg h, zero_mul]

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
    · have hrec : P.retainedRecord r k ≠ P.retainedRecord r l := by
        intro h
        apply hl
        exact hk.trans h
      simp [finiteFragmentwiseObserverEffect, hk, hrec]
  · simp only [finiteFragmentwiseObserverEffect, if_neg hk, zero_mul]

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
  change finiteFragmentwiseObserverEffect P r k a.2 *
    finiteFragmentwiseRetainedBranchVector P k a =
      finiteFragmentwiseRetainedBranchVector P k a
  by_cases h : finiteFragmentwiseRetainedMatch P k a.2
  · have hr : a.2 r = P.retainedRecord r k := congrFun h r
    simp [finiteFragmentwiseObserverEffect,
      finiteFragmentwiseRetainedBranchVector, h, hr]
  · simp [finiteFragmentwiseObserverEffect,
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
  change finiteFragmentwiseObserverEffect P r k a.2 *
    finiteFragmentwiseRetainedBranchVector P l a = 0
  by_cases hm : finiteFragmentwiseRetainedMatch P l a.2
  · by_cases he : a.2 r = P.retainedRecord r k
    · have hl : a.2 r = P.retainedRecord r l := congrFun hm r
      have hrec : P.retainedRecord r k = P.retainedRecord r l :=
        he.symm.trans hl
      exact (hkl (P.retained_injective r k l hrec)).elim
    · simp [finiteFragmentwiseObserverEffect,
        finiteFragmentwiseRetainedBranchVector, hm, he]
  · simp [finiteFragmentwiseObserverEffect,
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
