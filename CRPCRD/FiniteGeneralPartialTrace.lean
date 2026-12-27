import Mathlib
import CRPCRD.FiniteAffineQuantumReadout

/-!
# General finite partial trace over a discarded tensor factor

For arbitrary finite coordinate spaces A and D, this module defines
the partial trace over D for an arbitrary matrix on A × D. It proves
linearity in the input matrix and preservation of the total matrix
trace. Unlike the specialized branching modules, no pure-state,
branch-orthogonality, or common-retained-record hypothesis is used.

The module also proves preservation of positive semidefiniteness and
therefore packages the partial trace of a finite density matrix as a
finite density matrix. This is a finite matrix result only.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {A D : Type*}
variable [Fintype A] [DecidableEq A]
variable [Fintype D] [DecidableEq D]

/-- Partial trace over the right-hand finite tensor factor. -/
def finiteGeneralPartialTraceRight
    (M : Matrix (A × D) (A × D) ℂ) : Matrix A A ℂ :=
  fun a b => ∑ z : D, M (a, z) (b, z)


/-- The partial trace over a finite discarded factor has an explicit
Kraus representation. For each discarded coordinate z, the rectangular
operator K_z selects the z-slice of the joint system, and the reduced
operator is the sum of K_z M K_zᴴ over all z.

**Assumptions:** finite retained and discarded coordinate types and an
arbitrary complex joint matrix M. No positivity, Hermiticity,
normalization, or nonemptiness assumption is required. -/
def finiteGeneralPartialTraceRight_krausOperator
    (z : D) : Matrix A (A × D) ℂ :=
  fun a p => if p = (a, z) then 1 else 0

/-- The finite slice Kraus operators form a complete family:
their adjoint products sum to the identity on the joint system.
Together with `finiteGeneralPartialTraceRight_kraus_sum`, this is
the operator-level trace-preserving normalization of the partial-trace
Kraus representation.

**Assumptions:** finite retained and discarded coordinate types.
No state, positivity, or normalization assumption is needed. -/
theorem finiteGeneralPartialTraceRight_kraus_completeness :
    ∑ z : D,
      (finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z)ᴴ *
        finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z =
      (1 : Matrix (A × D) (A × D) ℂ) := by
  ext p q
  obtain ⟨a, u⟩ := p
  obtain ⟨b, v⟩ := q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    finiteGeneralPartialTraceRight_krausOperator, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hab : a = b
  · subst hab
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hx
        simp [hx, Ne.symm hx]
      · simp
    · rw [if_neg (by simp [huv])]
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      by_cases h1 : a = y ∧ v = x
      · have h2 : ¬ (a = y ∧ u = x) := by
          rintro ⟨-, hu⟩
          exact huv (hu.trans h1.2.symm)
        have hux : ¬ u = x := by
          intro hu
          exact huv (hu.trans h1.2.symm)
        simp [h1, h2, hux]
      · simp [h1]
  · rw [if_neg (by simp [hab])]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    by_cases h1 : b = y ∧ v = x
    · have h2 : ¬ (a = y ∧ u = x) := by
        rintro ⟨ha, -⟩
        exact hab (ha.trans h1.1.symm)
      simp [h1, h2]
    · simp [h1]

/-- Explicit finite Kraus-sum formula for the general partial trace.
This realizes discarding D as a finite family of slice operators,
independently of any positivity or state-normalization premise. -/
theorem finiteGeneralPartialTraceRight_kraus_sum
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight M =
      ∑ z : D,
        finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z * M *
          (finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z)ᴴ := by
  ext a b
  simp only [finiteGeneralPartialTraceRight, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  have hleft : ∀ q : A × D,
      ((finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z * M) :
        Matrix A (A × D) ℂ) a q = M (a, z) q := by
    intro q
    simp only [Matrix.mul_apply, finiteGeneralPartialTraceRight_krausOperator]
    rw [Finset.sum_eq_single (a, z)]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  have hterm : ((finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z * M *
        (finiteGeneralPartialTraceRight_krausOperator (A := A) (D := D) z)ᴴ) :
        Matrix A A ℂ) a b = M (a, z) (b, z) := by
    rw [Matrix.mul_apply]
    simp_rw [hleft]
    simp only [Matrix.conjTranspose_apply,
      finiteGeneralPartialTraceRight_krausOperator]
    rw [Finset.sum_eq_single (b, z)]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  exact hterm.symm

/-- The general finite partial trace is additive. -/
theorem finiteGeneralPartialTraceRight_add
    (M N : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight (M + N) =
      finiteGeneralPartialTraceRight M +
        finiteGeneralPartialTraceRight N := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Finset.sum_add_distrib]

/-- The general finite partial trace commutes with complex scalar
multiplication. -/
theorem finiteGeneralPartialTraceRight_smul
    (c : ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight (c • M) =
      c • finiteGeneralPartialTraceRight M := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Finset.mul_sum]

/-- The general finite partial trace preserves total matrix trace.
This holds for every finite matrix, without positivity or
self-adjointness assumptions. -/
theorem finiteGeneralPartialTraceRight_trace
    (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (finiteGeneralPartialTraceRight M) =
      Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, finiteGeneralPartialTraceRight,
    Fintype.sum_prod_type]


/-- The finite partial trace preserves the adjoint operation.
Equivalently, it sends Hermitian matrices to Hermitian matrices. This
holds for arbitrary complex matrices, without positivity or
normalization assumptions. -/
theorem finiteGeneralPartialTraceRight_conjTranspose
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight Mᴴ =
      (finiteGeneralPartialTraceRight M)ᴴ := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Matrix.conjTranspose_apply]

/-- Partial trace over a finite factor preserves positive
semidefiniteness. The quadratic form is the finite sum of the
quadratic forms of the vectors supported on each discarded
coordinate. -/
theorem finiteGeneralPartialTraceRight_posSemidef
    (M : Matrix (A × D) (A × D) ℂ)
    (hM : Matrix.PosSemidef M) :
    Matrix.PosSemidef (finiteGeneralPartialTraceRight M) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro a b
    simp [finiteGeneralPartialTraceRight, hM.isHermitian.apply]
  · intro x
    let embed (z : D) : A × D → ℂ :=
      fun p => if p.2 = z then x p.1 else 0
    have hterm (z : D) :
        0 ≤ dotProduct (star (embed z)) (M *ᵥ embed z) :=
      hM.2 (embed z)
    have hsum :
        dotProduct (star x)
            (finiteGeneralPartialTraceRight M *ᵥ x) =
          ∑ z : D, dotProduct (star (embed z)) (M *ᵥ embed z) := by
      show dotProduct (star x)
            (finiteGeneralPartialTraceRight M *ᵥ x) =
          ∑ z : D, dotProduct
            (star (fun p : A × D => if p.2 = z then x p.1 else 0))
            (M *ᵥ (fun p : A × D => if p.2 = z then x p.1 else 0))
      simp only [dotProduct, Matrix.mulVec, finiteGeneralPartialTraceRight,
        Pi.star_apply, Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp only [apply_ite star, star_zero]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun z a => ∑ w, ∑ b, if w = z then star (x a) * (M (a, w) (b, z) * x b) else 0)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b z => star (x a) * (M (a, z) (b, z) * x b))]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun w b => if w = z then star (x a) * (M (a, w) (b, z) * x b) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    exact Finset.sum_nonneg (fun z hz => hterm z)

/-- Complete-positivity criterion for the finite partial trace:
after adjoining an arbitrary finite untouched ancilla C to the retained
system, tracing out D still sends every positive-semidefinite joint
matrix to a positive-semidefinite matrix. The retained coordinate is
C × A, so this is the finite-dimensional amplification criterion for
complete positivity; no state normalization or Hermiticity premise
beyond positive semidefiniteness is added. -/
theorem finiteGeneralPartialTraceRight_completelyPositive
    {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix ((C × A) × D) ((C × A) × D) ℂ)
    (hM : Matrix.PosSemidef M) :
    Matrix.PosSemidef
      (finiteGeneralPartialTraceRight (A := C × A) M) := by
  exact finiteGeneralPartialTraceRight_posSemidef
    (A := C × A) (D := D) M hM

/-- Taking the partial trace of a finite density matrix produces
another finite density matrix. This is a finite-dimensional result. -/
def finiteGeneralPartialTraceRightDensity
    (ρ : FiniteGeneralDensityState (A × D)) :
    FiniteGeneralDensityState A where
  matrix := finiteGeneralPartialTraceRight ρ.matrix
  positive := finiteGeneralPartialTraceRight_posSemidef ρ.matrix ρ.positive
  trace_one := by
    rw [finiteGeneralPartialTraceRight_trace]
    exact ρ.trace_one


/-- The partial trace of a finite Kronecker product is the left
factor multiplied by the trace of the discarded right factor. This
characterizes the operation on elementary tensor-product operators;
no positivity, self-adjointness, or normalization assumptions are
needed. -/
theorem finiteGeneralPartialTraceRight_kronecker
    (M : Matrix A A ℂ) (N : Matrix D D ℂ) :
    finiteGeneralPartialTraceRight (Matrix.kroneckerMap (· * ·) M N) =
      (Matrix.trace N) • M := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Matrix.kroneckerMap_apply,
    Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul]
  ring

/-- Finite partial trace of a factorized off-diagonal rank-one
operator. The retained factors may be different vectors x and y,
and the discarded factors may be different record vectors e and f.
The reduced off-diagonal operator is the retained rank-one operator
multiplied by the discarded-record overlap. -/
theorem finiteGeneralPartialTraceRight_product_outer
    (x y : A → ℂ) (e f : D → ℂ) :
    finiteGeneralPartialTraceRight
        (fun p q : A × D =>
          x p.1 * e p.2 * star (y q.1) * star (f q.2)) =
      (∑ z : D, e z * star (f z)) •
        (fun a b => x a * star (y b)) := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Finset.mul_sum,
    Matrix.smul_apply, mul_assoc, mul_comm, mul_left_comm]

/-- Exact finite decoherence criterion for a factorized off-diagonal
rank-one operator. If both retained branch vectors are nonzero, the
reduced off-diagonal operator vanishes exactly when the discarded
record vectors are orthogonal. -/
theorem finiteGeneralPartialTraceRight_product_outer_eq_zero_iff_record_orthogonal
    (x y : A → ℂ) (e f : D → ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    finiteGeneralPartialTraceRight
        (fun p q : A × D =>
          x p.1 * e p.2 * star (y q.1) * star (f q.2)) = 0 ↔
      (∑ z : D, e z * star (f z)) = 0 := by
  rw [finiteGeneralPartialTraceRight_product_outer]
  constructor
  · intro h
    have hx' : ∃ a, x a ≠ 0 := by
      by_contra h'
      push_neg at h'
      apply hx
      funext a
      exact h' a
    have hy' : ∃ b, y b ≠ 0 := by
      by_contra h'
      push_neg at h'
      apply hy
      funext b
      exact h' b
    obtain ⟨a, ha⟩ := hx'
    obtain ⟨b, hb⟩ := hy'
    have hentry := congrArg (fun M : Matrix A A ℂ => M a b) h
    have hmul :
        (∑ z : D, e z * star (f z)) *
          (x a * star (y b)) = 0 := by
      simpa [Matrix.smul_apply] using hentry
    rcases mul_eq_zero.mp hmul with hs | hxy
    · exact hs
    · exact absurd hxy (mul_ne_zero ha (star_ne_zero.mpr hb))
  · intro h
    rw [h]
    simp

/-- Partial trace over two discarded finite factors is associative:
tracing out E and then D agrees with tracing out the combined factor
D × E. The matrix on A × (D × E) is re-associated explicitly for
the first trace. -/
theorem finiteGeneralPartialTraceRight_prod
    {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix (A × (D × E)) (A × (D × E)) ℂ) :
    finiteGeneralPartialTraceRight (A := A) (D := D × E) M =
      finiteGeneralPartialTraceRight (A := A) (D := D)
        (finiteGeneralPartialTraceRight (A := A × D) (D := E)
          (fun p q : (A × D) × E =>
            M (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2)))) := by
  ext a b
  simp [finiteGeneralPartialTraceRight, Fintype.sum_prod_type]

 /-- The partial trace is invariant under a bijective relabeling of the
discarded finite coordinate. The joint matrix is transported along the
equivalence on both discarded indices before tracing. Thus the reduced
operator is independent of the chosen names for discarded basis
coordinates; no positivity or normalization assumption is required. -/
theorem finiteGeneralPartialTraceRight_reindex
    {E : Type*} [Fintype E] [DecidableEq E]
    (e : D ≃ E) (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight (A := A) (D := E)
        (fun p q : A × E =>
          M (p.1, e.symm p.2) (q.1, e.symm q.2)) =
      finiteGeneralPartialTraceRight (A := A) (D := D) M := by
  ext a b
  simp only [finiteGeneralPartialTraceRight]
  exact Equiv.sum_comp e.symm (fun z : D => M (a, z) (b, z))


/-- Lift an operator on the discarded factor to the tensor product
by acting trivially on the retained factor. -/
def finiteGeneralPartialTraceRight_discardedLift
    (U : Matrix D D ℂ) : Matrix (A × D) (A × D) ℂ :=
  fun p q => if p.1 = q.1 then U p.2 q.2 else 0

/-- Cyclicity of the finite partial trace on the discarded factor.
Multiplication on the left or right by an operator acting only on the
discarded subsystem gives the same reduced matrix. Equivalently, the
partial trace of the commutator with such an operator is zero.

**Assumptions:** finite retained and discarded coordinate types; an
arbitrary complex matrix U on the discarded factor; and an arbitrary
joint complex matrix M. No self-adjointness, unitarity, positivity,
or normalization assumption is required. -/
theorem finiteGeneralPartialTraceRight_discarded_cyclic
    (U : Matrix D D ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
        (finiteGeneralPartialTraceRight_discardedLift U * M) =
      finiteGeneralPartialTraceRight
        (M * finiteGeneralPartialTraceRight_discardedLift U) := by
  ext a b
  have hleft : finiteGeneralPartialTraceRight
        (finiteGeneralPartialTraceRight_discardedLift U * M) a b =
      ∑ z, ∑ v, U z v * M (a, v) (b, z) := by
    simp only [finiteGeneralPartialTraceRight, Matrix.mul_apply,
      finiteGeneralPartialTraceRight_discardedLift, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  have hright : finiteGeneralPartialTraceRight
        (M * finiteGeneralPartialTraceRight_discardedLift U) a b =
      ∑ z, ∑ v, M (a, z) (b, v) * U v z := by
    simp only [finiteGeneralPartialTraceRight, Matrix.mul_apply,
      finiteGeneralPartialTraceRight_discardedLift, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [hleft, hright, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- A unitary change of coordinates on the discarded subsystem does not
change the partial trace. This is stronger than invariance under a
permutation of discarded coordinates: arbitrary finite unitary mixing
of those coordinates is allowed.

**Assumptions:** finite retained and discarded coordinate types, an
arbitrary joint complex matrix, and a discarded-factor matrix U
satisfying Uᴴ * U = 1. No positivity, Hermiticity, or normalization
assumption is imposed on the joint matrix. -/
theorem finiteGeneralPartialTraceRight_discardedUnitary_invariant
    (U : Matrix D D ℂ) (M : Matrix (A × D) (A × D) ℂ)
    (hU : Uᴴ * U = 1) :
    finiteGeneralPartialTraceRight
        (finiteGeneralPartialTraceRight_discardedLift U * M *
          (finiteGeneralPartialTraceRight_discardedLift U)ᴴ) =
      finiteGeneralPartialTraceRight M := by
  have hcol (u v : D) :
      (∑ z : D, U z u * star (U z v)) =
        if u = v then 1 else 0 := by
    have h := congrArg (fun X : Matrix D D ℂ => X v u) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, mul_comm, eq_comm] using h
  ext a b
  have hterm (z : D) :
      ((finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) U * M *
        (finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) U)ᴴ) :
        Matrix (A × D) (A × D) ℂ) (a, z) (b, z) =
      ∑ u, ∑ v, U z u * M (a, u) (b, v) * star (U z v) := by
    rw [Matrix.mul_apply]
    have hsingle : ∀ q : A × D,
        (finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) U * M)
          (a, z) q = ∑ u, U z u * M (a, u) q := by
      intro q
      simp only [Matrix.mul_apply, finiteGeneralPartialTraceRight_discardedLift,
        Fintype.sum_prod_type]
      simp [Finset.sum_mul]
    simp_rw [hsingle]
    simp only [Matrix.conjTranspose_apply,
      finiteGeneralPartialTraceRight_discardedLift, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_comm]
      simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simp only [finiteGeneralPartialTraceRight]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have hsum : (∑ z : D, ∑ v : D,
        U z u * M (a, u) (b, v) * star (U z v)) = M (a, u) (b, u) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single u]
    · have hfactor : (∑ z : D,
          U z u * M (a, u) (b, u) * star (U z u)) =
          M (a, u) (b, u) * (∑ z : D, U z u * star (U z u)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [hfactor, hcol u u]
      simp
    · intro v _ hv
      have hfactor : (∑ z : D,
          U z u * M (a, u) (b, v) * star (U z v)) =
          M (a, u) (b, v) * (∑ z : D, U z u * star (U z v)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [hfactor, hcol u v]
      simp [Ne.symm hv]
    · simp
  exact hsum
  


/-- A trace-preserving finite Kraus operation acting only on the
discarded subsystem leaves the retained partial trace unchanged.
This extends invariance under discarded-subsystem unitaries to
arbitrary finite channels, including nonunitary noise and
measure-and-forget operations.

**Assumptions:** finite retained, discarded, and Kraus-index types;
an arbitrary complex joint matrix; and the Kraus completeness
identity `∑ e, V eᴴ * V e = 1`. No positivity, Hermiticity, or
normalization assumption on the joint matrix is required. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_invariant
    {E : Type*} [Fintype E] [DecidableEq E]
    (V : E → Matrix D D ℂ)
    (hV : ∑ e, (V e)ᴴ * V e = (1 : Matrix D D ℂ))
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
      (∑ e, finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) (V e) *
        M *
        (finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) (V e))ᴴ) =
      finiteGeneralPartialTraceRight M := by
  classical
  let lift := finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
  have hlift_star (U : Matrix D D ℂ) :
      lift Uᴴ = (lift U)ᴴ := by
    ext p q
    by_cases hpq : p.1 = q.1
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Matrix.conjTranspose_apply]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Ne.symm hpq, Matrix.conjTranspose_apply]
  have hlift_mul (U W : Matrix D D ℂ) :
      lift U * lift W = lift (U * W) := by
    ext p q
    rcases p with ⟨a, u⟩
    rcases q with ⟨b, v⟩
    by_cases hab : a = b
    · subst b
      simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, Fintype.sum_prod_type]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, hab, Ne.symm hab, Fintype.sum_prod_type]
  have hcompleteLift :
      (∑ e, lift ((V e)ᴴ * V e)) =
        (1 : Matrix (A × D) (A × D) ℂ) := by
    calc
      (∑ e, lift ((V e)ᴴ * V e)) =
          lift (∑ e, (V e)ᴴ * V e) := by
            ext p q
            rcases p with ⟨a, u⟩
            rcases q with ⟨b, v⟩
            by_cases hab : a = b
            · subst b
              simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                Matrix.sum_apply]
            · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                Matrix.sum_apply, hab]
      _ = lift (1 : Matrix D D ℂ) := by rw [hV]
      _ = 1 := by
            ext p q
            rcases p with ⟨a, u⟩
            rcases q with ⟨b, v⟩
            by_cases hab : a = b
            · subst b
              simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                Matrix.one_apply, Prod.ext_iff]
            · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                hab, Matrix.one_apply, Prod.ext_iff]
  have hpartial_sum (F : E → Matrix (A × D) (A × D) ℂ) :
      finiteGeneralPartialTraceRight (∑ e, F e) =
        ∑ e, finiteGeneralPartialTraceRight (F e) := by
    ext a b
    simp only [finiteGeneralPartialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  have hterm (e : E) :
      finiteGeneralPartialTraceRight
          (lift (V e) * M * (lift (V e))ᴴ) =
        finiteGeneralPartialTraceRight (M * lift ((V e)ᴴ * V e)) := by
    calc
      finiteGeneralPartialTraceRight
          (lift (V e) * M * (lift (V e))ᴴ) =
        finiteGeneralPartialTraceRight
          (lift (V e) * (M * lift ((V e)ᴴ))) := by
            rw [← hlift_star]
            simp [Matrix.mul_assoc]
      _ = finiteGeneralPartialTraceRight
          ((M * lift ((V e)ᴴ)) * lift (V e)) := by
            simpa [Matrix.mul_assoc] using
              (finiteGeneralPartialTraceRight_discarded_cyclic
                (A := A) (D := D) (V e) (M * lift ((V e)ᴴ)))
      _ = finiteGeneralPartialTraceRight
          (M * (lift ((V e)ᴴ) * lift (V e))) := by
            congr 1
            simp [Matrix.mul_assoc]
      _ = finiteGeneralPartialTraceRight
          (M * lift ((V e)ᴴ * V e)) := by
            rw [hlift_mul]
  calc
    finiteGeneralPartialTraceRight
        (∑ e, lift (V e) * M * (lift (V e))ᴴ) =
      ∑ e, finiteGeneralPartialTraceRight
        (lift (V e) * M * (lift (V e))ᴴ) := hpartial_sum _
    _ = ∑ e, finiteGeneralPartialTraceRight
        (M * lift ((V e)ᴴ * V e)) := by
          apply Finset.sum_congr rfl
          intro e he
          exact hterm e
    _ = finiteGeneralPartialTraceRight
        (M * ∑ e, lift ((V e)ᴴ * V e)) := by
          rw [Matrix.mul_sum]
          symm
          exact hpartial_sum (fun e => M * lift ((V e)ᴴ * V e))
    _ = finiteGeneralPartialTraceRight M := by
          rw [hcompleteLift, Matrix.mul_one]

/-- Lift an operator on the retained factor to the tensor product by
acting trivially on the discarded factor. -/
def finiteGeneralPartialTraceRight_lift
    (L : Matrix A A ℂ) : Matrix (A × D) (A × D) ℂ :=
  fun p q => if p.2 = q.2 then L p.1 q.1 else 0

/-- Operators lifted from the two different tensor factors commute.
This is the finite matrix locality law underlying the compatibility
of independent retained- and discarded-subsystem operations.

**Assumptions:** finite retained and discarded coordinate types and
arbitrary complex matrices on each factor. No self-adjointness,
unitarity, positivity, or normalization assumption is required. -/
theorem finiteGeneralPartialTraceRight_local_lifts_commute
    (L : Matrix A A ℂ) (U : Matrix D D ℂ) :
    finiteGeneralPartialTraceRight_lift (A := A) (D := D) L *
        finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) U =
      finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) U *
        finiteGeneralPartialTraceRight_lift (A := A) (D := D) L := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.mul_apply, finiteGeneralPartialTraceRight_lift,
    finiteGeneralPartialTraceRight_discardedLift, Fintype.sum_prod_type]
  simp
  ring


/-- The finite partial trace is a bimodule map for operators acting
only on the retained factor. No positivity or normalization
assumption is required. -/
theorem finiteGeneralPartialTraceRight_bimodule
    (L R : Matrix A A ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
        (finiteGeneralPartialTraceRight_lift L * M *
          finiteGeneralPartialTraceRight_lift R) =
      L * finiteGeneralPartialTraceRight M * R := by
  ext a b
  simp only [finiteGeneralPartialTraceRight,
    finiteGeneralPartialTraceRight_lift, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc,
    Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_ite, ite_mul, zero_mul, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]


 /-- A finite Kraus operation acting only on the retained subsystem
commutes with taking the partial trace over the discarded subsystem.
Thus the reduced output is obtained by applying the same Kraus family
directly to the reduced input.

**Assumptions:** finite retained, discarded, and Kraus-index types;
an arbitrary family of complex Kraus matrices on the retained
subsystem; and an arbitrary complex joint matrix. No Kraus
completeness, positivity, Hermiticity, or trace-normalization
assumption is required. -/
theorem finiteGeneralPartialTraceRight_retainedKraus_intertwines
    {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → Matrix A A ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
        (∑ e, finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
          M *
          (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ) =
      ∑ e, K e * finiteGeneralPartialTraceRight M * (K e)ᴴ := by
  classical
  have hlift_star (L : Matrix A A ℂ) :
      finiteGeneralPartialTraceRight_lift (A := A) (D := D) Lᴴ =
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) L)ᴴ := by
    ext p q
    by_cases hpq : p.2 = q.2
    · simp [finiteGeneralPartialTraceRight_lift, hpq,
        Matrix.conjTranspose_apply]
    · simp [finiteGeneralPartialTraceRight_lift, hpq,
        Ne.symm hpq, Matrix.conjTranspose_apply]
  calc
    finiteGeneralPartialTraceRight
        (∑ e, finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
          M *
          (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ) =
      ∑ e, finiteGeneralPartialTraceRight
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
          M *
          (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ) := by
            ext a b
            simp only [finiteGeneralPartialTraceRight, Matrix.sum_apply]
            exact Finset.sum_comm
    _ = ∑ e, K e * finiteGeneralPartialTraceRight M * (K e)ᴴ := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← hlift_star]
          exact finiteGeneralPartialTraceRight_bimodule
            (A := A) (D := D) (K e) ((K e)ᴴ) M

/-- Two successive finite Kraus operations on the retained factor
flatten to the product Kraus family, and this sequential operation
commutes with discarding the independent factor D. The rightmost
family V acts first, followed by W.

**Assumptions:** finite retained and discarded coordinate types and
finite Kraus-index types E and F; arbitrary complex retained Kraus
matrices V and W; and an arbitrary complex joint input matrix M.
No completeness, positivity, Hermiticity, or trace-normalization
assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_retainedKraus_sequential_compose
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (V : E → Matrix A A ℂ)
    (W : F → Matrix A A ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
        (∑ p : F × E,
          finiteGeneralPartialTraceRight_lift (A := A) (D := D)
              (W p.1 * V p.2) * M *
            (finiteGeneralPartialTraceRight_lift (A := A) (D := D)
              (W p.1 * V p.2))ᴴ) =
      ∑ j, W j *
        (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
        (W j)ᴴ := by
  rw [finiteGeneralPartialTraceRight_retainedKraus_intertwines]
  calc
    (∑ p : F × E,
        (W p.1 * V p.2) * finiteGeneralPartialTraceRight M *
          (W p.1 * V p.2)ᴴ) =
      ∑ j, ∑ i,
        W j * (V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
          (W j)ᴴ := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro i hi
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ j, W j *
        (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
        (W j)ᴴ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Matrix.mul_sum, Matrix.sum_mul]



/-- The reduced state reproduces every expectation value of an
observable acting only on the retained factor. Equivalently, measuring
L on the retained subsystem before discarding D gives the same
unnormalized trace statistic as measuring L on the partial trace.
This identity holds for every finite complex matrix M and observable
L, without positivity, Hermiticity, or trace-one assumptions. -/
theorem finiteGeneralPartialTraceRight_local_expectation
    (L : Matrix A A ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (L * finiteGeneralPartialTraceRight M) =
      Matrix.trace (finiteGeneralPartialTraceRight_lift L * M) := by
  have h := finiteGeneralPartialTraceRight_bimodule
    (A := A) (D := D) L (1 : Matrix A A ℂ) M
  have hId :
      finiteGeneralPartialTraceRight_lift (1 : Matrix A A ℂ) =
        (1 : Matrix (A × D) (A × D) ℂ) := by
    ext p q
    by_cases hp : p = q
    · subst hp
      simp [finiteGeneralPartialTraceRight_lift]
    · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra hcon
        push_neg at hcon
        exact hp (Prod.ext hcon.1 hcon.2)
      rcases hne with h1 | h2
      · simp [finiteGeneralPartialTraceRight_lift, h1, hp,
          Matrix.one_apply_ne hp]
      · simp [finiteGeneralPartialTraceRight_lift, h2,
          Matrix.one_apply_ne hp]
  rw [hId, Matrix.mul_one, Matrix.mul_one] at h
  calc
    Matrix.trace (L * finiteGeneralPartialTraceRight M) =
        Matrix.trace
          (finiteGeneralPartialTraceRight
            (finiteGeneralPartialTraceRight_lift L * M)) := by
              rw [← h]
    _ = Matrix.trace (finiteGeneralPartialTraceRight_lift L * M) := by
          rw [finiteGeneralPartialTraceRight_trace]




/-- The trace pairing of two successive retained-subsystem Kraus
operations is the pairing with the Heisenberg observable pulled back
through the two stages in reverse order. Combined with the partial
trace, this gives an explicit Schrödinger-Heisenberg duality for
sequential local operations on the retained subsystem.

**Assumptions:** finite retained and discarded coordinate types and
finite Kraus-index types E and F; arbitrary complex retained Kraus
matrices V and W, an arbitrary complex retained observable O, and
an arbitrary complex joint input matrix M. No completeness,
positivity, Hermiticity, or trace-normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_retainedKraus_sequential_observable_pairing
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (V : E → Matrix A A ℂ)
    (W : F → Matrix A A ℂ)
    (O : Matrix A A ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace
        (O *
          (∑ j, W j *
            (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
            (W j)ᴴ)) =
      Matrix.trace
        ((∑ i, (V i)ᴴ *
          (∑ j, (W j)ᴴ * O * W j) * V i) *
          finiteGeneralPartialTraceRight M) := by
  calc
    Matrix.trace
        (O *
          (∑ j, W j *
            (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
            (W j)ᴴ)) =
      ∑ j, Matrix.trace
        (O *
          (W j *
            (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
            (W j)ᴴ)) := by
              rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ j, Matrix.trace
        ((W j)ᴴ * O * W j *
          (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          calc
            Matrix.trace
                (O *
                  (W j *
                    (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ) *
                    (W j)ᴴ)) =
              Matrix.trace
                ((O * W j *
                  (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) *
                  (W j)ᴴ) := by
                    simp only [Matrix.mul_assoc]
            _ = Matrix.trace
                ((W j)ᴴ *
                  (O * W j *
                    (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ))) := by
                    rw [Matrix.trace_mul_comm]
            _ = Matrix.trace
                ((W j)ᴴ * O * W j *
                  (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) := by
                    simp only [Matrix.mul_assoc]
    _ = Matrix.trace
        ((∑ j, (W j)ᴴ * O * W j) *
          (∑ i, V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) := by
          rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ∑ i, Matrix.trace
        ((∑ j, (W j)ᴴ * O * W j) *
          (V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ i, Matrix.trace
        ((V i)ᴴ * (∑ j, (W j)ᴴ * O * W j) * V i *
          finiteGeneralPartialTraceRight M) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            Matrix.trace
                ((∑ j, (W j)ᴴ * O * W j) *
                  (V i * finiteGeneralPartialTraceRight M * (V i)ᴴ)) =
              Matrix.trace
                (((∑ j, (W j)ᴴ * O * W j) * V i *
                  finiteGeneralPartialTraceRight M) * (V i)ᴴ) := by
                    simp only [Matrix.mul_assoc]
            _ = Matrix.trace
                ((V i)ᴴ *
                  ((∑ j, (W j)ᴴ * O * W j) * V i *
                    finiteGeneralPartialTraceRight M)) := by
                    rw [Matrix.trace_mul_comm]
            _ = Matrix.trace
                ((V i)ᴴ * (∑ j, (W j)ᴴ * O * W j) * V i *
                  finiteGeneralPartialTraceRight M) := by
                    simp only [Matrix.mul_assoc]
    _ = Matrix.trace
        ((∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * O * W j) * V i) *
          finiteGeneralPartialTraceRight M) := by
          rw [Matrix.sum_mul, Matrix.trace_sum]

/-- The finite partial trace onto a retained factor is surjective whenever
the discarded coordinate type is nonempty. A matrix on the retained
system can be embedded as a product with a rank-one diagonal matrix
of trace one on the discarded factor.

**Assumption:** the discarded finite coordinate type D is nonempty.
No positivity, Hermiticity, or normalization condition is imposed on
the retained matrix. -/
theorem finiteGeneralPartialTraceRight_surjective
    (hD : Nonempty D) (M : Matrix A A ℂ) :
    ∃ X : Matrix (A × D) (A × D) ℂ,
      finiteGeneralPartialTraceRight X = M := by
  obtain ⟨d⟩ := hD
  refine ⟨Matrix.kroneckerMap (· * ·) M (Matrix.stdBasisMatrix d d (1 : ℂ)), ?_⟩
  rw [finiteGeneralPartialTraceRight_kronecker]
  have htrace : Matrix.trace (Matrix.stdBasisMatrix d d (1 : ℂ)) = 1 := by
    simp [Matrix.trace, Matrix.stdBasisMatrix]
  rw [htrace, one_smul]

/-- The Hilbert--Schmidt adjoint of the finite partial-trace map is
the operator lift that acts trivially on the discarded factor. In
particular, tracing out a subsystem is dual to pulling an observable
back to the joint system.

**Assumptions:** finite retained and discarded coordinate types and
an arbitrary complex matrix on their product. No positivity,
Hermiticity, trace-one, or nonemptiness assumption is required. -/
theorem finiteGeneralPartialTraceRight_hilbertSchmidt_adjoint
    (L : Matrix A A ℂ) (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (Lᴴ * finiteGeneralPartialTraceRight M) =
      Matrix.trace ((finiteGeneralPartialTraceRight_lift L)ᴴ * M) := by
  have h := finiteGeneralPartialTraceRight_local_expectation
    (A := A) (D := D) (L := Lᴴ) M
  have hlift :
      (finiteGeneralPartialTraceRight_lift (Lᴴ) :
        Matrix (A × D) (A × D) ℂ) =
        (finiteGeneralPartialTraceRight_lift L)ᴴ := by
    ext p q
    by_cases hpq : p.2 = q.2
    · simp [finiteGeneralPartialTraceRight_lift, hpq]
    · simp [finiteGeneralPartialTraceRight_lift, hpq, Ne.symm hpq]
  rw [hlift] at h
  exact h

/-- Associativity of discarding two finite tensor factors. Tracing out
E first and then D is exactly the same matrix as tracing out the
combined factor D × E in one step.

**Assumptions:** finite retained, discarded, and second-discarded
coordinate types, and an arbitrary complex matrix on A × (D × E).
No positivity, Hermiticity, normalization, or nonemptiness assumption
is required. The product-coordinate association is made explicit in
the statement. -/
theorem finiteGeneralPartialTraceRight_associative
    {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix (A × (D × E)) (A × (D × E)) ℂ) :
    finiteGeneralPartialTraceRight
        (A := A) (D := D)
        (finiteGeneralPartialTraceRight
          (A := A × D) (D := E)
          (fun p q : (A × D) × E =>
            M (p.1.1, (p.1.2, p.2))
              (q.1.1, (q.1.2, q.2)))) =
      finiteGeneralPartialTraceRight
        (A := A) (D := D × E) M := by
  ext a b
  simp only [finiteGeneralPartialTraceRight]
  rw [Fintype.sum_prod_type]


/-- The order of discarding two independent finite tensor factors does
not affect the retained matrix. The right-hand factor D and the
additional factor E may be traced out in either order; the second route
uses the canonical coordinate swap to regard the input as a matrix on
(A × E) × D.

**Assumptions:** finite retained and discarded coordinate types A, D,
and E, and an arbitrary complex matrix on (A × D) × E. No positivity,
Hermiticity, trace normalization, or nonemptiness assumption is
required. -/
theorem finiteGeneralPartialTraceRight_discardedFactors_commute
    {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix ((A × D) × E) ((A × D) × E) ℂ) :
    finiteGeneralPartialTraceRight
        (A := A) (D := D)
        (finiteGeneralPartialTraceRight
          (A := A × D) (D := E) M) =
      finiteGeneralPartialTraceRight
        (A := A) (D := E)
        (finiteGeneralPartialTraceRight
          (A := A × E) (D := D)
          (fun p q : (A × E) × D =>
            M ((p.1.1, p.2), p.1.2)
              ((q.1.1, q.2), q.1.2))) := by
  ext a b
  simp only [finiteGeneralPartialTraceRight]
  rw [Finset.sum_comm]



/-- A finite Kraus operation acting only on the discarded subsystem
has a precise effect-valued partial-trace formula, even when it is
not trace preserving. The reduced output is the original partial
trace multiplied by the lift of the Kraus effect
sum_e (V e)ᴴ * V e; the trace-preserving invariance theorem is the
special case where this effect is the identity.

**Assumptions:** finite retained, discarded, and Kraus-index types;
an arbitrary family of complex discarded-system Kraus matrices; and
an arbitrary complex joint matrix. No completeness, positivity,
Hermiticity, or normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_effect
    {E : Type*} [Fintype E] [DecidableEq E]
    (V : E → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
      (∑ e, finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) (V e) *
        M *
        (finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) (V e))ᴴ) =
      finiteGeneralPartialTraceRight
        (M * finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
          (∑ e, (V e)ᴴ * V e)) := by
  classical
  let lift := finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
  have hlift_star (U : Matrix D D ℂ) :
      lift Uᴴ = (lift U)ᴴ := by
    ext p q
    by_cases hpq : p.1 = q.1
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Matrix.conjTranspose_apply]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Ne.symm hpq, Matrix.conjTranspose_apply]
  have hlift_mul (U W : Matrix D D ℂ) :
      lift U * lift W = lift (U * W) := by
    ext p q
    rcases p with ⟨a, u⟩
    rcases q with ⟨b, v⟩
    by_cases hab : a = b
    · subst b
      simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, Fintype.sum_prod_type]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, hab, Ne.symm hab, Fintype.sum_prod_type]
  have hpartial_sum (F : E → Matrix (A × D) (A × D) ℂ) :
      finiteGeneralPartialTraceRight (∑ e, F e) =
        ∑ e, finiteGeneralPartialTraceRight (F e) := by
    ext a b
    simp only [finiteGeneralPartialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  have hterm (e : E) :
      finiteGeneralPartialTraceRight (lift (V e) * M * (lift (V e))ᴴ) =
        finiteGeneralPartialTraceRight (M * lift ((V e)ᴴ * V e)) := by
    calc
      finiteGeneralPartialTraceRight (lift (V e) * M * (lift (V e))ᴴ) =
          finiteGeneralPartialTraceRight (lift (V e) * (M * lift ((V e)ᴴ))) := by
            rw [← hlift_star]
            simp [Matrix.mul_assoc]
      _ = finiteGeneralPartialTraceRight
          ((M * lift ((V e)ᴴ)) * lift (V e)) := by
            simpa [Matrix.mul_assoc] using
              (finiteGeneralPartialTraceRight_discarded_cyclic
                (A := A) (D := D) (V e) (M * lift ((V e)ᴴ)))
      _ = finiteGeneralPartialTraceRight
          (M * (lift ((V e)ᴴ) * lift (V e))) := by
            congr 1
            simp [Matrix.mul_assoc]
      _ = finiteGeneralPartialTraceRight (M * lift ((V e)ᴴ * V e)) := by
            rw [hlift_mul]
  calc
    finiteGeneralPartialTraceRight
        (∑ e, lift (V e) * M * (lift (V e))ᴴ) =
      ∑ e, finiteGeneralPartialTraceRight
        (lift (V e) * M * (lift (V e))ᴴ) := hpartial_sum _
    _ = ∑ e, finiteGeneralPartialTraceRight
        (M * lift ((V e)ᴴ * V e)) := by
          apply Finset.sum_congr rfl
          intro e he
          exact hterm e
    _ = finiteGeneralPartialTraceRight
        (M * ∑ e, lift ((V e)ᴴ * V e)) := by
          symm
          rw [Matrix.mul_sum]
          exact hpartial_sum _
    _ = finiteGeneralPartialTraceRight
        (M * lift (∑ e, (V e)ᴴ * V e)) := by
          have hlift_sum : (∑ e, lift ((V e)ᴴ * V e)) =
              lift (∑ e, (V e)ᴴ * V e) := by
            ext ⟨a, u⟩ ⟨b, v⟩
            by_cases hab : a = b
            · subst b
              simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                Matrix.sum_apply]
            · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
                Matrix.sum_apply, hab]
          rw [hlift_sum]

/-- Sequential finite Kraus operations on the retained and discarded
factors combine into a single reduced-state formula. The discarded
operation may be trace decreasing; its Kraus effect is inserted on
the right before taking the partial trace, while the retained Kraus
operation acts on the resulting reduced matrix.

**Assumptions:** finite retained, discarded, and both Kraus-index
types; arbitrary complex Kraus matrices on each factor; and an
arbitrary complex joint matrix. Neither Kraus family is assumed
complete, and no positivity, Hermiticity, or normalization premise
is imposed. -/
theorem finiteGeneralPartialTraceRight_bipartiteKraus_compose
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (K : E → Matrix A A ℂ)
    (V : F → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
      (∑ e, finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
        (∑ f, finiteGeneralPartialTraceRight_discardedLift
          (A := A) (D := D) (V f) * M *
          (finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (V f))ᴴ) *
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ) =
      ∑ e, K e *
        finiteGeneralPartialTraceRight
          (M * finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (∑ f, (V f)ᴴ * V f)) *
        (K e)ᴴ := by
  have hret := finiteGeneralPartialTraceRight_retainedKraus_intertwines
    (A := A) (D := D) K
    (∑ f, finiteGeneralPartialTraceRight_discardedLift
      (A := A) (D := D) (V f) * M *
      (finiteGeneralPartialTraceRight_discardedLift
        (A := A) (D := D) (V f))ᴴ)
  have hdisc := finiteGeneralPartialTraceRight_discardedKraus_effect
    (A := A) (D := D) V M
  rw [hdisc] at hret
  exact hret



/-- The effect of two successive finite Kraus operations on the
discarded factor is the effect of their pairwise-product Kraus family.
The first family is applied first, hence the combined operators are
`W j * V i`.

**Assumptions:** finite discarded and Kraus-index types and arbitrary
complex Kraus matrices for both stages. No completeness,
positivity, Hermiticity, or normalization premise is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_effect_sequential_compose
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ) :
    (∑ p : F × E, (W p.1 * V p.2)ᴴ * (W p.1 * V p.2)) =
      ∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i := by
  calc
    (∑ p : F × E, (W p.1 * V p.2)ᴴ * (W p.1 * V p.2)) =
        ∑ j, ∑ i, (V i)ᴴ * ((W j)ᴴ * W j) * V i := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro i hi
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ i, ∑ j, (V i)ᴴ * ((W j)ᴴ * W j) * V i :=
          Finset.sum_comm
    _ = ∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Matrix.mul_sum, Matrix.sum_mul]



/-- Sequential discarded-subsystem Kraus operations reduce to the
single pairwise-product Kraus family. The first operation has Kraus
operators V i and the second has Kraus operators W j, so the
composite operators are W j * V i. The identity also covers
trace-decreasing operations.

**Assumptions:** finite retained and discarded coordinate types,
finite Kraus-index types for both stages, arbitrary complex Kraus
matrices, and an arbitrary complex joint input matrix. Neither
Kraus family is assumed complete; no positivity, Hermiticity, or
trace-normalization premise is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_sequential_compose
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
      (∑ j, finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D) (W j) *
        (∑ i, finiteGeneralPartialTraceRight_discardedLift
          (A := A) (D := D) (V i) * M *
          (finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (V i))ᴴ) *
        (finiteGeneralPartialTraceRight_discardedLift
          (A := A) (D := D) (W j))ᴴ) =
    finiteGeneralPartialTraceRight
      (M * finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
        (∑ p : F × E,
          (W p.1 * V p.2)ᴴ * (W p.1 * V p.2))) := by
  classical
  let lift := finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
  let firstStage :=
    ∑ i, lift (V i) * M * (lift (V i))ᴴ
  have hlift_star (U : Matrix D D ℂ) :
      lift Uᴴ = (lift U)ᴴ := by
    ext p q
    by_cases hpq : p.1 = q.1
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Matrix.conjTranspose_apply]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift, hpq,
        Ne.symm hpq, Matrix.conjTranspose_apply]
  have hlift_mul (U T : Matrix D D ℂ) :
      lift U * lift T = lift (U * T) := by
    ext p q
    rcases p with ⟨a, u⟩
    rcases q with ⟨b, v⟩
    by_cases hab : a = b
    · subst b
      simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, Fintype.sum_prod_type]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.mul_apply, hab, Ne.symm hab, Fintype.sum_prod_type]
  have hlift_sum (G : E → Matrix D D ℂ) :
      (∑ i, lift (G i)) = lift (∑ i, G i) := by
    ext p q
    rcases p with ⟨a, u⟩
    rcases q with ⟨b, v⟩
    by_cases hab : a = b
    · subst b
      simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.sum_apply]
    · simp [lift, finiteGeneralPartialTraceRight_discardedLift,
        Matrix.sum_apply, hab]
  have hpartial_sum
      (T : E → Matrix (A × D) (A × D) ℂ) :
      finiteGeneralPartialTraceRight (∑ x, T x) =
        ∑ x, finiteGeneralPartialTraceRight (T x) := by
    ext a b
    simp only [finiteGeneralPartialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  have hsecond :=
    finiteGeneralPartialTraceRight_discardedKraus_effect
      (A := A) (D := D) W firstStage
  calc
    finiteGeneralPartialTraceRight
        (∑ j, lift (W j) * firstStage * (lift (W j))ᴴ) =
      finiteGeneralPartialTraceRight
        (firstStage * lift (∑ j, (W j)ᴴ * W j)) := by
          exact hsecond
    _ = finiteGeneralPartialTraceRight
        ((∑ i, lift (V i) * M * (lift (V i))ᴴ) *
          lift (∑ j, (W j)ᴴ * W j)) := rfl
    _ = ∑ i, finiteGeneralPartialTraceRight
        (lift (V i) * M * (lift (V i))ᴴ *
          lift (∑ j, (W j)ᴴ * W j)) := by
          rw [Matrix.sum_mul]
          exact hpartial_sum (fun i =>
            lift (V i) * M * (lift (V i))ᴴ *
              lift (∑ j, (W j)ᴴ * W j))
    _ = ∑ i, finiteGeneralPartialTraceRight
        (M * lift ((V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            finiteGeneralPartialTraceRight
                (lift (V i) * M * (lift (V i))ᴴ *
                  lift (∑ j, (W j)ᴴ * W j)) =
              finiteGeneralPartialTraceRight
                (lift (V i) * (M * (lift (V i))ᴴ *
                  lift (∑ j, (W j)ᴴ * W j))) := by
                    simp [Matrix.mul_assoc]
            _ = finiteGeneralPartialTraceRight
                ((M * (lift (V i))ᴴ *
                  lift (∑ j, (W j)ᴴ * W j)) * lift (V i)) := by
                    exact finiteGeneralPartialTraceRight_discarded_cyclic
                      (A := A) (D := D) (V i)
                      (M * (lift (V i))ᴴ * lift (∑ j, (W j)ᴴ * W j))
            _ = finiteGeneralPartialTraceRight
                (M * ((lift (V i))ᴴ *
                  lift (∑ j, (W j)ᴴ * W j) * lift (V i))) := by
                    congr 1
                    simp [Matrix.mul_assoc]
            _ = finiteGeneralPartialTraceRight
                (M * lift ((V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i)) := by
                    congr 1
                    rw [← hlift_star, ← hlift_mul, ← hlift_mul]
    _ = finiteGeneralPartialTraceRight
        (M * lift (∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i)) := by
          symm
          rw [← hlift_sum, Matrix.mul_sum]
          exact hpartial_sum (fun i =>
            M * lift ((V i)ᴴ * (∑ j, (W j)ᴴ * W j) * V i))
    _ = finiteGeneralPartialTraceRight
        (M * lift (∑ p : F × E,
          (W p.1 * V p.2)ᴴ * (W p.1 * V p.2))) := by
          rw [← finiteGeneralPartialTraceRight_discardedKraus_effect_sequential_compose
            (D := D) V W]

/-- A weighted sequential-composition identity for finite discarded-factor
Kraus families. The arbitrary matrix T is inserted between the second-stage
adjoint and operator, so the ordinary sequential effect law is recovered
by taking T to be the identity. This also supplies the algebraic step for
three or more successive Kraus stages.

**Assumptions:** finite discarded coordinate type and finite index types
E and F; arbitrary complex matrices V, W, and T. No completeness,
positivity, Hermiticity, invertibility, or normalization assumption is
imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : F × E,
      (W p.1 * V p.2)ᴴ * T * (W p.1 * V p.2)) =
      ∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * T * W j) * V i := by
  calc
    (∑ p : F × E,
        (W p.1 * V p.2)ᴴ * T * (W p.1 * V p.2)) =
      ∑ j, ∑ i, (V i)ᴴ * ((W j)ᴴ * T * W j) * V i := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ i, ∑ j, (V i)ᴴ * ((W j)ᴴ * T * W j) * V i :=
      Finset.sum_comm
    _ = ∑ i, (V i)ᴴ * (∑ j, (W j)ᴴ * T * W j) * V i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mul_sum, Matrix.sum_mul]


/-- Three successive finite Kraus operations on the discarded factor
flatten to the single triple-product Kraus family. The rightmost family
V acts first, then W, then U; the resulting Kraus operators are
U k * (W j * V i). The identity is the associativity law for
three-stage discarded-factor effects.

**Assumptions:** finite discarded coordinate type and finite index types
E, F, and G; arbitrary complex Kraus matrices V, W, and U. No
completeness, positivity, Hermiticity, invertibility, or normalization
assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_three_stage_effect_compose
    {E F G : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ) :
    (∑ p : G × (F × E),
      (U p.1 * (W p.2.1 * V p.2.2))ᴴ *
        (U p.1 * (W p.2.1 * V p.2.2))) =
      ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ * (∑ k, (U k)ᴴ * U k) * W j) * V i := by
  calc
    (∑ p : G × (F × E),
        (U p.1 * (W p.2.1 * V p.2.2))ᴴ *
          (U p.1 * (W p.2.1 * V p.2.2))) =
      ∑ q : F × E, ∑ k : G,
        (W q.1 * V q.2)ᴴ * ((U k)ᴴ * U k) * (W q.1 * V q.2) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro k hk
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ q : F × E,
        (W q.1 * V q.2)ᴴ * (∑ k, (U k)ᴴ * U k) *
          (W q.1 * V q.2) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ * (∑ k, (U k)ᴴ * U k) * W j) * V i := by
          exact finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
            (D := D) V W (∑ k, (U k)ᴴ * U k)

/-- Three successive finite discarded-factor Kraus families obey a
weighted effect-composition law for an arbitrary intermediate
observable T. Unlike the unweighted three-stage effect identity, T
need not be the identity: it is pulled back through all three stages.
The rightmost family V acts first, followed by W and then U.

**Assumptions:** finite discarded coordinate type and finite index
types E, F, and G; arbitrary complex Kraus matrices V, W, U and an
arbitrary complex matrix T. No completeness, positivity,
Hermiticity, invertibility, or normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_three_stage_weighted_compose
    {E F G : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : G × (F × E),
      (U p.1 * (W p.2.1 * V p.2.2))ᴴ * T *
        (U p.1 * (W p.2.1 * V p.2.2))) =
      ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ * (∑ k, (U k)ᴴ * T * U k) * W j) * V i := by
  calc
    (∑ p : G × (F × E),
        (U p.1 * (W p.2.1 * V p.2.2))ᴴ * T *
          (U p.1 * (W p.2.1 * V p.2.2))) =
      ∑ q : F × E,
        (W q.1 * V q.2)ᴴ *
          (∑ k, (U k)ᴴ * T * U k) *
          (W q.1 * V q.2) := by
            exact finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
              (D := D) (V := fun q : F × E => W q.1 * V q.2)
              (W := U) T
    _ = ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ * (∑ k, (U k)ᴴ * T * U k) * W j) * V i := by
          exact finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
            (D := D) (V := V) (W := W)
            (∑ k, (U k)ᴴ * T * U k)


/-- Exact trace-defect formula for an arbitrary finite Kraus operation
acting only on the discarded factor. The trace lost by the reduced
operator is the pairing of the joint input with the complement of the
Kraus effect. This identity applies to trace-preserving,
trace-decreasing, and trace-increasing Kraus families alike.

**Assumptions:** finite retained and discarded coordinate types, a
finite Kraus-index type, and an arbitrary complex joint matrix M.
The Kraus operators are arbitrary complex matrices; no completeness,
positivity, Hermiticity, or normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_trace_defect
    {E : Type*} [Fintype E] [DecidableEq E]
    (V : E → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (finiteGeneralPartialTraceRight M) -
      Matrix.trace
        (finiteGeneralPartialTraceRight
          (∑ e, finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (V e) * M *
            (finiteGeneralPartialTraceRight_discardedLift
              (A := A) (D := D) (V e))ᴴ)) =
      Matrix.trace
        (M * ((1 : Matrix (A × D) (A × D) ℂ) -
          finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
            (∑ e, (V e)ᴴ * V e))) := by
  calc
    Matrix.trace (finiteGeneralPartialTraceRight M) -
        Matrix.trace
          (finiteGeneralPartialTraceRight
            (∑ e, finiteGeneralPartialTraceRight_discardedLift
              (A := A) (D := D) (V e) * M *
              (finiteGeneralPartialTraceRight_discardedLift
                (A := A) (D := D) (V e))ᴴ)) =
      Matrix.trace M -
        Matrix.trace
          (M * finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (∑ e, (V e)ᴴ * V e)) := by
              rw [finiteGeneralPartialTraceRight_trace,
                finiteGeneralPartialTraceRight_discardedKraus_effect,
                finiteGeneralPartialTraceRight_trace]
    _ = Matrix.trace
        (M * ((1 : Matrix (A × D) (A × D) ℂ) -
          finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
            (∑ e, (V e)ᴴ * V e))) := by
              rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]





/-- Observable-resolved trace-defect formula for a finite Kraus
operation acting only on the discarded factor. Instead of measuring
only the total trace, this identity computes the change in the
expectation of every retained-system matrix observable. The defect is
the full-system trace pairing of the lifted observable, the input,
and the complement of the discarded Kraus effect.

**Assumptions:** finite retained and discarded coordinate types, a
finite Kraus-index type, an arbitrary complex retained observable,
arbitrary complex Kraus matrices, and an arbitrary complex joint
input matrix. No completeness, positivity, Hermiticity, or
normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_observable_trace_defect
    {E : Type*} [Fintype E] [DecidableEq E]
    (O : Matrix A A ℂ)
    (V : E → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    Matrix.trace (O * finiteGeneralPartialTraceRight M) -
      Matrix.trace
        (O * finiteGeneralPartialTraceRight
          (∑ e, finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (V e) * M *
            (finiteGeneralPartialTraceRight_discardedLift
              (A := A) (D := D) (V e))ᴴ)) =
      Matrix.trace
        ((finiteGeneralPartialTraceRight_lift (A := A) (D := D) O * M) *
          ((1 : Matrix (A × D) (A × D) ℂ) -
            finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
              (∑ e, (V e)ᴴ * V e))) := by
  have hfirst :=
    finiteGeneralPartialTraceRight_local_expectation
      (A := A) (D := D) O M
  have hsecond :=
    finiteGeneralPartialTraceRight_local_expectation
      (A := A) (D := D) O
      (∑ e, finiteGeneralPartialTraceRight_discardedLift
        (A := A) (D := D) (V e) * M *
        (finiteGeneralPartialTraceRight_discardedLift
          (A := A) (D := D) (V e))ᴴ)
  calc
    Matrix.trace (O * finiteGeneralPartialTraceRight M) -
        Matrix.trace
          (O * finiteGeneralPartialTraceRight
            (∑ e, finiteGeneralPartialTraceRight_discardedLift
              (A := A) (D := D) (V e) * M *
              (finiteGeneralPartialTraceRight_discardedLift
                (A := A) (D := D) (V e))ᴴ)) =
      Matrix.trace
          (finiteGeneralPartialTraceRight_lift (A := A) (D := D) O * M) -
        Matrix.trace
          (finiteGeneralPartialTraceRight_lift (A := A) (D := D) O *
            (M * finiteGeneralPartialTraceRight_discardedLift
              (A := A) (D := D) (∑ e, (V e)ᴴ * V e))) := by
                have hthird :=
                  finiteGeneralPartialTraceRight_local_expectation
                    (A := A) (D := D) O
                    (M * finiteGeneralPartialTraceRight_discardedLift
                      (A := A) (D := D) (∑ e, (V e)ᴴ * V e))
                rw [hfirst, ← hthird,
                  ← finiteGeneralPartialTraceRight_discardedKraus_effect,
                  hsecond]
    _ =
      Matrix.trace
        ((finiteGeneralPartialTraceRight_lift (A := A) (D := D) O * M) *
          ((1 : Matrix (A × D) (A × D) ℂ) -
            finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
              (∑ e, (V e)ᴴ * V e))) := by
          rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
          congr 1
          simp [Matrix.mul_assoc]


/-- A trace-preserving operation on the discarded subsystem disappears
from the reduced description, leaving precisely the retained-system
Kraus operation. This is the channel-level compatibility law between
discarding a subsystem and applying independent local operations.

**Assumptions:** finite retained and discarded coordinate types and
finite Kraus-index types E and F; arbitrary complex retained Kraus
operators K and discarded Kraus operators V; an arbitrary complex
joint input matrix M; and trace preservation of the discarded
operation, expressed by `∑ f, (V f)ᴴ * V f = 1`. No positivity,
Hermiticity, or normalization assumption on M is required. -/
theorem finiteGeneralPartialTraceRight_bipartiteKraus_tracePreserving_discarded_reduces_to_retainedKraus
    {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (K : E → Matrix A A ℂ)
    (V : F → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ)
    (hV : ∑ f, (V f)ᴴ * V f = 1) :
    finiteGeneralPartialTraceRight
      (∑ e, finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
        (∑ f, finiteGeneralPartialTraceRight_discardedLift
          (A := A) (D := D) (V f) * M *
          (finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (V f))ᴴ) *
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ) =
      ∑ e, K e * finiteGeneralPartialTraceRight M * (K e)ᴴ := by
  rw [finiteGeneralPartialTraceRight_bipartiteKraus_compose, hV]
  have hlift_one :
      finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
          (1 : Matrix D D ℂ) =
        (1 : Matrix (A × D) (A × D) ℂ) := by
    ext ⟨a, u⟩ ⟨b, v⟩
    by_cases hab : a = b
    · subst b
      simp [finiteGeneralPartialTraceRight_discardedLift,
        Matrix.one_apply, Prod.ext_iff]
    · simp [finiteGeneralPartialTraceRight_discardedLift, hab,
        Ne.symm hab, Matrix.one_apply, Prod.ext_iff]
  simp [hlift_one]


/-- Four successive finite Kraus operations on the discarded factor
obey the weighted effect-composition law for an arbitrary observable.
The rightmost family V acts first, followed chronologically by W, U,
and X. The flattened Kraus family is indexed by
H × (G × (F × E)) and has operators
X h * (U k * (W j * V i)).

**Assumptions:** finite discarded coordinate type and finite
Kraus-index types E, F, G, and H; arbitrary complex Kraus matrices
V, W, U, X; and an arbitrary complex observable T. No completeness,
positivity, Hermiticity, invertibility, or normalization assumption
is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_four_stage_weighted_compose
    {E F G H : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : H × (G × (F × E)),
      (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ * T *
        (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
      ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ *
          (∑ k, (U k)ᴴ * (∑ h, (X h)ᴴ * T * X h) * U k) * W j) *
        V i := by
  calc
    (∑ p : H × (G × (F × E)),
        (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ * T *
          (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2))) =
      ∑ q : G × (F × E),
        (U q.1 * (W q.2.1 * V q.2.2))ᴴ *
          (∑ h, (X h)ᴴ * T * X h) *
          (U q.1 * (W q.2.1 * V q.2.2))) := by
            exact finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
              (D := D)
              (V := fun q : G × (F × E) =>
                U q.1 * (W q.2.1 * V q.2.2))
              (W := X) T
    _ = ∑ i, (V i)ᴴ *
        (∑ j, (W j)ᴴ *
          (∑ k, (U k)ᴴ * (∑ h, (X h)ᴴ * T * X h) * U k) * W j) *
        V i := by
          exact finiteGeneralPartialTraceRight_discardedKraus_three_stage_weighted_compose
            (D := D) V W U (∑ h, (X h)ᴴ * T * X h)


/-- Four successive finite Kraus operations acting only on the discarded
subsystem can be grouped into two composite Kraus stages before taking
the partial trace. The first block consists of V followed by W, and the
second block consists of U followed by X. Thus the resulting product
operators are X h * (U k * (W j * V i)); the identity retains the full
reduced output, not merely its trace or effect.

**Assumptions:** finite retained and discarded coordinate types and
finite index types E, F, G, and H; arbitrary complex Kraus matrices
V, W, U, X; and an arbitrary complex joint input matrix M. No
Kraus-completeness, positivity, Hermiticity, or trace-normalization
assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_four_stage_sequential_compose
    {E F G H : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) :
    finiteGeneralPartialTraceRight
      (∑ q : H × G,
        finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
            (X q.1 * U q.2) *
          (∑ p : F × E,
            finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
                (W p.1 * V p.2) * M *
              (finiteGeneralPartialTraceRight_discardedLift
                (A := A) (D := D) (W p.1 * V p.2))ᴴ) *
          (finiteGeneralPartialTraceRight_discardedLift
            (A := A) (D := D) (X q.1 * U q.2))ᴴ) =
    finiteGeneralPartialTraceRight
      (M * finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
        (∑ p : (H × G) × (F × E),
          (X p.1.1 * (U p.1.2 * (W p.2.1 * V p.2.2)))ᴴ *
            (X p.1.1 * (U p.1.2 * (W p.2.1 * V p.2.2))))) := by
  simpa [Matrix.mul_assoc] using
    (finiteGeneralPartialTraceRight_discardedKraus_sequential_compose
      (A := A) (D := D)
      (V := fun p : F × E => W p.1 * V p.2)
      (W := fun q : H × G => X q.1 * U q.2)
      M)


/-- Four trace-preserving Kraus stages acting only on the discarded
subsystem are invisible after partial trace, even when an arbitrary
Kraus operation is applied independently to the retained subsystem.
The four discarded stages act chronologically as V, W, U, X.

**Assumptions:** finite retained and discarded coordinate types;
finite Kraus-index types E, F, G, H and J; arbitrary complex
retained Kraus matrices K and discarded Kraus matrices V, W, U, X;
an arbitrary complex joint input matrix M; and trace-preserving
completeness identities for each discarded stage:
the sums of V†V, W†W, U†U, and X†X are all the identity.
No positivity, Hermiticity, or trace-normalization assumption on M
is imposed. -/
theorem finiteGeneralPartialTraceRight_tracePreserving_fourStage_discardedKraus_commutes_with_retainedKraus
    {E F G H J : Type*}
    [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J]
    (K : J → Matrix A A ℂ)
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ)
    (hV : ∑ i, (V i)ᴴ * V i = 1)
    (hW : ∑ j, (W j)ᴴ * W j = 1)
    (hU : ∑ k, (U k)ᴴ * U k = 1)
    (hX : ∑ h, (X h)ᴴ * X h = 1) :
    finiteGeneralPartialTraceRight
      (∑ e, (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e) *
        (∑ p : H × (G × (F × E)),
          finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
              (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2))) * M *
            ((finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
              (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2))) )ᴴ)) *
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K e))ᴴ)) =
    ∑ e, K e * finiteGeneralPartialTraceRight M * (K e)ᴴ := by
  have hflat :
      ∑ p : H × (G × (F × E)),
        (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
          (X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2))) = 1 := by
    have h := finiteGeneralPartialTraceRight_discardedKraus_four_stage_weighted_compose
      (D := D) V W U X (1 : Matrix D D ℂ)
    simpa [hX, hU, hW, hV] using h
  exact finiteGeneralPartialTraceRight_bipartiteKraus_tracePreserving_discarded_reduces_to_retainedKraus
    (A := A) (D := D) K
    (fun p : H × (G × (F × E)) =>
      X p.1 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2))) M hflat


/-- Five successive trace-preserving Kraus operations on the discarded
subsystem are invisible after partial trace, even when an arbitrary
Kraus operation acts independently on the retained subsystem. The
discarded stages act chronologically as V, W, U, X, and Y.

**Assumptions:** finite retained and discarded coordinate types;
finite Kraus-index types E, F, G, H, I, and J; arbitrary complex
retained Kraus matrices K and discarded Kraus matrices V, W, U, X,
and Y; an arbitrary complex joint input matrix M; and a separate
trace-preserving completeness identity for each of the five discarded
stages. No positivity, Hermiticity, or trace-normalization assumption
on M is imposed. -/
theorem finiteGeneralPartialTraceRight_tracePreserving_fiveStage_discardedKraus_commutes_with_retainedKraus
    {E F G H I J : Type*}
    [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (K : J → Matrix A A ℂ)
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (Y : I → Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ)
    (hV : ∑ e, (V e)ᴴ * V e = 1)
    (hW : ∑ f, (W f)ᴴ * W f = 1)
    (hU : ∑ g, (U g)ᴴ * U g = 1)
    (hX : ∑ h, (X h)ᴴ * X h = 1)
    (hY : ∑ i, (Y i)ᴴ * Y i = 1) :
    finiteGeneralPartialTraceRight
      (∑ j, finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K j) *
        (∑ p : (I × H) × (G × (F × E)),
          finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
            (Y p.1.1 * (X p.1.2 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) *
          M *
          (finiteGeneralPartialTraceRight_discardedLift (A := A) (D := D)
            (Y p.1.1 * (X p.1.2 * (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))))ᴴ) *
        (finiteGeneralPartialTraceRight_lift (A := A) (D := D) (K j))ᴴ) =
    ∑ j, K j * finiteGeneralPartialTraceRight M * (K j)ᴴ := by
  have hXY :
      ∑ p : I × H, (Y p.1 * X p.2)ᴴ * (Y p.1 * X p.2) = 1 := by
    have h :=
      finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
        (D := D) (V := X) (W := Y) (1 : Matrix D D ℂ)
    simpa [hY, hX] using h
  simpa [Matrix.mul_assoc] using
    (finiteGeneralPartialTraceRight_tracePreserving_fourStage_discardedKraus_commutes_with_retainedKraus
      (A := A) (D := D) (K := K) (V := V) (W := W) (U := U)
      (X := fun p : I × H => Y p.1 * X p.2) (M := M)
      hV hW hU hXY)


/-- Six successive finite Kraus families obey a weighted effect
composition law for an arbitrary intermediate observable. The
chronological order is V, W, U, X, Y, Z, and the flattened Kraus
operator is Z j * (Y i * (X h * (U g * (W f * V e)))).
This extends the weighted composition identity beyond the existing
four-stage law while retaining an arbitrary observable at the output.

**Assumptions:** finite discarded coordinate type and finite Kraus
index types E, F, G, H, I, J; arbitrary complex Kraus matrices
V, W, U, X, Y, Z; and an arbitrary complex observable T. No
Kraus-completeness, positivity, Hermiticity, invertibility, or
normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_six_stage_weighted_compose
    {E F G H I J : Type*}
    [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (Y : I → Matrix D D ℂ)
    (Z : J → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : (J × (I × H)) × (G × (F × E)),
      ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
      T *
      ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
    ∑ e, ((V e)ᴴ *
      (∑ f, ((W f)ᴴ *
        (∑ g, ((U g)ᴴ *
          (∑ h, ((X h)ᴴ *
            (∑ i, ((Y i)ᴴ * (∑ j, (Z j)ᴴ * T * Z j)) * Y i)) * X h)) *
          U g)) * W f)) * V e := by
  calc
    (∑ p : (J × (I × H)) × (G × (F × E)),
        ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
          T *
        ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
      ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ q : J × (I × H),
              (Z q.1 * (Y q.2.1 * X q.2.2))ᴴ *
                T * (Z q.1 * (Y q.2.1 * X q.2.2)))) *
            U g)) * W f)) * V e := by
              exact finiteGeneralPartialTraceRight_discardedKraus_four_stage_weighted_compose
                (D := D) (V := V) (W := W) (U := U)
                (X := fun q : J × (I × H) =>
                  Z q.1 * (Y q.2.1 * X q.2.2)) T
    _ = ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ h, ((X h)ᴴ *
              (∑ i, ((Y i)ᴴ * (∑ j, (Z j)ᴴ * T * Z j)) * Y i)) * X h)) *
            U g)) * W f)) * V e := by
              rw [finiteGeneralPartialTraceRight_discardedKraus_three_stage_weighted_compose
                (D := D) (V := X) (W := Y) (U := Z) T]



/-- Seven successive finite Kraus families on the discarded subsystem
obey a weighted effect-composition law for an arbitrary observable.
The chronological stages are V, W, U, X, Y, Z, and Q. The flattened
Kraus operator groups the final two stages as
(Q k * Z j), followed by the earlier four-stage block.

**Assumptions:** finite discarded coordinate type and finite index
types E, F, G, H, I, J, and K; arbitrary complex Kraus matrices
V, W, U, X, Y, Z, and Q; and an arbitrary complex observable T.
No completeness, positivity, Hermiticity, invertibility, or
normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_seven_stage_weighted_compose
    {E F G H I J K : Type*}
    [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (Y : I → Matrix D D ℂ)
    (Z : J → Matrix D D ℂ)
    (Q : K → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : ((K × J) × (I × H)) × (G × (F × E)),
      (((Q p.1.1.1 * Z p.1.1.2) *
          (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
      T *
      (((Q p.1.1.1 * Z p.1.1.2) *
          (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
    ∑ e, ((V e)ᴴ *
      (∑ f, ((W f)ᴴ *
        (∑ g, ((U g)ᴴ *
          (∑ h, ((X h)ᴴ *
            (∑ i, ((Y i)ᴴ *
              (∑ j, (Z j)ᴴ * (∑ k, (Q k)ᴴ * T * Q k) * Z j)) *
              Y i)) * X h)) *
          U g)) * W f)) * V e := by
  calc
    (∑ p : ((K × J) × (I × H)) × (G × (F × E)),
        (((Q p.1.1.1 * Z p.1.1.2) *
            (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
        T *
        (((Q p.1.1.1 * Z p.1.1.2) *
            (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
      ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ h, ((X h)ᴴ *
              (∑ i, ((Y i)ᴴ *
                (∑ r : K × J,
                  (Q r.1 * Z r.2)ᴴ * T * (Q r.1 * Z r.2)) *
                Y i)) * X h)) *
            U g)) * W f)) * V e) := by
              exact finiteGeneralPartialTraceRight_discardedKraus_six_stage_weighted_compose
                (D := D) (V := V) (W := W) (U := U)
                (X := X) (Y := Y)
                (Z := fun r : K × J => Q r.1 * Z r.2) T
    _ = ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ h, ((X h)ᴴ *
              (∑ i, ((Y i)ᴴ *
                (∑ j, (Z j)ᴴ * (∑ k, (Q k)ᴴ * T * Q k) * Z j)) *
                Y i)) * X h)) *
            U g)) * W f)) * V e := by
              rw [finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose
                (D := D) (V := Z) (W := Q) T]

end

end CRPCRD