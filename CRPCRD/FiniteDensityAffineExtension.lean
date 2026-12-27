import Mathlib
import CRPCRD.FiniteAffineQuantumReadout

/-!
# Density-domain affine readouts and finite convex mixtures

This module is deliberately separate from FiniteAffineQuantumReadout.
Its primitive data are a real-valued function defined only on finite
density matrices, the binary affine law (53), and probability bounds.

It proves closure of arbitrary finite weighted convex mixtures of
density matrices. It also proves preservation of recursively formed
finite binary convex combinations by structural induction. The latter
does not yet identify every indexed weighted sum with a binary tree;
the requested induction for an arbitrary weight family, split at its
last coefficient, remains a separate proof obligation.

The corrected shift expression
  (1 + n*s) * p(rho_s) - n*s * p(tau)
is formalized, together with its independence under the exact binary
mixture relation between two admissible shifted states. The remaining
operator-level obligations are to construct an admissible shift for
every Hermitian trace-one matrix and derive that binary mixture
relation from the shift equations. No such existence theorem is
claimed here.

Finite-dimensional only. No existing declarations are modified.
This module is unverified pending a local Lean 4.19.0 / Mathlib 4.19.0
build. The user-managed error/ directory is not part of this change.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication of a positive semidefinite complex matrix by a
nonnegative real scalar preserves positive semidefiniteness. -/
theorem finiteDensityAffine_posSemidef_real_smul
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A)
    (r : ℝ) (hr : 0 ≤ r) :
    Matrix.PosSemidef ((r : ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [Matrix.smul_apply, Complex.conj_ofReal, hA.isHermitian.apply]
  · intro ψ
    simp only [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg (by exact_mod_cast hr) (hA.2 ψ)

/-- The binary convex mixture of two finite density matrices. -/
def finiteDensityConvexMix
    (ρ σ : FiniteGeneralDensityState ι) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    FiniteGeneralDensityState ι where
  matrix := (t : ℂ) • ρ.matrix + ((1 - t : ℝ) : ℂ) • σ.matrix
  positive :=
    (finiteDensityAffine_posSemidef_real_smul ρ.matrix ρ.positive t ht0).add
      (finiteDensityAffine_posSemidef_real_smul σ.matrix σ.positive
        (1 - t) (by linarith))
  trace_one := by
    simp [Matrix.trace_add, Matrix.trace_smul, ρ.trace_one, σ.trace_one]

/-- A scalar readout whose domain is exactly the finite density-state
space. Unlike FiniteAffineQuantumReadout, no linear extension to
all matrices is included in this structure. -/
structure FiniteDensityDomainAffineReadout (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  value : FiniteGeneralDensityState ι → ℝ
  binary_affine : ∀ (ρ σ : FiniteGeneralDensityState ι) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    value (finiteDensityConvexMix ρ σ t ht0 ht1) =
      t * value ρ + (1 - t) * value σ
  probability_nonneg : ∀ ρ, 0 ≤ value ρ
  probability_le_one : ∀ ρ, value ρ ≤ 1

/-- The readout of a binary density mixture obeys equation (53). -/
theorem finiteDensityDomainAffineReadout_binary
    (R : FiniteDensityDomainAffineReadout ι)
    (ρ σ : FiniteGeneralDensityState ι) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R.value (finiteDensityConvexMix ρ σ t ht0 ht1) =
      t * R.value ρ + (1 - t) * R.value σ :=
  R.binary_affine ρ σ t ht0 ht1

/-- A finite weighted sum of density matrices, with nonnegative
weights summing to one, is positive semidefinite and trace one. -/
def finiteDensityWeightedMixture
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    FiniteGeneralDensityState ι where
  matrix := ∑ k, (w k : ℂ) • (ρ k).matrix
  positive := by
    have hpos : ∀ s : Finset κ,
        Matrix.PosSemidef (∑ k in s, (w k : ℂ) • (ρ k).matrix) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp
          exact Matrix.PosSemidef.zero
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact
            (finiteDensityAffine_posSemidef_real_smul
              (ρ a).matrix (ρ a).positive (w a) (hw a)).add ih
    simpa using hpos Finset.univ
  trace_one := by
    calc
      Matrix.trace (∑ k, (w k : ℂ) • (ρ k).matrix) =
          ∑ k, (w k : ℂ) * Matrix.trace (ρ k).matrix := by
            simp [Matrix.trace_sum, Matrix.trace_smul]
      _ = (∑ k, w k : ℝ) := by
            simp [FiniteGeneralDensityState.trace_one]
      _ = 1 := by exact_mod_cast hsum

/-- The finite convex-combination closure theorem, stated for an
arbitrary finite index type and an arbitrary normalized
nonnegative weight family. -/
theorem finiteDensityWeightedMixture_isDensity
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    Matrix.PosSemidef (finiteDensityWeightedMixture w ρ hw hsum).matrix ∧
      Matrix.trace (finiteDensityWeightedMixture w ρ hw hsum).matrix = 1 :=
  ⟨(finiteDensityWeightedMixture w ρ hw hsum).positive,
    (finiteDensityWeightedMixture w ρ hw hsum).trace_one⟩

/-- A finite binary convex-combination tree. The constructors are
atoms (density matrices) and binary mixtures with coefficients in
[0,1]. This gives a structural induction principle for arbitrary
finite iterated binary mixtures. -/
inductive FiniteDensityConvexTree (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  | atom (ρ : FiniteGeneralDensityState ι) :
      FiniteDensityConvexTree ι
  | mix (t : ℝ) (left right : FiniteDensityConvexTree ι)
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      FiniteDensityConvexTree ι

/-- Evaluate a finite binary convex-combination tree as a density
matrix. -/
def finiteDensityConvexTreeState :
    FiniteDensityConvexTree ι → FiniteGeneralDensityState ι
  | .atom ρ => ρ
  | .mix t left right ht0 ht1 =>
      finiteDensityConvexMix
        (finiteDensityConvexTreeState left)
        (finiteDensityConvexTreeState right) t ht0 ht1

/-- The recursively defined scalar evaluation of a finite binary
convex-combination tree. -/
def finiteDensityConvexTreeReadout
    (R : FiniteDensityDomainAffineReadout ι) :
    FiniteDensityConvexTree ι → ℝ
  | .atom ρ => R.value ρ
  | .mix t left right _ _ =>
      t * finiteDensityConvexTreeReadout R left +
        (1 - t) * finiteDensityConvexTreeReadout R right

/-- Equation (53) preserves every recursively constructed finite
binary convex combination. The proof is structural induction on the
finite combination tree. -/
theorem finiteDensityDomainAffineReadout_finiteConvexTree
    (R : FiniteDensityDomainAffineReadout ι)
    (T : FiniteDensityConvexTree ι) :
    R.value (finiteDensityConvexTreeState T) =
      finiteDensityConvexTreeReadout R T := by
  induction T with
  | atom ρ =>
      rfl
  | @mix t left right ht0 ht1 ihLeft ihRight =>
      change R.value
        (finiteDensityConvexMix
          (finiteDensityConvexTreeState left)
          (finiteDensityConvexTreeState right) t ht0 ht1) = _
      rw [R.binary_affine, ihLeft, ihRight]
      rfl

/-- The corrected affine extension value at a nonnegative shift.
n is the matrix dimension and tau is the maximally mixed state. -/
def finiteDensityAffineShiftValue
    (R : FiniteDensityDomainAffineReadout ι)
    (τ ρs : FiniteGeneralDensityState ι) (n s : ℝ) : ℝ :=
  (1 + n * s) * R.value ρs - n * s * R.value τ

/-- Independence of the corrected shift formula, assuming the two
shifted density states satisfy the exact binary-mixture relation.
For s ≥ t ≥ 0, the coefficient of rho_t is (1+n*t)/(1+n*s). -/
theorem finiteDensityAffineShiftValue_independent
    (R : FiniteDensityDomainAffineReadout ι)
    (τ ρs ρt : FiniteGeneralDensityState ι)
    (n s t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) (hst : t ≤ s)
    (hrel :
      ρs = finiteDensityConvexMix ρt τ
        ((1 + n * t) / (1 + n * s))
        (by
          have hs : 0 ≤ s := le_trans ht hst
          positivity)
        (by
          have hs : 0 ≤ s := le_trans ht hst
          have hd : 0 < 1 + n * s := by positivity
          apply (div_le_one hd).2
          nlinarith)) :
    finiteDensityAffineShiftValue R τ ρs n s =
      finiteDensityAffineShiftValue R τ ρt n t := by
  have hs : 0 ≤ s := le_trans ht hst
  have hd : 0 < 1 + n * s := by positivity
  have hα0 : 0 ≤ (1 + n * t) / (1 + n * s) := by positivity
  have hα1 : (1 + n * t) / (1 + n * s) ≤ 1 := by
    apply (div_le_one hd).2
    nlinarith
  rw [finiteDensityAffineShiftValue, finiteDensityAffineShiftValue, hrel]
  rw [R.binary_affine ρt τ ((1 + n * t) / (1 + n * s)) hα0 hα1]
  field_simp
  <;> ring


/-- Split a normalized finite density mixture at one selected weight.

When the selected weight is strictly below one, the remaining
components can be renormalized into another density state. The
original weighted matrix is then exactly the binary convex mixture
of that tail state and the selected component.

**Assumptions:** finite outcome and matrix-coordinate types; arbitrary
finite density states; nonnegative weights summing to one; and a
selected index whose weight is strictly less than one. No full-rank,
commutativity, purity, or spectral assumption is imposed.

The conclusion is stated at the matrix level; the tail state itself
is constructed as the finite weighted mixture of the renormalized
remaining weights. -/
theorem finiteDensityWeightedMixture_lastWeight_decomposition
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (k : κ) (hlt : w k < 1) :
    ∃ σ : FiniteGeneralDensityState ι,
      (finiteDensityWeightedMixture w ρ hw hsum).matrix =
        (finiteDensityConvexMix σ (ρ k) (1 - w k)
          (by linarith [hw k]) (by linarith [hw k])).matrix := by
  classical
  let c : ℝ := 1 - w k
  have hc : 0 < c := by
    dsimp [c]
    linarith
  have hcle : c ≤ 1 := by
    dsimp [c]
    linarith [hw k]
  have htail :
      ∑ i ∈ Finset.univ.erase k, w i = c := by
    have h := Finset.sum_erase_add
      (s := Finset.univ) (f := w) (a := k) (Finset.mem_univ k)
    rw [hsum] at h
    dsimp [c]
    linarith
  let v : κ → ℝ := fun i => if i = k then 0 else w i / c
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    by_cases hik : i = k
    · simp [v, hik]
    · have : v i = w i / c := by simp [v, hik]
      rw [this]
      exact div_nonneg (hw i) (le_of_lt hc)
  have hvs : ∑ i, v i = 1 := by
    have hsplitv :
        (∑ i, v i) =
          (∑ i ∈ Finset.univ.erase k, w i / c) := by
      have h := Finset.sum_erase_add
        (s := Finset.univ) (f := v) (a := k) (Finset.mem_univ k)
      have herase :
          (∑ i ∈ Finset.univ.erase k, v i) =
            ∑ i ∈ Finset.univ.erase k, w i / c := by
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i ≠ k := by
          simpa using (Finset.mem_erase.mp hi).1
        simp [v, hik]
      have hvk : v k = 0 := by simp [v]
      rw [herase, hvk, add_zero] at h
      exact h.symm
    calc
      ∑ i, v i =
          ∑ i ∈ Finset.univ.erase k, w i / c := hsplitv
      _ = (∑ i ∈ Finset.univ.erase k, w i) / c := by
            rw [Finset.sum_div]
      _ = 1 := by
            rw [htail]
            exact div_self (ne_of_gt hc)
  let σ := finiteDensityWeightedMixture v ρ hv hvs
  have htailMatrix :
      (c : ℂ) • (∑ i, (v i : ℂ) • (ρ i).matrix) =
        ∑ i ∈ Finset.univ.erase k, (w i : ℂ) • (ρ i).matrix := by
    rw [Finset.smul_sum]
    calc
      ∑ i, (c : ℂ) • ((v i : ℂ) • (ρ i).matrix) =
          ∑ i, (if i = k then 0 else (w i : ℂ) • (ρ i).matrix) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hik : i = k
            · subst i
              simp [v]
            · have hvi : v i = w i / c := by simp [v, hik]
              rw [hvi]
              push_cast
              rw [smul_smul]
              field_simp [ne_of_gt hc]
              simp [hik]
      _ = ∑ i ∈ Finset.univ.erase k, (w i : ℂ) • (ρ i).matrix := by
            have h := Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun i => if i = k then 0 else (w i : ℂ) • (ρ i).matrix)
              (a := k) (Finset.mem_univ k)
            have herase :
                (∑ i ∈ Finset.univ.erase k,
                    (if i = k then 0 else (w i : ℂ) • (ρ i).matrix)) =
                  ∑ i ∈ Finset.univ.erase k, (w i : ℂ) • (ρ i).matrix := by
              apply Finset.sum_congr rfl
              intro i hi
              have hik : i ≠ k := by
                simpa using (Finset.mem_erase.mp hi).1
              simp [hik]
            rw [herase] at h
            simpa using h.symm
  have hsplit :
      (∑ i, (w i : ℂ) • (ρ i).matrix) =
        (∑ i ∈ Finset.univ.erase k, (w i : ℂ) • (ρ i).matrix) +
          (w k : ℂ) • (ρ k).matrix := by
    simpa using
      (Finset.sum_erase_add (s := Finset.univ)
        (f := fun i => (w i : ℂ) • (ρ i).matrix)
        (a := k) (Finset.mem_univ k))
  refine ⟨σ, ?_⟩
  dsimp only [σ, finiteDensityWeightedMixture, finiteDensityConvexMix]
  have hcdef : c = 1 - w k := rfl
  have hcomp : 1 - (1 - w k) = w k := by ring
  rw [← hcdef, hcomp, hsplit, ← htailMatrix]


/-- The normalized tail state in a last-weight decomposition is unique.

If two density states give the same decomposition of a fixed finite
weighted mixture at the same selected component, then their matrices
coincide. The positive residual weight makes cancellation possible.

**Assumptions:** finite outcome and coordinate types; arbitrary
density states; nonnegative normalized weights; a selected component
with weight strictly below one; and two supplied matrix-level
decomposition identities. No commutativity, purity, or spectral
assumption is imposed. -/
theorem finiteDensityWeightedMixture_lastWeight_tail_unique
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (k : κ) (σ τ : FiniteGeneralDensityState ι)
    (hlt : w k < 1)
    (hσ :
      (finiteDensityWeightedMixture w ρ hw hsum).matrix =
        (finiteDensityConvexMix σ (ρ k) (1 - w k)
          (by linarith [hw k]) (by linarith [hw k])).matrix)
    (hτ :
      (finiteDensityWeightedMixture w ρ hw hsum).matrix =
        (finiteDensityConvexMix τ (ρ k) (1 - w k)
          (by linarith [hw k]) (by linarith [hw k])).matrix) :
    σ = τ := by
  have hmix :
      (finiteDensityConvexMix σ (ρ k) (1 - w k)
        (by linarith [hw k]) (by linarith [hw k])).matrix =
      (finiteDensityConvexMix τ (ρ k) (1 - w k)
        (by linarith [hw k]) (by linarith [hw k])).matrix :=
    hσ.symm.trans hτ
  apply FiniteGeneralDensityState.ext
  ext i j
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M i j) hmix
  simp only [finiteDensityConvexMix, Matrix.add_apply,
    Matrix.smul_apply] at hentry
  have hc : ((1 - w k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sub_pos.mpr hlt))
  simp only [smul_eq_mul] at hentry
  have hcancel :
      ((1 - w k : ℝ) : ℂ) * σ.matrix i j =
        ((1 - w k : ℝ) : ℂ) * τ.matrix i j := by
    linear_combination hentry
  exact mul_left_cancel₀ hc hcancel

end

end CRPCRD
