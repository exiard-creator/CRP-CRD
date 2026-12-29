import Mathlib

/-!
# Finite redundant-fragment record model

A finite-label, finite-environment-fragment specialization of
Proposition 8.29 in "Complementary Relational Dynamics and
Three-Dimensional Closure".

The reduced branch coherence is multiplied by the product of
record-state overlaps across fragments. If any discarded fragment
contains orthogonal records for two distinct labels, their reduced
coherence vanishes. This is the finite overlap mechanism behind
redundant records and spectrum-broadcast structure; it does not
formalize general density-operator partial traces.
-/

namespace CRPCRD

/-- Product of record overlaps across a finite family of fragments.
The overlap orientation matches ⟨eℓ | ek⟩ in the source formula. -/
def finiteFragmentOverlapProduct
    {K R : ℕ} (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) : ℂ :=
  ∏ r, overlap r l k

/-- Reduced branch coherence after tracing all environment fragments. -/
def finiteBroadcastReducedCoherence
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) : ℂ :=
  c k * star (c l) *
    finiteFragmentOverlapProduct overlap k l

/-- An orthogonal record pair in one fragment makes the product
overlap vanish. -/
theorem finiteFragmentOverlapProduct_eq_zero_of_orthogonal
    {K R : ℕ} (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) (r : Fin R)
    (horth : overlap r l k = 0) :
    finiteFragmentOverlapProduct overlap k l = 0 := by
  unfold finiteFragmentOverlapProduct
  exact Finset.prod_eq_zero (Finset.mem_univ r) horth

/-- If any fragment distinguishes two branch labels by orthogonal
records, the reduced coherence between those labels is exactly zero. -/
theorem finiteBroadcastReducedCoherence_eq_zero_of_fragment_orthogonal
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) (r : Fin R)
    (horth : overlap r l k = 0) :
    finiteBroadcastReducedCoherence c overlap k l = 0 := by
  simp [finiteBroadcastReducedCoherence,
    finiteFragmentOverlapProduct_eq_zero_of_orthogonal
      overlap k l r horth]

/-- For distinct labels, pairwise orthogonal records in a designated
discarded fragment eliminate every off-diagonal reduced coherence. -/
theorem finiteBroadcastReducedCoherence_diagonal
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (r : Fin R)
    (horth : ∀ k l, k ≠ l → overlap r l k = 0) :
    ∀ k l, k ≠ l →
      finiteBroadcastReducedCoherence c overlap k l = 0 := by
  intro k l hkl
  exact finiteBroadcastReducedCoherence_eq_zero_of_fragment_orthogonal
    c overlap k l r (horth k l hkl)

/-- The diagonal branch populations are unaffected by normalized
record overlaps on every fragment. -/
def finiteBroadcastBranchPopulation
    {K : ℕ} (c : Fin K → ℂ) (k : Fin K) : ℝ :=
  Complex.normSq (c k)

/-- A normalized branch-amplitude family gives normalized diagonal
branch populations. -/
theorem finiteBroadcastBranchPopulation_sum
    {K : ℕ} (c : Fin K → ℂ)
    (hnorm : ∑ k, Complex.normSq (c k) = 1) :
    ∑ k, finiteBroadcastBranchPopulation c k = 1 := by
  simpa [finiteBroadcastBranchPopulation] using hnorm


/-! ## Finite spectrum-broadcast pointer readout -/

/--
Diagonal pointer projector for observer fragment r and outcome j,
acting on the shared finite branch-label basis. The fragment index
records which observer performs the readout; all fragments address
the same branch label.
-/
def finiteBroadcastPointerProjector
    {K R : ℕ} (r : Fin R) (j k : Fin K) : ℝ :=
  if k = j then 1 else 0

/-- Each branch-label pointer projector is idempotent. -/
theorem finiteBroadcastPointerProjector_idempotent
    {K R : ℕ} (r : Fin R) (j k : Fin K) :
    finiteBroadcastPointerProjector r j k ^ 2 =
      finiteBroadcastPointerProjector r j k := by
  by_cases h : k = j <;> simp [finiteBroadcastPointerProjector, h]

/-- Distinct outcomes of one observer have orthogonal diagonal projectors. -/
theorem finiteBroadcastPointerProjector_orthogonal
    {K R : ℕ} (r : Fin R) (j l k : Fin K) (hjl : j ≠ l) :
    finiteBroadcastPointerProjector r j k *
      finiteBroadcastPointerProjector r l k = 0 := by
  by_cases hj : k = j
  · have hl : k ≠ l := by
      intro hkl
      exact hjl (hj.symm.trans hkl)
    simp only [finiteBroadcastPointerProjector, if_pos hj, if_neg hl, mul_zero]
  · simp only [finiteBroadcastPointerProjector, if_neg hj, zero_mul]

/-- Pointer projectors belonging to different fragments commute:
they are diagonal in the same branch-label basis. -/
theorem finiteBroadcastPointerProjector_commute
    {K R : ℕ} (r s : Fin R) (j l k : Fin K) :
    finiteBroadcastPointerProjector r j k *
      finiteBroadcastPointerProjector s l k =
    finiteBroadcastPointerProjector s l k *
      finiteBroadcastPointerProjector r j k := by
  ring

/-- For each branch label, exactly one pointer outcome is selected. -/
theorem finiteBroadcastPointerProjector_complete
    {K R : ℕ} (r : Fin R) (k : Fin K) :
    ∑ j : Fin K, finiteBroadcastPointerProjector r j k = 1 := by
  classical
  simp [finiteBroadcastPointerProjector]

/--
The nonselective pointer measurement leaves every diagonal branch
population unchanged: summing over all outcomes multiplies each
branch population by the identity.
-/
theorem finiteBroadcastNonselective_preserves_branch_population
    {K R : ℕ} (r : Fin R) (p : Fin K → ℝ) (k : Fin K) :
    (∑ j : Fin K,
      finiteBroadcastPointerProjector r j k *
        p k * finiteBroadcastPointerProjector r j k) = p k := by
  calc
    (∑ j : Fin K,
      finiteBroadcastPointerProjector r j k *
        p k * finiteBroadcastPointerProjector r j k) =
      ∑ j : Fin K,
        (finiteBroadcastPointerProjector r j k ^ 2) * p k := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (∑ j : Fin K,
        finiteBroadcastPointerProjector r j k ^ 2) * p k := by
          rw [← Finset.sum_mul]
    _ = (∑ j : Fin K,
        finiteBroadcastPointerProjector r j k) * p k := by
          apply congrArg (fun x : ℝ => x * p k)
          apply Finset.sum_congr rfl
          intro j hj
          exact finiteBroadcastPointerProjector_idempotent r j k
    _ = p k := by
          rw [finiteBroadcastPointerProjector_complete]
          ring

/-- Every observer fragment reads the same branch label with unit
conditional probability in that branch. -/
theorem finiteBroadcastObservers_agree_on_branch
    {K R : ℕ} (r s : Fin R) (k : Fin K) :
    finiteBroadcastPointerProjector r k k = 1 ∧
      finiteBroadcastPointerProjector s k k = 1 := by
  simp [finiteBroadcastPointerProjector]



/--
A branch's total self-overlap is one when every environment fragment
contains a normalized record for that branch.
-/
theorem finiteFragmentOverlapProduct_self_eq_one
    {K R : ℕ} (overlap : Fin R → Fin K → Fin K → ℂ)
    (k : Fin K)
    (hnorm : ∀ r, overlap r k k = 1) :
    finiteFragmentOverlapProduct overlap k k = 1 := by
  unfold finiteFragmentOverlapProduct
  simp [hnorm]

/--
The diagonal reduced coherence is the branch amplitude times its
complex conjugate whenever all fragment records are normalized.
This identifies the reduced diagonal with the original branch
population without imposing orthogonality between distinct labels.
-/
theorem finiteBroadcastReducedCoherence_diagonal_eq
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k : Fin K)
    (hnorm : ∀ r, overlap r k k = 1) :
    finiteBroadcastReducedCoherence c overlap k k =
      c k * star (c k) := by
  simp [finiteBroadcastReducedCoherence,
    finiteFragmentOverlapProduct_self_eq_one overlap k hnorm]


/--
The total diagonal trace of the reduced finite-branch coherence
matrix remains one after discarding any finite family of normalized
record fragments, provided the initial branch amplitudes are
normalized.

**Assumptions:** finite branch and fragment types, unit self-overlap
for every branch in every fragment, and unit total squared amplitude.
No orthogonality between distinct branch records is required.
-/
theorem finiteBroadcastReducedCoherence_totalDiagonalTrace_eq_one
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (hnorm : ∑ k, Complex.normSq (c k) = 1)
    (hself : ∀ r k, overlap r k k = 1) :
    ∑ k, (finiteBroadcastReducedCoherence c overlap k k).re = 1 := by
  calc
    ∑ k, (finiteBroadcastReducedCoherence c overlap k k).re =
        ∑ k, finiteBroadcastBranchPopulation c k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [finiteBroadcastReducedCoherence_diagonal_eq
        c overlap k (fun r => hself r k)]
      simp [finiteBroadcastBranchPopulation, Complex.mul_conj]
    _ = 1 := finiteBroadcastBranchPopulation_sum c hnorm


/--
Exact finite-fragment decoherence criterion for two populated
branches: their reduced coherence vanishes if and only if at least
one discarded fragment has orthogonal records for those branches.
The nonzero-amplitude assumptions exclude the trivial vanishing caused
by an unpopulated branch; no orthogonality is required of the other
fragments.
-/
theorem finiteBroadcastReducedCoherence_eq_zero_iff_some_fragment_orthogonal
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) (hck : c k ≠ 0) (hcl : c l ≠ 0) :
    finiteBroadcastReducedCoherence c overlap k l = 0 ↔
      ∃ r, overlap r l k = 0 := by
  rw [finiteBroadcastReducedCoherence]
  constructor
  · intro h
    have hcoef : c k * star (c l) ≠ 0 :=
      mul_ne_zero hck (star_ne_zero.mpr hcl)
    have hprod : finiteFragmentOverlapProduct overlap k l = 0 :=
      (mul_eq_zero.mp h).resolve_left hcoef
    have hex : ∃ r ∈ (Finset.univ : Finset (Fin R)),
        overlap r l k = 0 := by
      exact (Finset.prod_eq_zero_iff).mp hprod
    rcases hex with ⟨r, hr, horth⟩
    exact ⟨r, horth⟩
  · rintro ⟨r, horth⟩
    exact finiteBroadcastReducedCoherence_eq_zero_of_fragment_orthogonal
      c overlap k l r horth


/--
Simultaneous finite-fragment decoherence criterion: every
off-diagonal reduced coherence vanishes exactly when each pair of
distinct populated branches is distinguished by at least one
orthogonal environment fragment. The separating fragment may depend
on the branch pair; zero-amplitude branches impose no condition.
-/
theorem finiteBroadcast_allOffDiagonal_zero_iff_each_populated_pair_separated
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ) :
    (∀ k l, k ≠ l →
      finiteBroadcastReducedCoherence c overlap k l = 0) ↔
    (∀ k l, k ≠ l → c k ≠ 0 → c l ≠ 0 →
      ∃ r, overlap r l k = 0) := by
  constructor
  · intro h k l hkl hck hcl
    exact
      (finiteBroadcastReducedCoherence_eq_zero_iff_some_fragment_orthogonal
        c overlap k l hck hcl).mp (h k l hkl)
  · intro h k l hkl
    by_cases hck : c k = 0
    · rw [finiteBroadcastReducedCoherence]
      simp [hck]
    · by_cases hcl : c l = 0
      · rw [finiteBroadcastReducedCoherence]
        simp [hcl]
      · exact
          (finiteBroadcastReducedCoherence_eq_zero_iff_some_fragment_orthogonal
            c overlap k l hck hcl).mpr (h k l hkl hck hcl)

/--
Quantitative finite-fragment decoherence bound: if every fragment's
record overlap for two branches has norm at most one, then tracing
out all fragments cannot increase the magnitude of their branch
coherence beyond the product of the two branch-amplitude magnitudes.

**Assumptions:** a finite family of environment fragments and the
per-fragment contraction bounds ‖overlap r l k‖ ≤ 1. No orthogonality
or nonzero-amplitude assumption is required; orthogonal records give
the zero-coherence special case above.
-/
theorem finiteBroadcastReducedCoherence_norm_le_amplitude_product
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K)
    (hcontract : ∀ r, ‖overlap r l k‖ ≤ 1) :
    ‖finiteBroadcastReducedCoherence c overlap k l‖ ≤
      ‖c k‖ * ‖c l‖ := by
  have hproduct :
      ‖finiteFragmentOverlapProduct overlap k l‖ ≤ 1 := by
    unfold finiteFragmentOverlapProduct
    calc
      ‖∏ r : Fin R, overlap r l k‖ =
          ∏ r : Fin R, ‖overlap r l k‖ := by simp
      _ ≤ 1 := by
        apply Finset.prod_le_one
        · intro r hr
          exact norm_nonneg _
        · intro r hr
          exact hcontract r
  rw [finiteBroadcastReducedCoherence]
  calc
    ‖c k * star (c l) *
        finiteFragmentOverlapProduct overlap k l‖ =
      (‖c k‖ * ‖c l‖) *
        ‖finiteFragmentOverlapProduct overlap k l‖ := by
          simp [norm_mul]
    _ ≤ ‖c k‖ * ‖c l‖ := by
      exact mul_le_of_le_one_right
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hproduct




/--
Exact saturation criterion for the finite-fragment coherence
contraction bound. Equality holds precisely when one of the two
branches is unpopulated, or the product of all record overlaps has
unit magnitude. Under the per-fragment contraction assumptions, this
identifies exactly when discarding the fragments causes no reduction
in the magnitude of that branch coherence.

**Assumptions:** finite branch and fragment types, nonzero or zero
branch amplitudes as allowed by the stated alternatives, and
per-fragment overlap norm at most one.
-/
theorem finiteBroadcastReducedCoherence_norm_eq_amplitude_product_iff
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K)
    (hcontract : ∀ r, ‖overlap r l k‖ ≤ 1) :
    ‖finiteBroadcastReducedCoherence c overlap k l‖ =
        ‖c k‖ * ‖c l‖ ↔
      c k = 0 ∨ c l = 0 ∨
        ‖finiteFragmentOverlapProduct overlap k l‖ = 1 := by
  have hnorm :
      ‖finiteBroadcastReducedCoherence c overlap k l‖ =
        (‖c k‖ * ‖c l‖) *
          ‖finiteFragmentOverlapProduct overlap k l‖ := by
    simp [finiteBroadcastReducedCoherence, norm_mul, mul_assoc]
  have hproduct :
      ‖finiteFragmentOverlapProduct overlap k l‖ ≤ 1 := by
    unfold finiteFragmentOverlapProduct
    calc
      ‖∏ r : Fin R, overlap r l k‖ =
          ∏ r : Fin R, ‖overlap r l k‖ := by simp
      _ ≤ 1 := by
        apply Finset.prod_le_one
        · intro r hr
          exact norm_nonneg _
        · intro r hr
          exact hcontract r
  constructor
  · intro heq
    rw [hnorm] at heq
    by_cases hck : c k = 0
    · exact Or.inl hck
    · by_cases hcl : c l = 0
      · exact Or.inr (Or.inl hcl)
      · right
        right
        have hcoeff : ‖c k‖ * ‖c l‖ ≠ 0 :=
          mul_ne_zero (norm_ne_zero_iff.mpr hck)
            (norm_ne_zero_iff.mpr hcl)
        exact (mul_left_cancel₀ hcoeff) (by simpa using heq)
  · rintro (hck | hcl | hproduct_eq)
    · simp [finiteBroadcastReducedCoherence, hck]
    · simp [finiteBroadcastReducedCoherence, hcl]
    · rw [hnorm, hproduct_eq]
      simp



/--
Aggregate coherence bound for a finite family of broadcast branches:
the sum of the magnitudes of all reduced matrix entries is bounded
by the square of the sum of branch-amplitude magnitudes.

**Assumptions:** finite branch and fragment types, and every
fragment's pairwise record overlap is contractive in complex norm.
No orthogonality or normalization of the branch amplitudes is needed.
-/
theorem finiteBroadcastReducedCoherence_totalNorm_le_amplitudeNorm_sum_sq
    {K R : ℕ} (c : Fin K → ℂ)
    (overlap : Fin R → Fin K → Fin K → ℂ)
    (hcontract : ∀ r k l, ‖overlap r l k‖ ≤ 1) :
    (∑ k, ∑ l,
      ‖finiteBroadcastReducedCoherence c overlap k l‖) ≤
      (∑ k, ‖c k‖) ^ 2 := by
  calc
    (∑ k, ∑ l,
        ‖finiteBroadcastReducedCoherence c overlap k l‖) ≤
      ∑ k, ∑ l, ‖c k‖ * ‖c l‖ := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        exact finiteBroadcastReducedCoherence_norm_le_amplitude_product
          c overlap k l (fun r => hcontract r k l)
    _ = ∑ k, ‖c k‖ * (∑ l, ‖c l‖) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    _ = (∑ k, ‖c k‖) * (∑ l, ‖c l‖) := by
      rw [Finset.sum_mul]
    _ = (∑ k, ‖c k‖) ^ 2 := by ring



/--
Composition law for two independent finite record-overlap channels:
when the overlap contributed by each fragment is the product of two
channel overlaps, the total fragment overlap is the product of the
two channel totals.

**Assumptions:** a finite fragment family, arbitrary branch labels,
and two complex-valued overlap functions. No normalization,
orthogonality, nonvanishing, or contraction assumption is required.
-/
theorem finiteFragmentOverlapProduct_mul
    {K R : ℕ}
    (overlap₁ overlap₂ : Fin R → Fin K → Fin K → ℂ)
    (k l : Fin K) :
    finiteFragmentOverlapProduct
        (fun r a b => overlap₁ r a b * overlap₂ r a b) k l =
      finiteFragmentOverlapProduct overlap₁ k l *
        finiteFragmentOverlapProduct overlap₂ k l := by
  unfold finiteFragmentOverlapProduct
  exact Finset.prod_mul_distrib

end CRPCRD
