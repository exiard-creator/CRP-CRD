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
  c k * Complex.conj (c l) *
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

end CRPCRD
