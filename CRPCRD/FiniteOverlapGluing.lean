import Mathlib

/-!
# Finite overlap gluing from a normalized cocycle

A finite algebraic model of the local-to-global compatibility
 described in Proposition 4.4 of the omnidirectional CRD paper.

For a finite family of local frames, a normalized unitary transition
cocycle determines one reference-relative frame factor at every
patch. The cocycle identity reconstructs every transition from those
factors, exhibiting the finite system as a coboundary. This is an
algebraic finite-index result; it does not construct a topological
open cover, continuous line bundle, or sheaf-theoretic gluing theorem.
-/

namespace CRPCRD.Omnidirectional

/-- A finite family of complex transition factors between patches. -/
abbrev FiniteTransitionSystem (N : ℕ) := Fin N → Fin N → ℂ

/-- The reference-relative frame factor obtained by transporting
each patch to the distinguished patch `0`. -/
def finiteReferenceFrameFactor {N : ℕ} [NeZero N]
    (g : FiniteTransitionSystem N) (i : Fin N) : ℂ :=
  g i 0

/-- A unitary transition system whose transitions compose exactly
along every triple of patches is a coboundary relative to patch `0`. -/
theorem finiteTransitionCocycle_is_coboundary
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    ∀ i j,
      g i j =
        finiteReferenceFrameFactor g i *
          star (finiteReferenceFrameFactor g j) := by
  intro i j
  unfold finiteReferenceFrameFactor
  calc
    g i j = g i j * 1 := by ring
    _ = g i j * (g j 0 * star (g j 0)) := by
      rw [hunit j]
    _ = (g i j * g j 0) * star (g j 0) := by ring
    _ = g i 0 * star (g j 0) := by
      rw [hcompose i j 0]

/-- Under unitary normalization at the reference patch, the full
triple-composition law is equivalent to reconstruction of every
transition from the two reference-relative frame factors. This gives
an exact finite algebraic characterization of when the transition
system is a reference-based coboundary.

**Assumptions:** a finite nonempty patch index, a complex transition
system, and unitary normalization of each transition to the reference
patch. -/
theorem finiteTransitionCocycle_composition_iff_reference_factorization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    (∀ i j k, g i j * g j k = g i k) ↔
      ∀ i j, g i j = g i 0 * star (g j 0) := by
  constructor
  · intro hcompose
    exact finiteTransitionCocycle_is_coboundary g hcompose hunit
  · intro hfactor i j k
    rw [hfactor i j, hfactor j k]
    have hunit' : star (g j 0) * g j 0 = 1 := by
      simpa [mul_comm] using hunit j
    calc
      (g i 0 * star (g j 0)) *
          (g j 0 * star (g k 0)) =
        g i 0 * (star (g j 0) * g j 0) *
          star (g k 0) := by ring
      _ = g i 0 * star (g k 0) := by rw [hunit']; ring
      _ = g i k := by rw [← hfactor i k]


/-- In the reference frame, all transition factors become the
identity after removing the recovered local frame factors. -/
theorem finiteTransitionCocycle_trivialized
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    ∀ i j,
      star (finiteReferenceFrameFactor g i) *
        g i j * finiteReferenceFrameFactor g j = 1 := by
  intro i j
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j]
  unfold finiteReferenceFrameFactor
  have hi : star (g i 0) * g i 0 = 1 := by
    simpa [mul_comm] using hunit i
  have hj : star (g j 0) * g j 0 = 1 := by
    simpa [mul_comm] using hunit j
  calc
    star (g i 0) *
        (g i 0 * star (g j 0)) * g j 0 =
      (star (g i 0) * g i 0) *
        (star (g j 0) * g j 0) := by ring
    _ = 1 := by rw [hi, hj]; norm_num

/-- Every diagonal transition is the identity, as follows from the
reference-frame factorization and unitary normalization. -/
theorem finiteTransitionCocycle_diagonal
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1)
    (i : Fin N) :
    g i i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i i]
  exact hunit i

/-- Oppositely oriented transitions are mutual inverses. -/
theorem finiteTransitionCocycle_reverse
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1)
    (i j : Fin N) :
    g i j * g j i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j,
    finiteTransitionCocycle_is_coboundary g hcompose hunit j i]
  calc
    (g i 0 * star (g j 0)) *
        (g j 0 * star (g i 0)) =
      (g i 0 * star (g i 0)) *
        (g j 0 * star (g j 0)) := by ring
    _ = 1 := by rw [hunit i, hunit j]; norm_num


/-- Uniqueness of normalized finite cocycle trivializations up to a
single global phase. If two unitary families both factor the same
transition system, their patchwise factors differ by one common
unit-modulus scalar, rather than by patch-dependent phases.

**Assumptions:** a finite nonempty patch index, a transition system,
and two pointwise unitary factor families that both reconstruct every
transition as a factor times the conjugate of the target factor. -/
theorem finiteTransitionCocycle_reference_factorization_unique_up_to_global_phase
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (f h : Fin N → ℂ)
    (hf : ∀ i j, g i j = f i * star (f j))
    (hh : ∀ i j, g i j = h i * star (h j))
    (hunit : ∀ i, f i * star (f i) = 1)
    (hhunit : ∀ i, h i * star (h i) = 1) :
    ∃ c : ℂ, c * star c = 1 ∧ ∀ i, h i = f i * c := by
  refine ⟨star (f 0) * h 0, ?_, ?_⟩
  · have hf0' : star (f 0) * f 0 = 1 := by
      simpa [mul_comm] using hunit 0
    have hh0 := hhunit 0
    calc
      (star (f 0) * h 0) * star (star (f 0) * h 0) =
          (star (f 0) * f 0) * (h 0 * star (h 0)) := by
            simp only [star_mul, star_star]
            ring
      _ = 1 := by rw [hf0', hh0]; norm_num
  · intro i
    have hh0' : star (h 0) * h 0 = 1 := by
      simpa [mul_comm] using hhunit 0
    have heq : f i * star (f 0) = h i * star (h 0) := by
      rw [← hf i 0, ← hh i 0]
    calc
      h i = h i * (star (h 0) * h 0) := by rw [hh0']; ring
      _ = (h i * star (h 0)) * h 0 := by ring
      _ = (f i * star (f 0)) * h 0 := by rw [← heq]
      _ = f i * (star (f 0) * h 0) := by ring


/-- Two unitary finite frame factorizations describe the same
transition system exactly when their local frame factors differ by
one common unit phase. This is the complete gauge-uniqueness criterion:
the forward implication is rigidity of normalized trivializations,
and the reverse implication shows that a global phase is invisible
to every transition.

**Assumptions:** a finite nonempty patch index, a complex transition
system, two unit-modulus frame families, and exact factorization of
the transitions by each family. -/
theorem finiteTransitionCocycle_same_factorization_iff_global_phase
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (f h : Fin N → ℂ)
    (hf : ∀ i j, g i j = f i * star (f j))
    (hh : ∀ i j, g i j = h i * star (h j))
    (hunit : ∀ i, f i * star (f i) = 1)
    (hhunit : ∀ i, h i * star (h i) = 1) :
    (∀ i j, f i * star (f j) = h i * star (h j)) ↔
      ∃ c : ℂ, c * star c = 1 ∧ ∀ i, h i = f i * c := by
  constructor
  · intro hsame
    exact finiteTransitionCocycle_reference_factorization_unique_up_to_global_phase
      g f h
      (fun i j => (hsame i j).symm.trans (hf i j))
      hh hunit hhunit
  · rintro ⟨c, hc, hrel⟩ i j
    calc
      f i * star (f j) =
          (f i * c) * star (f j * c) := by
            rw [star_mul]
            rw [hc]
            ring
      _ = h i * star (h j) := by rw [← hrel i, ← hrel j]


/-- Pointwise multiplication of two normalized finite transition
cocycles is again a reference-factorized cocycle, with local frame
factors given by the pointwise products of the original factors.
This is the finite tensor-product composition law for overlap data.

**Assumptions:** a finite nonempty patch index and two complex
transition systems, each satisfying the triple-composition law and
unitary normalization relative to patch 0. -/
theorem finiteTransitionCocycle_pointwise_product_factorization
    {N : ℕ} [NeZero N] (g h : FiniteTransitionSystem N)
    (hgcomp : ∀ i j k, g i j * g j k = g i k)
    (hhcomp : ∀ i j k, h i j * h j k = h i k)
    (hgun : ∀ j, g j 0 * star (g j 0) = 1)
    (hhun : ∀ j, h j 0 * star (h j 0) = 1) :
    ∀ i j,
      g i j * h i j =
        (g i 0 * h i 0) * star (g j 0 * h j 0) := by
  intro i j
  rw [finiteTransitionCocycle_is_coboundary g hgcomp hgun i j,
    finiteTransitionCocycle_is_coboundary h hhcomp hhun i j]
  simp only [finiteReferenceFrameFactor, star_mul]
  ring

end CRPCRD.Omnidirectional
