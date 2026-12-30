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
  · have hf0 := hunit 0
    have hh0 := hhunit 0
    have hf0' : star (f 0) * f 0 = 1 := by
      simpa [mul_comm] using hf0
    have hh0' : star (h 0) * h 0 = 1 := by
      simpa [mul_comm] using hh0
    calc
      (star (f 0) * h 0) * star (star (f 0) * h 0) =
          (star (f 0) * f 0) * (h 0 * star (h 0)) := by
            simp [map_mul, mul_assoc, mul_comm]
      _ = 1 := by rw [hf0', hh0]; norm_num
  · intro i
    have hf0' : star (f 0) * f 0 = 1 := by
      simpa [mul_comm] using hunit 0
    have hfactor := hh i 0
    have ffactor := hf i 0
    calc
      h i = (star (f 0) * f 0) * h i := by rw [hf0']; ring
      _ = star (f 0) * (f 0 * h i) := by ring
      _ = star (f 0) * (star (f 0) * (f i * star (f 0)) * h i) := by
        rw [ffactor]
        simp [mul_assoc, hf0']
      _ = f i * (star (f 0) * h 0) := by
        rw [hfactor]
        simp [mul_assoc, mul_comm, mul_left_comm]

end CRPCRD.Omnidirectional
