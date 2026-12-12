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
def finiteReferenceFrameFactor {N : ℕ}
    (g : FiniteTransitionSystem N) (i : Fin N) : ℂ :=
  g i 0

/-- A unitary transition system whose transitions compose exactly
along every triple of patches is a coboundary relative to patch `0`. -/
theorem finiteTransitionCocycle_is_coboundary
    {N : ℕ} (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * Complex.conj (g j 0) = 1) :
    ∀ i j,
      g i j =
        finiteReferenceFrameFactor g i *
          Complex.conj (finiteReferenceFrameFactor g j) := by
  intro i j
  unfold finiteReferenceFrameFactor
  calc
    g i j = g i j * 1 := by ring
    _ = g i j * (g j 0 * Complex.conj (g j 0)) := by
      rw [hunit j]
    _ = (g i j * g j 0) * Complex.conj (g j 0) := by ring
    _ = g i 0 * Complex.conj (g j 0) := by
      rw [hcompose i j 0]

/-- In the reference frame, all transition factors become the
identity after removing the recovered local frame factors. -/
theorem finiteTransitionCocycle_trivialized
    {N : ℕ} (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * Complex.conj (g j 0) = 1) :
    ∀ i j,
      Complex.conj (finiteReferenceFrameFactor g i) *
        g i j * finiteReferenceFrameFactor g j = 1 := by
  intro i j
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j]
  unfold finiteReferenceFrameFactor
  have hi : Complex.conj (g i 0) * g i 0 = 1 := by
    simpa [mul_comm] using hunit i
  have hj : Complex.conj (g j 0) * g j 0 = 1 := by
    simpa [mul_comm] using hunit j
  calc
    Complex.conj (g i 0) *
        (g i 0 * Complex.conj (g j 0)) * g j 0 =
      (Complex.conj (g i 0) * g i 0) *
        (Complex.conj (g j 0) * g j 0) := by ring
    _ = 1 := by rw [hi, hj]; norm_num

/-- Every diagonal transition is the identity, as follows from the
reference-frame factorization and unitary normalization. -/
theorem finiteTransitionCocycle_diagonal
    {N : ℕ} (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * Complex.conj (g j 0) = 1)
    (i : Fin N) :
    g i i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i i]
  exact hunit i

/-- Oppositely oriented transitions are mutual inverses. -/
theorem finiteTransitionCocycle_reverse
    {N : ℕ} (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * Complex.conj (g j 0) = 1)
    (i j : Fin N) :
    g i j * g j i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j,
    finiteTransitionCocycle_is_coboundary g hcompose hunit j i]
  calc
    (g i 0 * Complex.conj (g j 0)) *
        (g j 0 * Complex.conj (g i 0)) =
      (g i 0 * Complex.conj (g i 0)) *
        (g j 0 * Complex.conj (g j 0)) := by ring
    _ = 1 := by rw [hunit i, hunit j]; norm_num

end CRPCRD.Omnidirectional
