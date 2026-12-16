import Mathlib

/-!
# Finite product-coupling pointer commutant

A finite matrix-level specialization of the commutant calculation in
Proposition 8.23. The monitored observable is diagonal with distinct
real eigenvalues, and the interaction has product form at the matrix-entry
level. A nonzero environment matrix entry and a nonzero coupling constant
allow the commutator equation to force every off-diagonal pointer entry
to vanish.

This proves the finite algebraic diagonalization step. It does not prove
the full rank-one spectral-projector classification, construct the
controlled exponential evolution, or identify distinguishability of
conditional environment rays. It is not the bounded-operator or
continuous-time Hilbert-space theorem.
-/

namespace CRPCRD

/-- Finite data for a nondegenerate diagonal system observable coupled
to a nonzero finite environment operator. -/
structure FiniteProductPointerCoupling (ι ε : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype ε] [DecidableEq ε] where
  observable : ι → ℝ
  observable_injective : Function.Injective observable
  environment : Matrix ε ε ℂ
  environment_has_nonzero_entry :
    ∃ x y, environment x y ≠ 0

/-- The (i,j;x,y) matrix entry of the commutator
[P ⊗ I, g A ⊗ B], written without requiring a tensor-product
operator API. -/
def finiteProductPointerCommutatorEntry
    {ι ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ε] [DecidableEq ε]
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (P : Matrix ι ι ℂ)
    (i j : ι) (x y : ε) : ℂ :=
  P i j *
    (((D.observable j - D.observable i : ℝ) : ℂ) *
      (g : ℂ) * D.environment x y)

/-- For a nonzero product coupling with a nondegenerate finite
observable, the commutant equation is equivalent to diagonality of
the system pointer matrix. -/
theorem finiteProductPointer_commutator_iff_diagonal
    {ι ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ε] [DecidableEq ε]
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (P : Matrix ι ι ℂ) :
    (∀ i j x y,
      finiteProductPointerCommutatorEntry D g P i j x y = 0) ↔
    (∀ i j, i ≠ j → P i j = 0) := by
  constructor
  · intro hcomm i j hij
    rcases D.environment_has_nonzero_entry with ⟨x, y, hB⟩
    have hA : D.observable j - D.observable i ≠ 0 := by
      intro h
      exact hij (D.observable_injective (sub_eq_zero.mp h).symm)
    have hA' : ((D.observable j - D.observable i : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hA
    have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
    have hprod :
        P i j *
          (((D.observable j - D.observable i : ℝ) : ℂ) *
            (g : ℂ) * D.environment x y) ≠ 0 := by
      apply mul_ne_zero
      · exact by_contra (fun hp => hcomm i j x y (by
          simp [finiteProductPointerCommutatorEntry, hp]))
      · exact mul_ne_zero (mul_ne_zero hA' hg') hB
    exact (hcomm i j x y) hprod
  · intro hdiag i j x y
    by_cases hij : i = j
    · subst j
      simp [finiteProductPointerCommutatorEntry]
    · simp [finiteProductPointerCommutatorEntry, hdiag i j hij]

end CRPCRD
