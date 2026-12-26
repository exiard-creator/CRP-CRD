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
    have hentry := hcomm i j x y
    change P i j *
      (((D.observable j - D.observable i : ℝ) : ℂ) *
        (g : ℂ) * D.environment x y) = 0 at hentry
    rcases mul_eq_zero.mp hentry with hP | hfactor
    · exact hP
    · exact False.elim ((mul_ne_zero (mul_ne_zero hA' hg') hB) hfactor)
  · intro hdiag i j x y
    by_cases hij : i = j
    · subst j
      simp [finiteProductPointerCommutatorEntry]
    · simp [finiteProductPointerCommutatorEntry, hdiag i j hij]


/-- The entry of the commutator of a finite real diagonal observable
with a complex matrix. -/
def finiteDiagonalCommutatorEntry
    {ι : Type*} (d : ι → ℝ) (P : Matrix ι ι ℂ)
    (i j : ι) : ℂ :=
  (((d i - d j : ℝ) : ℂ)) * P i j

/-- A matrix commuting with a finite diagonal observable having
distinct diagonal entries must itself be diagonal. This is the
standalone finite commutant step underlying the product-coupling
criterion above. -/
theorem finiteDiagonalCommutator_iff_diagonal
    {ι : Type*} [DecidableEq ι]
    (d : ι → ℝ) (hd : Function.Injective d)
    (P : Matrix ι ι ℂ) :
    (∀ i j, finiteDiagonalCommutatorEntry d P i j = 0) ↔
      (∀ i j, i ≠ j → P i j = 0) := by
  constructor
  · intro hcomm i j hij
    have hdiff : d i - d j ≠ 0 := by
      intro h
      exact hij (hd (sub_eq_zero.mp h))
    have hdiffC : ((d i - d j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdiff
    have h := hcomm i j
    unfold finiteDiagonalCommutatorEntry at h
    rcases mul_eq_zero.mp h with hzero | hzero
    · exact False.elim (hdiffC hzero)
    · exact hzero
  · intro hdiag i j
    by_cases hij : i = j
    · subst j
      simp [finiteDiagonalCommutatorEntry]
    · simp [finiteDiagonalCommutatorEntry, hdiag i j hij]


/-- An idempotent finite pointer matrix commuting with a nondegenerate
product-coupled observable is a coordinate projection: it is diagonal,
and every diagonal entry is either zero or one.

This extends the rank-one spectral-projector classification to
arbitrary-rank idempotent pointer sectors. No self-adjointness of the
idempotent is needed; the conclusion is an algebraic coordinate
projection, not an orthogonal projector unless self-adjointness is
also assumed. -/
theorem finiteProductPointer_idempotent_commutant_coordinate_classification
    {ι ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ε] [DecidableEq ε]
    (D : FiniteProductPointerCoupling ι ε)
    (g : ℝ) (hg : g ≠ 0) (P : Matrix ι ι ℂ)
    (hcomm : ∀ i j x y,
      finiteProductPointerCommutatorEntry D g P i j x y = 0)
    (hidempotent : P * P = P) :
    (∀ i j, i ≠ j → P i j = 0) ∧
      (∀ i, P i i = 0 ∨ P i i = 1) := by
  have hdiag :=
    (finiteProductPointer_commutator_iff_diagonal D g hg P).mp hcomm
  refine ⟨hdiag, ?_⟩
  intro i
  have hleft : ∀ k, k ≠ i → P i k = 0 := by
    intro k hki
    exact hdiag i k (Ne.symm hki)
  have hright : ∀ k, k ≠ i → P k i = 0 := by
    intro k hki
    exact hdiag k i hki
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M i i) hidempotent
  have hsq : P i i * P i i = P i i := by
    simp only [Matrix.mul_apply] at hentry
    rw [Finset.sum_eq_single i] at hentry
    · exact hentry
    · intro k _ hki
      rw [hleft k hki]
      simp
    · simp
  have hfactor : P i i * (P i i - 1) = 0 := by
    calc
      P i i * (P i i - 1) = P i i * P i i - P i i := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hfactor with hzero | hzero
  · exact Or.inl hzero
  · exact Or.inr (sub_eq_zero.mp hzero)

end CRPCRD
