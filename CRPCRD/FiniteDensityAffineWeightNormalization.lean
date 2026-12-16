import Mathlib
import CRPCRD.FiniteDensityAffineLastWeight

/-!
# Weight normalization lemmas for finite affine readouts

These lemmas provide two scalar steps needed by the finite-index
last-weight induction: a nonnegative family with total zero vanishes
termwise, and division by a positive remaining mass normalizes the
remaining weights to total one.

They do not yet construct the tail density matrix or prove the
matrix-valued decomposition of the original mixture. They therefore
do not assert the arbitrary finite-weight readout theorem.

No existing declarations are modified. This module is unverified
pending a local Lean 4.19.0 / Mathlib 4.19.0 build. The user-managed
error/ directory is not part of this change.
-/

namespace CRPCRD

/-- If a finite family is nonnegative and its sum is zero, every
member of the family is zero. This is the unit-last-weight scalar case
in the last-weight split. -/
theorem finiteDensityAffine_nonneg_sum_eq_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 0) :
    ∀ i, w i = 0 := by
  intro i
  have hle : w i ≤ ∑ j, w j := by
    simpa using
      (Finset.single_le_sum
        (s := Finset.univ) (f := w)
        (fun j hj => hw j) (Finset.mem_univ i))
  rw [hsum] at hle
  exact le_antisymm hle (hw i)

/-- Dividing a nonnegative finite family by its positive total
normalizes its sum to one. This is the scalar normalization used
to form the tail density matrix in the less-than-one case. -/
theorem finiteDensityAffine_normalizedWeights_sum
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (c : ℝ)
    (hc : c ≠ 0)
    (hsum : ∑ i, v i = c) :
    ∑ i, v i / c = 1 := by
  calc
    ∑ i, v i / c = (∑ i, v i) / c := by
      rw [Finset.sum_div]
    _ = 1 := by
      rw [hsum]
      exact div_self hc

/-- Nonnegativity is preserved when the tail weights are divided
by their positive remaining mass. -/
theorem finiteDensityAffine_normalizedWeights_nonneg
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (c : ℝ)
    (hc : 0 < c)
    (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ v i / c := by
  intro i
  exact div_nonneg (hv i) (le_of_lt hc)

end CRPCRD
