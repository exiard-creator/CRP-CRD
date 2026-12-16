import Mathlib
import CRPCRD.FiniteDensityAffineWeightNormalization

/-!
# Last-index decompositions for finite density mixtures

This module records the mechanical Fin.sum_univ_castSucc decompositions
for the matrix-valued finite density mixture and its scalar weighted
readout sum. These are preparatory identities for a last-weight induction.

No existing definitions or claims are modified. This module is unverified
pending a local Lean 4.19.0 / Mathlib 4.19.0 build. The user-managed
error/ directory is not part of this change.
-/

namespace CRPCRD

open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Separate the final matrix term of a normalized finite density
mixture indexed by Fin (n + 1). The right-hand side is the sum over
the Fin n cast-successor indices followed by the final index. -/
theorem finiteDensityWeightedMixture_matrix_castSucc
    (n : ℕ)
    (w : Fin (n + 1) → ℝ)
    (ρ : Fin (n + 1) → FiniteGeneralDensityState ι)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) :
    (finiteDensityWeightedMixture w ρ hw hsum).matrix =
      (∑ i : Fin n,
        (w (Fin.castSucc i) : ℂ) • (ρ (Fin.castSucc i)).matrix) +
        (w (Fin.last n) : ℂ) • (ρ (Fin.last n)).matrix := by
  simpa [finiteDensityWeightedMixture] using
    (Fin.sum_univ_castSucc
      (fun i : Fin (n + 1) =>
        (w i : ℂ) • (ρ i).matrix))

/-- Separate the final scalar readout term in a weighted sum indexed
by Fin (n + 1), in the same cast-successor order as the matrix
decomposition above. -/
theorem finiteDensityWeightedReadoutSum_castSucc
    (R : FiniteDensityDomainAffineReadout ι)
    (n : ℕ)
    (w : Fin (n + 1) → ℝ)
    (ρ : Fin (n + 1) → FiniteGeneralDensityState ι) :
    (∑ i, w i * R.value (ρ i)) =
      (∑ i : Fin n,
        w (Fin.castSucc i) * R.value (ρ (Fin.castSucc i))) +
        w (Fin.last n) * R.value (ρ (Fin.last n)) := by
  exact Fin.sum_univ_castSucc
    (fun i : Fin (n + 1) => w i * R.value (ρ i))

end

end CRPCRD
