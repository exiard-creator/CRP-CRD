import Mathlib
import CRPCRD.FiniteDensityAffineExtension

/-!
# Last-weight algebraic step for finite affine readouts

This module isolates the final readout calculation in a last-weight
induction for a finite convex mixture. It assumes that the normalized
mixture of the preceding states has already been constructed and that
the original weighted mixture has been identified with the corresponding
binary mixture. Under those hypotheses, binary affinity gives the
required readout formula.

This is a genuine algebraic induction step, but it does not construct
the normalized tail state or prove the decomposition identity. Thus it
is not yet the arbitrary finite-weight theorem. No shift-existence
result or unconditional affine extension is proved here.

Finite-dimensional only. No existing declarations are modified.
This module is unverified pending a local Lean 4.19.0 / Mathlib 4.19.0
build. The user-managed error/ directory is not part of this change.
-/

namespace CRPCRD

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The last-weight readout calculation.

The state σ is the normalized mixture of all terms except k.
hdecomp records the required matrix-level identification with the
binary mixture (1 - w k) * σ + w k * ρ k. The theorem then derives
the corresponding weighted readout sum from binary affinity. -/
theorem finiteDensityDomainAffineReadout_lastWeight_step
    (R : FiniteDensityDomainAffineReadout ι)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ)
    (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1)
    (k : κ)
    (σ : FiniteGeneralDensityState ι)
    (htail_weight :
      ∑ i ∈ Finset.univ.erase k, w i = 1 - w k)
    (htail_readout :
      R.value σ =
        (∑ i ∈ Finset.univ.erase k, w i * R.value (ρ i)) /
          (1 - w k))
    (hα0 : 0 ≤ 1 - w k)
    (hα1 : 1 - w k ≤ 1)
    (hlt : w k < 1)
    (hdecomp :
      finiteDensityWeightedMixture w ρ hw hsum =
        finiteDensityConvexMix σ (ρ k) (1 - w k) hα0 hα1) :
    R.value (finiteDensityWeightedMixture w ρ hw hsum) =
      (∑ i ∈ Finset.univ.erase k, w i * R.value (ρ i)) +
        w k * R.value (ρ k) := by
  have hden : 1 - w k ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  rw [hdecomp]
  rw [R.binary_affine σ (ρ k) (1 - w k) hα0 hα1]
  rw [htail_readout]
  field_simp [hden]
  <;> ring

end

end CRPCRD
