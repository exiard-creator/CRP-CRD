import Mathlib

/-!
# Finite amplitude–phase Fisher decomposition

A finite weighted-sum specialization of Theorem 10.7 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

For positive density weights ρᵢ, phase gradients Sᵢ, and density
derivatives ρᵢ', the squared local momentum quotient splits into a
phase-gradient term and an amplitude term. Summing with weights ρᵢ
gives the finite identity
Var(P) = Varρ(S) + (ℏ²/4) Σᵢ (ρᵢ')²/ρᵢ.

This is a finite algebraic identity. It does not formalize the
continuum differential operator, integration-by-parts hypotheses,
or the position–momentum uncertainty inequality.
-/

namespace CRPCRD

/-- Finite amplitude Fisher information Σ (ρ')²/ρ. -/
def finiteAmplitudeFisherInformation {n : ℕ}
    (ρ ρ' : Fin n → ℝ) : ℝ :=
  ∑ i, (ρ' i) ^ 2 / ρ i

/-- Weighted mean of the phase gradient. -/
def finitePhaseGradientMean {n : ℕ}
    (ρ S : Fin n → ℝ) : ℝ :=
  ∑ i, ρ i * S i

/-- Weighted second moment of the phase gradient. -/
def finitePhaseGradientSecondMoment {n : ℕ}
    (ρ S : Fin n → ℝ) : ℝ :=
  ∑ i, ρ i * (S i) ^ 2

/-- Weighted phase-gradient variance for normalized density weights. -/
def finitePhaseGradientVariance {n : ℕ}
    (ρ S : Fin n → ℝ) : ℝ :=
  finitePhaseGradientSecondMoment ρ S -
    (finitePhaseGradientMean ρ S) ^ 2

/-- Pointwise squared momentum quotient in amplitude–phase variables. -/
def finiteLocalMomentumNormSq
    (ℏ ρ ρ' S : ℝ) : ℝ :=
  S ^ 2 + (ℏ * ρ' / (2 * ρ)) ^ 2

/-- Weighted second moment of the finite local momentum quotient. -/
def finiteMomentumSecondMoment {n : ℕ}
    (ℏ : ℝ) (ρ ρ' S : Fin n → ℝ) : ℝ :=
  ∑ i, ρ i * finiteLocalMomentumNormSq ℏ (ρ i) (ρ' i) (S i)

/-- Momentum variance from the amplitude–phase local quotient. -/
def finiteMomentumVariance {n : ℕ}
    (ℏ : ℝ) (ρ ρ' S : Fin n → ℝ) : ℝ :=
  finiteMomentumSecondMoment ℏ ρ ρ' S -
    (finitePhaseGradientMean ρ S) ^ 2

/-- The finite amplitude Fisher information is nonnegative for
strictly positive density weights. -/
theorem finiteAmplitudeFisherInformation_nonneg
    {n : ℕ} (ρ ρ' : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    0 ≤ finiteAmplitudeFisherInformation ρ ρ' := by
  unfold finiteAmplitudeFisherInformation
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg (sq_nonneg _) (le_of_lt (hρ i))

/-- The weighted local momentum second moment decomposes into the
phase-gradient second moment plus the amplitude Fisher term. -/
theorem finiteMomentumSecondMoment_decomposition
    {n : ℕ} (ℏ : ℝ) (ρ ρ' S : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    finiteMomentumSecondMoment ℏ ρ ρ' S =
      finitePhaseGradientSecondMoment ρ S +
        (ℏ ^ 2 / 4) * finiteAmplitudeFisherInformation ρ ρ' := by
  unfold finiteMomentumSecondMoment finiteLocalMomentumNormSq
    finitePhaseGradientSecondMoment finiteAmplitudeFisherInformation
  calc
    (∑ i, ρ i * (S i ^ 2 + (ℏ * ρ' i / (2 * ρ i)) ^ 2)) =
        ∑ i, (ρ i * (S i) ^ 2 +
          (ℏ ^ 2 / 4) * ((ρ' i) ^ 2 / ρ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : ρ i ≠ 0 := ne_of_gt (hρ i)
            field_simp [hne]
            <;> ring
    _ = (∑ i, ρ i * (S i) ^ 2) +
          (ℏ ^ 2 / 4) * (∑ i, (ρ' i) ^ 2 / ρ i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Finite amplitude–phase momentum variance decomposition. -/
theorem finiteMomentumVariance_decomposition
    {n : ℕ} (ℏ : ℝ) (ρ ρ' S : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hρsum : ∑ i, ρ i = 1) :
    finiteMomentumVariance ℏ ρ ρ' S =
      finitePhaseGradientVariance ρ S +
        (ℏ ^ 2 / 4) * finiteAmplitudeFisherInformation ρ ρ' := by
  have _ := hρsum
  unfold finiteMomentumVariance finitePhaseGradientVariance
  rw [finiteMomentumSecondMoment_decomposition ℏ ρ ρ' S hρ]
  ring

end CRPCRD
