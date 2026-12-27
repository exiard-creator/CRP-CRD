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
or the continuum position–momentum uncertainty inequality. It also proves a finite Gaussian-score equality identity under an explicit linear-score hypothesis.
-/

namespace CRPCRD

noncomputable section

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


/-- The finite amplitude Fisher information vanishes exactly when
the density derivative vanishes at every coordinate. Strict positivity
of the density weights rules out cancellation between nonzero
coordinate contributions. -/
theorem finiteAmplitudeFisherInformation_eq_zero_iff
    {n : ℕ} (ρ ρ' : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    finiteAmplitudeFisherInformation ρ ρ' = 0 ↔
      ∀ i, ρ' i = 0 := by
  constructor
  · intro hzero i
    have hnonneg : ∀ j, 0 ≤ (ρ' j) ^ 2 / ρ j := by
      intro j
      exact div_nonneg (sq_nonneg _) (le_of_lt (hρ j))
    have hle :
        (ρ' i) ^ 2 / ρ i ≤
          ∑ j, (ρ' j) ^ 2 / ρ j :=
      Finset.single_le_sum
        (fun j hj => hnonneg j) (Finset.mem_univ i)
    have hterm : (ρ' i) ^ 2 / ρ i = 0 :=
      le_antisymm (by simpa [finiteAmplitudeFisherInformation] using hzero ▸ hle)
        (hnonneg i)
    have hnum : (ρ' i) ^ 2 = 0 := by
      rcases (div_eq_zero_iff).mp hterm with h | h
      · exact h
      · exact False.elim ((ne_of_gt (hρ i)) h)
    nlinarith
  · intro hzero
    simp [finiteAmplitudeFisherInformation, hzero]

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


/-- For normalized nonnegative weights, the weighted phase-gradient
variance is a sum of weighted squares and is therefore nonnegative. -/
theorem finitePhaseGradientVariance_nonneg
    {n : ℕ} (ρ S : Fin n → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i)
    (hρsum : ∑ i, ρ i = 1) :
    0 ≤ finitePhaseGradientVariance ρ S := by
  let μ := finitePhaseGradientMean ρ S
  have hmean : (∑ i, ρ i * S i) = μ := rfl
  have hsumSquares :
      (∑ i, ρ i * (S i - μ) ^ 2) =
        (∑ i, ρ i * (S i) ^ 2) -
          2 * μ * (∑ i, ρ i * S i) +
            μ ^ 2 * (∑ i, ρ i) := by
    calc
      (∑ i, ρ i * (S i - μ) ^ 2) =
        ∑ i, (ρ i * (S i) ^ 2 -
          (2 * μ) * (ρ i * S i) + μ ^ 2 * ρ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, ρ i * (S i) ^ 2) -
          (∑ i, (2 * μ) * (ρ i * S i)) +
            (∑ i, μ ^ 2 * ρ i) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, ρ i * (S i) ^ 2) -
          2 * μ * (∑ i, ρ i * S i) +
            μ ^ 2 * (∑ i, ρ i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum] <;> ring
  have hsumSquares' :
      (∑ i, ρ i * (S i - μ) ^ 2) =
        (∑ i, ρ i * (S i) ^ 2) - μ ^ 2 := by
    rw [hmean, hρsum] at hsumSquares
    nlinarith [hsumSquares]
  have hvariance :
      finitePhaseGradientVariance ρ S =
        ∑ i, ρ i * (S i - μ) ^ 2 := by
    unfold finitePhaseGradientVariance finitePhaseGradientSecondMoment
      finitePhaseGradientMean
    rw [hmean]
    exact hsumSquares'.symm
  rw [hvariance]
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hρ i) (sq_nonneg (S i - μ))

/-- The finite amplitude–phase decomposition gives a lower bound by
the amplitude Fisher-information contribution alone. -/
theorem finiteMomentumVariance_ge_amplitudeFisher
    {n : ℕ} (ℏ : ℝ) (ρ ρ' S : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hρsum : ∑ i, ρ i = 1) :
    (ℏ ^ 2 / 4) * finiteAmplitudeFisherInformation ρ ρ' ≤
      finiteMomentumVariance ℏ ρ ρ' S := by
  rw [finiteMomentumVariance_decomposition ℏ ρ ρ' S hρ hρsum]
  have hphase := finitePhaseGradientVariance_nonneg ρ S
    (fun i => le_of_lt (hρ i)) hρsum
  nlinarith


/-- Finite position variance about an explicitly supplied center. -/
def finitePositionVariance {n : ℕ}
    (ρ x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, ρ i * (x i - μ) ^ 2

/-- Finite position-score covariance for the score ρ'/ρ. -/
def finitePositionScoreCovariance {n : ℕ}
    (ρ ρ' x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, ρ i * (x i - μ) * (ρ' i / ρ i)

/-- If the finite logarithmic score is exactly linear in centered
position with slope -slope, the covariance-Fisher product identity is
sharp. This is a finite score-profile statement, not a claim that a
finite-support density is a Gaussian on ℝ, and it does not supply the
continuum integration-by-parts identity Cov(x,ρ'/ρ) = -1. -/
theorem finiteGaussianScore_fisher_equality
    {n : ℕ} (ρ ρ' x : Fin n → ℝ) (μ slope : ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hscore : ∀ i, ρ' i = -slope * (x i - μ) * ρ i) :
    (finitePositionScoreCovariance ρ ρ' x μ) ^ 2 =
      finitePositionVariance ρ x μ *
        finiteAmplitudeFisherInformation ρ ρ' := by
  have hcov :
      finitePositionScoreCovariance ρ ρ' x μ =
        -slope * finitePositionVariance ρ x μ := by
    unfold finitePositionScoreCovariance finitePositionVariance
    calc
      (∑ i, ρ i * (x i - μ) * (ρ' i / ρ i)) =
          ∑ i, -slope * (ρ i * (x i - μ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hscore i]
            have hne : ρ i ≠ 0 := ne_of_gt (hρ i)
            field_simp
            <;> ring
      _ = -slope * (∑ i, ρ i * (x i - μ) ^ 2) := by
            rw [Finset.mul_sum]
  have hfish :
      finiteAmplitudeFisherInformation ρ ρ' =
        slope ^ 2 * finitePositionVariance ρ x μ := by
    unfold finiteAmplitudeFisherInformation finitePositionVariance
    calc
      (∑ i, (ρ' i) ^ 2 / ρ i) =
          ∑ i, slope ^ 2 * (ρ i * (x i - μ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hscore i]
            have hne : ρ i ≠ 0 := ne_of_gt (hρ i)
            field_simp
            <;> ring
      _ = slope ^ 2 * (∑ i, ρ i * (x i - μ) ^ 2) := by
            rw [Finset.mul_sum]
  rw [hcov, hfish]
  ring

end



/-- Finite weighted Cauchy--Schwarz bound for position and logarithmic
score. Strictly positive weights make the score well-defined. This is
the algebraic covariance--Fisher inequality; it does not assert the
continuum integration-by-parts identity or the Cramér--Rao lower bound
with right-hand side one. -/
theorem finitePositionScoreCovariance_sq_le_variance_mul_fisher
    {n : ℕ} (ρ ρ' x : Fin n → ℝ) (μ : ℝ)
    (hρ : ∀ i, 0 < ρ i) :
    (finitePositionScoreCovariance ρ ρ' x μ) ^ 2 ≤
      finitePositionVariance ρ x μ *
        finiteAmplitudeFisherInformation ρ ρ' := by
  let u : Fin n → ℝ := fun i =>
    Real.sqrt (ρ i) * (x i - μ)
  let v : Fin n → ℝ := fun i =>
    ρ' i / Real.sqrt (ρ i)
  have hsqrt : ∀ i, Real.sqrt (ρ i) ≠ 0 := by
    intro i
    exact ne_of_gt (Real.sqrt_pos.2 (hρ i))
  have hcov :
      finitePositionScoreCovariance ρ ρ' x μ =
        ∑ i, u i * v i := by
    unfold finitePositionScoreCovariance
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [u, v]
    have hρne : ρ i ≠ 0 := ne_of_gt (hρ i)
    have hs : Real.sqrt (ρ i) ≠ 0 := hsqrt i
    field_simp [hρne, hs]
    ring
  have hvar :
      finitePositionVariance ρ x μ = ∑ i, (u i) ^ 2 := by
    unfold finitePositionVariance
    dsimp [u]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      ρ i * (x i - μ) ^ 2 =
          (Real.sqrt (ρ i)) ^ 2 * (x i - μ) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt (hρ i))]
      _ = (Real.sqrt (ρ i) * (x i - μ)) ^ 2 := by ring
  have hfish :
      finiteAmplitudeFisherInformation ρ ρ' =
        ∑ i, (v i) ^ 2 := by
    unfold finiteAmplitudeFisherInformation
    dsimp [v]
    apply Finset.sum_congr rfl
    intro i hi
    have hs : Real.sqrt (ρ i) ≠ 0 := hsqrt i
    calc
      (ρ' i) ^ 2 / ρ i =
          (ρ' i) ^ 2 / (Real.sqrt (ρ i)) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt (hρ i))]
      _ = (ρ' i / Real.sqrt (ρ i)) ^ 2 := by
            field_simp [hs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ u v
  rw [hcov, hvar, hfish]
  exact hcs


/-- Finite Cramér--Rao inequality under the explicit score
normalization Covρ(x, ρ'/ρ) = -1. The normalization is the finite
analogue of the integration-by-parts identity; it is an assumption,
not an automatic consequence of finite support. -/
theorem finiteCramerRao_positionVariance_mul_fisher_ge_one
    {n : ℕ} (ρ ρ' x : Fin n → ℝ) (μ : ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hscore_normalized :
      finitePositionScoreCovariance ρ ρ' x μ = -1) :
    1 ≤ finitePositionVariance ρ x μ *
      finiteAmplitudeFisherInformation ρ ρ' := by
  have hcs :=
    finitePositionScoreCovariance_sq_le_variance_mul_fisher
      ρ ρ' x μ hρ
  rw [hscore_normalized] at hcs
  nlinarith

/-- Coarse-graining a nonempty finite event cannot increase its
amplitude Fisher-information contribution. The derivative of the
aggregated weight is the sum of the coordinate derivatives, and
the aggregated weight is the sum of the positive coordinate weights.
This is the finite event-level Fisher contraction inequality.

The event must be nonempty so that its aggregated weight is strictly
positive. No normalization of the weights or derivatives is assumed. -/
theorem finiteAmplitudeFisherInformation_event_coarseGrain_le
    {n : ℕ} (s : Finset (Fin n)) (ρ ρ' : Fin n → ℝ)
    (hs : s.Nonempty) (hρ : ∀ i ∈ s, 0 < ρ i) :
    (∑ i ∈ s, ρ' i) ^ 2 / (∑ i ∈ s, ρ i) ≤
      ∑ i ∈ s, (ρ' i) ^ 2 / ρ i := by
  let u : Fin n → ℝ := fun i => ρ' i / Real.sqrt (ρ i)
  let v : Fin n → ℝ := fun i => Real.sqrt (ρ i)
  have hsqrt : ∀ i ∈ s, Real.sqrt (ρ i) ≠ 0 := by
    intro i hi
    exact ne_of_gt (Real.sqrt_pos.2 (hρ i hi))
  have hcross :
      (∑ i ∈ s, u i * v i) = ∑ i ∈ s, ρ' i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [u, v]
    exact div_mul_cancel₀ _ (hsqrt i hi)
  have hweight :
      (∑ i ∈ s, (v i) ^ 2) = ∑ i ∈ s, ρ i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [v]
    rw [Real.sq_sqrt (le_of_lt (hρ i hi))]
  have hinfo :
      (∑ i ∈ s, (u i) ^ 2) =
        ∑ i ∈ s, (ρ' i) ^ 2 / ρ i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [u]
    have hs' : Real.sqrt (ρ i) ≠ 0 := hsqrt i hi
    calc
      (ρ' i / Real.sqrt (ρ i)) ^ 2 =
          (ρ' i) ^ 2 / (Real.sqrt (ρ i)) ^ 2 := by
            field_simp [hs']
      _ = (ρ' i) ^ 2 / ρ i := by
            rw [Real.sq_sqrt (le_of_lt (hρ i hi))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  rw [hcross, hweight, hinfo] at hcs
  have hweight_pos : 0 < ∑ i ∈ s, ρ i :=
    Finset.sum_pos (fun i hi => hρ i hi) hs
  apply (div_le_iff₀ hweight_pos).2
  nlinarith [hcs]


/-- Exact finite Fisher-information loss under event coarse-graining.
The loss is the weighted within-event variance of the logarithmic
score ρ'/ρ. Thus the contraction inequality is strict precisely
when the score is not constant on the event.

Assumptions: the event is finite and nonempty, and its weights are
strictly positive. No normalization or sign condition on ρ' is
required. -/
theorem finiteAmplitudeFisherInformation_event_coarseGrain_defect
    {n : ℕ} (s : Finset (Fin n)) (ρ ρ' : Fin n → ℝ)
    (hs : s.Nonempty) (hρ : ∀ i ∈ s, 0 < ρ i) :
    (∑ i ∈ s, (ρ' i) ^ 2 / ρ i) -
        (∑ i ∈ s, ρ' i) ^ 2 / (∑ i ∈ s, ρ i) =
      ∑ i ∈ s, ρ i *
        (ρ' i / ρ i -
          (∑ j ∈ s, ρ' j) / (∑ j ∈ s, ρ j)) ^ 2 := by
  let W := ∑ i ∈ s, ρ i
  let D := ∑ i ∈ s, ρ' i
  let m := D / W
  have hW : 0 < W := by
    dsimp [W]
    exact Finset.sum_pos (fun i hi => hρ i hi) hs
  have hWne : W ≠ 0 := ne_of_gt hW
  have hD : D = m * W := by
    dsimp [m]
    field_simp [hWne]
  have hexpand :
      (∑ i ∈ s, ρ i * (ρ' i / ρ i - m) ^ 2) =
        (∑ i ∈ s, (ρ' i) ^ 2 / ρ i) -
          2 * m * D + m ^ 2 * W := by
    calc
      (∑ i ∈ s, ρ i * (ρ' i / ρ i - m) ^ 2) =
          ∑ i ∈ s,
            ((ρ' i) ^ 2 / ρ i - 2 * m * ρ' i + m ^ 2 * ρ i) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hne : ρ i ≠ 0 := ne_of_gt (hρ i hi)
              field_simp [hne]
              <;> ring
      _ = (∑ i ∈ s, (ρ' i) ^ 2 / ρ i) -
            2 * m * D + m ^ 2 * W := by
              dsimp [D, W]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
  change
    (∑ i ∈ s, (ρ' i) ^ 2 / ρ i) - D ^ 2 / W =
      ∑ i ∈ s, ρ i * (ρ' i / ρ i - m) ^ 2
  rw [hexpand]
  dsimp [m]
  field_simp [hWne]
  <;> ring


/-- Equality in finite-event Fisher coarse-graining holds exactly when
the logarithmic score is constant on the event. Equivalently, every
coordinate score equals the aggregate score (the derivative of the
event weight divided by the event weight).

Assumptions: the event is finite and nonempty, and all weights on it
are strictly positive. Derivative values are arbitrary real numbers;
no normalization is imposed. -/
theorem finiteAmplitudeFisherInformation_event_coarseGrain_eq_iff
    {n : ℕ} (s : Finset (Fin n)) (ρ ρ' : Fin n → ℝ)
    (hs : s.Nonempty) (hρ : ∀ i ∈ s, 0 < ρ i) :
    (∑ i ∈ s, ρ' i) ^ 2 / (∑ i ∈ s, ρ i) =
        ∑ i ∈ s, (ρ' i) ^ 2 / ρ i ↔
      ∀ i ∈ s,
        ρ' i / ρ i =
          (∑ j ∈ s, ρ' j) / (∑ j ∈ s, ρ j) := by
  let m := (∑ j ∈ s, ρ' j) / (∑ j ∈ s, ρ j)
  have hW : 0 < ∑ i ∈ s, ρ i :=
    Finset.sum_pos (fun i hi => hρ i hi) hs
  have hterm_nonneg : ∀ i ∈ s,
      0 ≤ ρ i * (ρ' i / ρ i - m) ^ 2 := by
    intro i hi
    exact mul_nonneg (le_of_lt (hρ i hi)) (sq_nonneg _)
  have hdef :=
    finiteAmplitudeFisherInformation_event_coarseGrain_defect
      s ρ ρ' hs hρ
  change
    (∑ i ∈ s, (ρ' i) ^ 2 / ρ i) -
        (∑ i ∈ s, ρ' i) ^ 2 / (∑ i ∈ s, ρ i) =
      ∑ i ∈ s, ρ i * (ρ' i / ρ i - m) ^ 2 at hdef
  constructor
  · intro heq i hi
    have hsum : ∑ j ∈ s, ρ j * (ρ' j / ρ j - m) ^ 2 = 0 := by
      rw [← hdef]
      linarith
    have hle :
        ρ i * (ρ' i / ρ i - m) ^ 2 ≤
          ∑ j ∈ s, ρ j * (ρ' j / ρ j - m) ^ 2 :=
      Finset.single_le_sum
        (fun j hj => hterm_nonneg j hj) hi
    have hzero : ρ i * (ρ' i / ρ i - m) ^ 2 = 0 :=
      le_antisymm (by simpa [hsum] using hle) (hterm_nonneg i hi)
    have hsq : (ρ' i / ρ i - m) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact False.elim ((ne_of_gt (hρ i hi)) h)
      · exact h
    have : ρ' i / ρ i - m = 0 := (sq_eq_zero_iff).mp hsq
    have hm : m = (∑ j ∈ s, ρ' j) / (∑ j ∈ s, ρ j) := rfl
    linarith
  · intro hscore
    have hsum :
        ∑ i ∈ s, ρ i * (ρ' i / ρ i - m) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hscore i hi]
      have hm : m = (∑ j ∈ s, ρ' j) / (∑ j ∈ s, ρ j) := rfl
      rw [hm]
      simp
    linarith [hdef, hsum]



end CRPCRD
