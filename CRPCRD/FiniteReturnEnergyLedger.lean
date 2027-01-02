import Mathlib

/-!
# Finite orthogonal-return energy ledger

A finite-dimensional energy-balance analogue of Proposition 10.4
in "Omnidirectional Complementary Relational Dynamics".

The resolved and unresolved coordinates are orthogonal components.
Return work is defined as the residual in the resolved energy balance.
The full energy balance then identifies it with the unresolved energy
change minus unresolved dissipation. The zero-initial-unresolved case
recovers the nonpositive return identity in Proposition 10.4.
This is an algebraic finite ledger, not a Navier–Stokes or PDE proof.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- Squared Euclidean energy of a finite real state. -/
def finiteLedgerNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

/-- Integrated return work recorded in the resolved energy balance. -/
def finiteResolvedReturnWork {n : ℕ}
    (x₀ x₁ : Fin n → ℝ) (ν Dₓ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (finiteLedgerNormSq x₁ - finiteLedgerNormSq x₀) +
    ν * Dₓ

/--
General finite energy ledger with a nonzero initial unresolved
component. The return work records the decrease in unresolved energy
minus the unresolved dissipation; unlike the zero-initial case, its
sign is not fixed unless the unresolved-energy change is controlled.
-/
theorem finiteResolvedReturnWork_eq_unresolved_energy_change
    {n : ℕ} (x₀ x₁ y₀ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀ - finiteLedgerNormSq y₀) =
        -ν * (Dₓ + Dᵧ)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ =
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq y₀ - finiteLedgerNormSq y₁) -
          ν * Dᵧ := by
  unfold finiteResolvedReturnWork finiteLedgerNormSq at *
  nlinarith [hfull]

/-- If unresolved energy does not decrease and dissipation is
nonnegative, the finite return work is nonpositive even when the
initial unresolved state is nonzero. -/
theorem finiteResolvedReturnWork_nonpos_of_unresolved_energy_nondecreasing
    {n : ℕ} (x₀ x₁ y₀ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀ - finiteLedgerNormSq y₀) =
        -ν * (Dₓ + Dᵧ))
    (henergy : finiteLedgerNormSq y₀ ≤ finiteLedgerNormSq y₁)
    (hν : 0 ≤ ν) (hDᵧ : 0 ≤ Dᵧ) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 := by
  rw [finiteResolvedReturnWork_eq_unresolved_energy_change
    x₀ x₁ y₀ y₁ ν Dₓ Dᵧ hfull]
  nlinarith [henergy, mul_nonneg hν hDᵧ]

/-- A concrete zero-dissipation example: when initially stored
unresolved energy is transferred into the resolved component, the
resolved return work is positive. This shows why the zero-initial
unresolved-state hypothesis matters for the sign in Proposition 10.4.
-/
theorem finiteResolvedReturnWork_positive_for_unresolved_release :
    let x₀ : Fin 1 → ℝ := fun _ => 0
    let x₁ : Fin 1 → ℝ := fun _ => 1
    let y₀ : Fin 1 → ℝ := fun _ => 1
    let y₁ : Fin 1 → ℝ := fun _ => 0
    finiteResolvedReturnWork x₀ x₁ 0 0 = 1 / 2 := by
  norm_num [finiteResolvedReturnWork, finiteLedgerNormSq]

/--
Subtracting the resolved dissipation from the full orthogonal
energy balance identifies the residual resolved work with the
negative unresolved energy and unresolved dissipation. The initial
unresolved state is zero, as in Proposition 10.4.
-/
theorem finiteResolvedReturnWork_eq_negative_unresolved_ledger
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) =
        -ν * (Dₓ + Dᵧ)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ =
      -(1 / 2 : ℝ) * finiteLedgerNormSq y₁ - ν * Dᵧ := by
  unfold finiteResolvedReturnWork finiteLedgerNormSq at *
  nlinarith [hfull]

/-- Nonnegative viscosity and unresolved dissipation force the
integrated return work to be nonpositive. -/
theorem finiteResolvedReturnWork_nonpos
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) =
        -ν * (Dₓ + Dᵧ))
    (hν : 0 ≤ ν) (hDᵧ : 0 ≤ Dᵧ) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 := by
  rw [finiteResolvedReturnWork_eq_negative_unresolved_ledger
    x₀ x₁ y₁ ν Dₓ Dᵧ hfull]
  have hnorm : 0 ≤ finiteLedgerNormSq y₁ := by
    unfold finiteLedgerNormSq
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (y₁ i))
  have hsum :
      0 ≤ (1 / 2 : ℝ) * finiteLedgerNormSq y₁ + ν * Dᵧ :=
    add_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) hnorm)
      (mul_nonneg hν hDᵧ)
  calc
    -(1 / 2 : ℝ) * finiteLedgerNormSq y₁ - ν * Dᵧ =
        -((1 / 2 : ℝ) * finiteLedgerNormSq y₁ + ν * Dᵧ) := by ring
    _ ≤ 0 := neg_nonpos.mpr hsum

/-- In the inviscid finite ledger, return work is exactly minus the
unresolved energy acquired from a zero initial unresolved state. -/
theorem finiteResolvedReturnWork_inviscid
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) = 0) :
    finiteResolvedReturnWork x₀ x₁ 0 0 =
      -(1 / 2 : ℝ) * finiteLedgerNormSq y₁ := by
  have hfull' :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) = -0 * (0 + 0) := by
    simpa using hfull
  have h := finiteResolvedReturnWork_eq_negative_unresolved_ledger
    x₀ x₁ y₁ 0 0 0 hfull'
  simpa using h

/-- A two-coordinate skew generator used to exhibit metric-dependent
energy derivatives. -/
def finiteLedgerRotation (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2, z.1)

/-- Positive diagonal quadratic energy with independently weighted
coordinates. -/
def finiteLedgerWeightedEnergy (w₁ w₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  w₁ * z.1 ^ 2 + w₂ * z.2 ^ 2

/-- Directional derivative of the weighted quadratic energy along
the finite rotation generator. -/
def finiteLedgerWeightedEnergyRate
    (w₁ w₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * (w₁ * z.1 * (finiteLedgerRotation z).1 +
    w₂ * z.2 * (finiteLedgerRotation z).2)

/-- The same skew evolution has opposite weighted-energy rates at
two states, even for one fixed positive-definite diagonal metric.
Thus a sign conclusion cannot be transferred to an arbitrary
weighted metric without its own energy ledger. -/
theorem finiteLedger_weighted_rate_has_both_signs :
    0 < 2 ∧ 0 < 1 ∧
    finiteLedgerWeightedEnergyRate 2 1 (1, 1) = -2 ∧
    finiteLedgerWeightedEnergyRate 2 1 (1, -1) = 2 := by
  norm_num [finiteLedgerWeightedEnergyRate, finiteLedgerRotation]

/-- The same rotation generator conserves the unweighted Euclidean
quadratic energy, while the weighted example above has nonzero rates. -/
theorem finiteLedger_rotation_unweighted_rate_zero (z : ℝ × ℝ) :
    2 * (z.1 * (finiteLedgerRotation z).1 +
      z.2 * (finiteLedgerRotation z).2) = 0 := by
  simp [finiteLedgerRotation]
  ring


/-- Exact finite criterion for nonpositive resolved return work.
Under the full orthogonal energy balance, the return work is
nonpositive exactly when the decrease in unresolved energy is no
larger than twice the unresolved dissipation weighted by viscosity.

**Assumptions:** finite real resolved and unresolved endpoint states,
real viscosity and unresolved dissipation, and the stated full-energy
balance. No sign restriction on viscosity, dissipation, or either
unresolved energy is required. -/
theorem finiteResolvedReturnWork_nonpos_iff_unresolved_energy_change
    {n : ℕ} (x₀ x₁ y₀ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀ - finiteLedgerNormSq y₀) =
        -ν * (Dₓ + Dᵧ)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 ↔
      finiteLedgerNormSq y₀ - finiteLedgerNormSq y₁ ≤
        2 * ν * Dᵧ := by
  rw [finiteResolvedReturnWork_eq_unresolved_energy_change
    x₀ x₁ y₀ y₁ ν Dₓ Dᵧ hfull]
  constructor <;> intro h <;> nlinarith


/-- Exact sign criterion for return work with finitely many
orthogonal unresolved channels. The unresolved energy is the sum of
the squared norms of all channel states, so energy transfer among
unresolved channels does not affect the criterion: only their total
endpoint energy enters.

**Assumptions:** finite resolved coordinates, finitely many unresolved
channels with finite real coordinate states, real viscosity and
dissipation, and the stated full energy balance. No sign restriction
on viscosity, dissipation, or individual channel energy is required. -/
def finiteLedgerFamilyNormSq {r n : ℕ}
    (y : Fin r → Fin n → ℝ) : ℝ :=
  ∑ j, finiteLedgerNormSq (y j)

/-- Under the full orthogonal energy balance, return work is
nonpositive exactly when the total decrease across all unresolved
channels is at most twice the viscosity-weighted unresolved
dissipation. -/
theorem finiteResolvedReturnWork_family_nonpos_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (y₀ y₁ : Fin r → Fin n → ℝ)
    (ν Dₓ Dᵧ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerFamilyNormSq y₁ -
          finiteLedgerNormSq x₀ - finiteLedgerFamilyNormSq y₀) =
        -ν * (Dₓ + Dᵧ)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 ↔
      finiteLedgerFamilyNormSq y₀ -
        finiteLedgerFamilyNormSq y₁ ≤ 2 * ν * Dᵧ := by
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ =
        (1 / 2 : ℝ) *
          (finiteLedgerFamilyNormSq y₀ -
            finiteLedgerFamilyNormSq y₁) - ν * Dᵧ := by
    unfold finiteResolvedReturnWork finiteLedgerFamilyNormSq
      finiteLedgerNormSq at *
    nlinarith [hfull]
  rw [hledger]
  constructor <;> intro h <;> nlinarith



/-- Weighted finite-channel return-work criterion with channel-specific
unresolved dissipation. Each unresolved channel is measured in its own
strictly positive scalar metric, and the full balance uses the sum of
the individual channel dissipation terms.

**Assumptions:** finite resolved and unresolved coordinate types;
strictly positive real weights on every unresolved channel; arbitrary
finite real endpoint states; real viscosity and resolved dissipation;
a real dissipation value for each unresolved channel; and the stated
weighted full-energy balance. No sign restriction is imposed on the
viscosity or individual dissipation values. -/
def finiteLedgerWeightedFamilyNormSq {r n : ℕ}
    (w : Fin r → ℝ) (y : Fin r → Fin n → ℝ) : ℝ :=
  ∑ j, w j * finiteLedgerNormSq (y j)

/-- Under a weighted orthogonal finite-channel energy balance, the
resolved return work is nonpositive exactly when the total weighted
unresolved-energy decrease is bounded by twice the viscosity-weighted
sum of the channel-specific unresolved dissipations. -/
theorem finiteResolvedReturnWork_weighted_family_nonpos_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hw : ∀ j, 0 < w j)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -ν * (Dₓ + ∑ j, Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 ↔
      finiteLedgerWeightedFamilyNormSq w y₀ -
        finiteLedgerWeightedFamilyNormSq w y₁ ≤
          2 * ν * ∑ j, Dᵧ j := by
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ =
        (1 / 2 : ℝ) *
          (finiteLedgerWeightedFamilyNormSq w y₀ -
            finiteLedgerWeightedFamilyNormSq w y₁) -
          ν * ∑ j, Dᵧ j := by
    unfold finiteResolvedReturnWork finiteLedgerWeightedFamilyNormSq
      finiteLedgerNormSq at *
    nlinarith [hfull]
  rw [hledger]
  constructor <;> intro h <;> nlinarith


/-- Sharp strict-sign criterion for weighted finite-channel return work.
Under the weighted orthogonal energy balance, return work is strictly
negative exactly when the total weighted unresolved-energy decrease
is strictly smaller than twice the viscosity-weighted sum of the
channel-specific unresolved dissipations.

**Assumptions:** finite resolved and unresolved coordinate types;
strictly positive real weights on every unresolved channel; arbitrary
finite real endpoint states; real viscosity and resolved dissipation;
a real dissipation value for each unresolved channel; and the stated
weighted full-energy balance. No sign restriction is imposed on the
viscosity or individual dissipation values. -/
theorem finiteResolvedReturnWork_weighted_family_neg_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hw : ∀ j, 0 < w j)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -ν * (Dₓ + ∑ j, Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ < 0 ↔
      finiteLedgerWeightedFamilyNormSq w y₀ -
        finiteLedgerWeightedFamilyNormSq w y₁ <
          2 * ν * ∑ j, Dᵧ j := by
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ =
        (1 / 2 : ℝ) *
          (finiteLedgerWeightedFamilyNormSq w y₀ -
            finiteLedgerWeightedFamilyNormSq w y₁) -
          ν * ∑ j, Dᵧ j := by
    unfold finiteResolvedReturnWork finiteLedgerWeightedFamilyNormSq
      finiteLedgerNormSq at *
    nlinarith [hfull]
  rw [hledger]
  constructor <;> intro h <;> nlinarith

/-- Exact weighted channel ledger identity for finite unresolved
families. The resolved return work is the weighted total decrease of
unresolved channel energy minus viscosity times the sum of the
channel-specific dissipations. This exposes the aggregate balance
underlying the sign criteria as an explicit equality.

**Assumptions:** finite resolved coordinates and a finite family of
finite-dimensional real unresolved channel states; arbitrary real
channel weights, viscosity, resolved dissipation, and channel
dissipations; and the stated weighted full-energy balance. No
positivity assumption on weights or sign restriction on dissipation
parameters is needed for this algebraic identity. -/
theorem finiteResolvedReturnWork_weighted_family_ledger_identity
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -ν * (Dₓ + ∑ j, Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ =
      (1 / 2 : ℝ) *
        (finiteLedgerWeightedFamilyNormSq w y₀ -
          finiteLedgerWeightedFamilyNormSq w y₁) -
        ν * ∑ j, Dᵧ j := by
  unfold finiteResolvedReturnWork finiteLedgerWeightedFamilyNormSq
    finiteLedgerNormSq at *
  nlinarith [hfull]




/-- Exact finite weighted-channel energy ledger with heterogeneous
viscosity coefficients. Each unresolved channel may have its own
viscosity, independently of the resolved-sector viscosity. The full
balance therefore separates the unresolved energy transfer from the
sum of channel-specific dissipative contributions.

**Assumptions:** finite resolved coordinates and a finite family of
finite-dimensional real unresolved channel states; arbitrary real
channel weights, resolved viscosity and dissipation, channel-specific
viscosities and dissipations; and the stated weighted full-energy
balance. No positivity or sign assumptions are required. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ =
      (1 / 2 : ℝ) *
        (finiteLedgerWeightedFamilyNormSq w y₀ -
          finiteLedgerWeightedFamilyNormSq w y₁) -
        ∑ j, νᵧ j * Dᵧ j := by
  unfold finiteResolvedReturnWork finiteLedgerWeightedFamilyNormSq
    finiteLedgerNormSq at *
  nlinarith [hfull]




/-- Exact nonpositivity criterion for a weighted finite unresolved
family with channel-dependent viscosity coefficients. Unlike the
common-viscosity criterion, each channel contributes its own product
of viscosity and dissipation to the total ledger.

**Assumptions:** finite resolved coordinates and finitely many
finite-dimensional real unresolved channel states; arbitrary real
channel weights, channel viscosities and dissipations, resolved
viscosity and dissipation; and the heterogeneous weighted full-energy
balance. No positivity or sign assumptions are required. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_nonpos_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ ≤ 0 ↔
      finiteLedgerWeightedFamilyNormSq w y₀ -
        finiteLedgerWeightedFamilyNormSq w y₁ ≤
          2 * ∑ j, νᵧ j * Dᵧ j := by
  rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
    x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
  constructor <;> intro h <;> nlinarith



/-- Sharp strict-sign criterion for a heterogeneous weighted finite-channel
return ledger. Under the full energy balance, the resolved return work
is strictly negative exactly when the weighted unresolved-energy decrease
is strictly smaller than twice the sum of channel-specific
viscosity-weighted dissipations.

**Assumptions:** finite resolved coordinates and finitely many
finite-dimensional real unresolved channel states; arbitrary real
channel weights, channel viscosities and dissipations, resolved
viscosity and dissipation; and the stated heterogeneous weighted
full-energy balance. No positivity or sign assumptions are required. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_neg_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ < 0 ↔
      finiteLedgerWeightedFamilyNormSq w y₀ -
        finiteLedgerWeightedFamilyNormSq w y₁ <
          2 * ∑ j, νᵧ j * Dᵧ j := by
  rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
    x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
  constructor <;> intro h <;> nlinarith



/-- Exact cancellation criterion for a heterogeneous weighted finite-channel
return ledger. The resolved return work vanishes precisely when the
total weighted unresolved-energy decrease equals twice the sum of
channel-specific viscosity-weighted dissipations. This identifies the
boundary between positive and negative return work without imposing
sign conditions on weights, viscosities, or dissipations.

**Assumptions:** finite resolved coordinates and finitely many
finite-dimensional real unresolved channel states; arbitrary real
channel weights, channel viscosities and dissipations, resolved
viscosity and dissipation; and the stated heterogeneous weighted
full-energy balance. No positivity or sign assumptions are required. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_eq_zero_iff_unresolved_energy_change
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ = 0 ↔
      finiteLedgerWeightedFamilyNormSq w y₀ -
        finiteLedgerWeightedFamilyNormSq w y₁ =
          2 * ∑ j, νᵧ j * Dᵧ j := by
  rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
    x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
  constructor <;> intro h <;> nlinarith


/-- Channelwise balance implies exact cancellation of the aggregate
resolved return work for a heterogeneous weighted finite family.
Unlike an aggregate cancellation condition, the hypothesis requires
each unresolved channel's weighted energy decrease to match its own
viscosity-weighted dissipation contribution.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; the stated heterogeneous weighted full-energy balance;
and the stated balance identity for every unresolved channel. No
positivity or sign assumptions are imposed. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_channelwise_balance_eq_zero
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j))
    (hchannel : ∀ j,
      w j * (finiteLedgerNormSq (y₀ j) -
        finiteLedgerNormSq (y₁ j)) = 2 * νᵧ j * Dᵧ j) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ = 0 := by
  apply (finiteResolvedReturnWork_heterogeneous_weighted_family_eq_zero_iff_unresolved_energy_change
    x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull).2
  have hsum :
      (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
        (∑ j, w j * finiteLedgerNormSq (y₁ j)) =
          2 * ∑ j, νᵧ j * Dᵧ j := by
    calc
      (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
          (∑ j, w j * finiteLedgerNormSq (y₁ j)) =
        ∑ j, (w j * finiteLedgerNormSq (y₀ j) -
          w j * finiteLedgerNormSq (y₁ j)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ j, 2 * (νᵧ j * Dᵧ j) := by
            apply Finset.sum_congr rfl
            intro j hj
            linear_combination hchannel j
      _ = 2 * ∑ j, νᵧ j * Dᵧ j := by
            rw [Finset.mul_sum]
  simpa [finiteLedgerWeightedFamilyNormSq] using hsum


/-- Under channelwise nonnegative balance deficits, aggregate cancellation
of heterogeneous weighted return work is equivalent to exact balance in
every unresolved channel. The nonnegativity condition rules out
cancellation between channels with opposite-signed balance defects.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; the heterogeneous weighted full-energy balance; and
nonnegativity of each channel's weighted energy decrease minus twice
its viscosity-weighted dissipation. No positivity of the individual
weights or viscosities is otherwise assumed. -/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_zero_iff_channelwise_balance_of_nonnegative_deficits
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j))
    (hdeficit : ∀ j,
      0 ≤ w j * (finiteLedgerNormSq (y₀ j) -
        finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ = 0 ↔
      ∀ j,
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) = 2 * νᵧ j * Dᵧ j := by
  have haggregate :=
    (finiteResolvedReturnWork_heterogeneous_weighted_family_eq_zero_iff_unresolved_energy_change
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull)
  have hsum :
      (∑ j, (w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j)) = 0 ↔
        finiteLedgerWeightedFamilyNormSq w y₀ -
          finiteLedgerWeightedFamilyNormSq w y₁ =
            2 * ∑ j, νᵧ j * Dᵧ j := by
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) -
            finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) =
          ∑ j, 2 * (νᵧ j * Dᵧ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    constructor <;> intro h <;> linarith
  rw [haggregate, ← hsum]
  constructor
  · intro h
    have hzero :
        ∑ j, (w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j) = 0 :=
      h
    intro j
    have hallzero := Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun j =>
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j)
      (fun j hj => hdeficit j)
    have hjzero := (hallzero.mp hzero) j (Finset.mem_univ j)
    simp only [] at hjzero
    linarith [hjzero]
  · intro h
    apply Finset.sum_eq_zero
    intro j hj
    rw [h j]
    ring


end


/-- Strict positivity criterion for a heterogeneous weighted finite-channel
return ledger when every channel balance deficit is nonnegative. In this
regime, positive aggregate resolved return work occurs exactly when at
least one unresolved channel has a strictly positive weighted energy
decrease in excess of its own viscosity-weighted dissipation. Thus the
aggregate sign has a channelwise finite witness, not merely a summed
inequality.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; the heterogeneous weighted full-energy balance; and
nonnegativity of every channel balance deficit. No positivity of the
individual weights or viscosities is assumed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_pos_iff_positive_channel_deficit
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j))
    (hdeficit : ∀ j,
      0 ≤ w j * (finiteLedgerNormSq (y₀ j) -
        finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j) :
    0 < finiteResolvedReturnWork x₀ x₁ ν Dₓ ↔
      ∃ j, 0 <
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j := by
  have hsum :
      (∑ j, (w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j)) =
        finiteLedgerWeightedFamilyNormSq w y₀ -
          finiteLedgerWeightedFamilyNormSq w y₁ -
          2 * ∑ j, νᵧ j * Dᵧ j := by
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) -
            finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) =
          2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    linear_combination hdist - htwo
  have hpositive :
      0 < finiteResolvedReturnWork x₀ x₁ ν Dₓ ↔
        0 < ∑ j,
          (w j * (finiteLedgerNormSq (y₀ j) -
            finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j) := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull, hsum]
    constructor <;> intro h <;> linarith
  rw [hpositive]
  constructor
  · intro hs
    by_contra hnone
    push_neg at hnone
    have hz : ∀ j,
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j = 0 :=
      fun j => le_antisymm (hnone j) (hdeficit j)
    simp [hz] at hs
  · rintro ⟨j, hj⟩
    have hle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun j =>
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j)
      (fun j hj => hdeficit j) (Finset.mem_univ j)
    simp only [] at hle
    linarith


/-- Strict negativity criterion for a heterogeneous weighted finite-channel
return ledger under channelwise nonpositive balance deficits. The aggregate
resolved return work is strictly negative exactly when at least one channel
has a strictly negative weighted energy-decrease deficit. This is the
sign-reversed finite witness counterpart of the nonnegative-deficit
positivity criterion.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; the heterogeneous weighted full-energy balance; and
nonpositivity of every channel balance deficit. No positivity of the
individual weights or viscosities is assumed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_neg_iff_negative_channel_deficit
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j))
    (hdeficit : ∀ j,
      w j * (finiteLedgerNormSq (y₀ j) -
        finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j ≤ 0) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ < 0 ↔
      ∃ j,
        w j * (finiteLedgerNormSq (y₀ j) -
          finiteLedgerNormSq (y₁ j)) - 2 * νᵧ j * Dᵧ j < 0 := by
  have hfull' :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₀ +
          finiteLedgerWeightedFamilyNormSq w y₀ -
          finiteLedgerNormSq x₁ -
          finiteLedgerWeightedFamilyNormSq w y₁) =
        -(ν * (-Dₓ) + ∑ j, νᵧ j * (-Dᵧ j)) := by
    have hsumneg :
        (∑ j, νᵧ j * (-Dᵧ j)) = -(∑ j, νᵧ j * Dᵧ j) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hsumneg]
    linear_combination -hfull
  have hdeficit' : ∀ j,
      0 ≤ w j * (finiteLedgerNormSq (y₁ j) -
        finiteLedgerNormSq (y₀ j)) - 2 * νᵧ j * (-Dᵧ j) := by
    intro j
    have h := hdeficit j
    linarith
  have hpositive :=
    finiteResolvedReturnWork_heterogeneous_weighted_family_pos_iff_positive_channel_deficit
      x₁ x₀ w y₁ y₀ νᵧ (fun j => -Dᵧ j) ν (-Dₓ) hfull' hdeficit'
  constructor
  · intro hnegative
    have hwork :
        0 < finiteResolvedReturnWork x₁ x₀ ν (-Dₓ) := by
      unfold finiteResolvedReturnWork at *
      linarith
    obtain ⟨j, hj⟩ := hpositive.mp hwork
    simp only [] at hj
    refine ⟨j, ?_⟩
    linarith
  · rintro ⟨j, hj⟩
    have hchannel :
        0 < w j * (finiteLedgerNormSq (y₁ j) -
          finiteLedgerNormSq (y₀ j)) - 2 * νᵧ j * (-Dᵧ j) := by
      linarith
    have hwork :
        0 < finiteResolvedReturnWork x₁ x₀ ν (-Dₓ) :=
      hpositive.mpr ⟨j, hchannel⟩
    unfold finiteResolvedReturnWork at *
    linarith


/--
For a heterogeneous weighted finite-channel return ledger with arbitrary
signed channel balance deficits, positive resolved return work occurs
exactly when the total positive part of the channel deficits exceeds the
total magnitude of their negative part. Unlike the channelwise
nonnegative-deficit criterion, this permits positive and negative channel
contributions to coexist and characterizes their exact aggregate
competition.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; and the heterogeneous weighted full-energy balance. No
sign restriction on any channel deficit, weight, or viscosity is imposed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_pos_iff_positive_deficit_mass_exceeds_negative_deficit_mass
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    0 < finiteResolvedReturnWork x₀ x₁ ν Dₓ ↔
      (∑ j, max
        (w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j) 0) >
      ∑ j, max
        (-(w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j)) 0 := by
  let deficit : Fin r → ℝ := fun j =>
    w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
      2 * νᵧ j * Dᵧ j
  have hsplit : ∀ j, deficit j = max (deficit j) 0 - max (-(deficit j)) 0 := by
    intro j
    by_cases hj : 0 ≤ deficit j
    · rw [max_eq_left hj, max_eq_right (by linarith : -(deficit j) ≤ 0)]
      simp
    · have hj' : deficit j < 0 := lt_of_not_ge hj
      rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith : 0 ≤ -(deficit j))]
      simp
  have hsum :
      (∑ j, deficit j) =
        (∑ j, max (deficit j) 0) -
          ∑ j, max (-(deficit j)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hsplit j
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ = (1 / 2 : ℝ) * ∑ j, deficit j := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
    dsimp [deficit]
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) = 2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdist, htwo]
    ring
  rw [hledger, hsum]
  dsimp [deficit]
  constructor <;> intro h <;> linarith


/--
For a heterogeneous weighted finite-channel return ledger with arbitrary
signed channel balance deficits, zero resolved return work is equivalent
to exact balance between the total positive deficit mass and the total
magnitude of the negative deficit mass. Thus channelwise cancellation is
not required: opposite-signed channel contributions may cancel exactly
at the aggregate level.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; and the heterogeneous weighted full-energy balance. No
sign restriction on channel deficits, weights, or viscosities is imposed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_zero_iff_balanced_positive_negative_deficit_mass
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ = 0 ↔
      (∑ j, max
        (w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j) 0) =
      ∑ j, max
        (-(w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j)) 0 := by
  let deficit : Fin r → ℝ := fun j =>
    w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
      2 * νᵧ j * Dᵧ j
  have hsplit : ∀ j, deficit j = max (deficit j) 0 - max (-(deficit j)) 0 := by
    intro j
    by_cases hj : 0 ≤ deficit j
    · rw [max_eq_left hj, max_eq_right (by linarith : -(deficit j) ≤ 0)]
      simp
    · have hj' : deficit j < 0 := lt_of_not_ge hj
      rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith : 0 ≤ -(deficit j))]
      simp
  have hsum :
      (∑ j, deficit j) =
        (∑ j, max (deficit j) 0) -
          ∑ j, max (-(deficit j)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hsplit j
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ = (1 / 2 : ℝ) * ∑ j, deficit j := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
    dsimp [deficit]
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) = 2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdist, htwo]
    ring
  rw [hledger, hsum]
  dsimp [deficit]
  constructor <;> intro h <;> linarith


/--
Exact magnitude formula for resolved return work in a heterogeneous
weighted finite-channel ledger with arbitrary signed channel deficits.
The magnitude of the aggregate return work is one half of the absolute
difference between total positive deficit mass and total negative deficit
mass. This quantifies the residual imbalance even when both signs occur.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; and the heterogeneous weighted full-energy balance. No
sign restriction on channel deficits, weights, or viscosities is imposed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_abs_eq_half_abs_signed_deficit_mass
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    |finiteResolvedReturnWork x₀ x₁ ν Dₓ| =
      (1 / 2 : ℝ) *
        |(∑ j, max
          (w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
            2 * νᵧ j * Dᵧ j) 0) -
          ∑ j, max
          (-(w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
            2 * νᵧ j * Dᵧ j)) 0| := by
  let deficit : Fin r → ℝ := fun j =>
    w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
      2 * νᵧ j * Dᵧ j
  have hsplit : ∀ j, deficit j = max (deficit j) 0 - max (-(deficit j)) 0 := by
    intro j
    by_cases hj : 0 ≤ deficit j
    · rw [max_eq_left hj, max_eq_right (by linarith : -(deficit j) ≤ 0)]
      simp
    · have hj' : deficit j < 0 := lt_of_not_ge hj
      rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith : 0 ≤ -(deficit j))]
      simp
  have hsum :
      (∑ j, deficit j) =
        (∑ j, max (deficit j) 0) -
          ∑ j, max (-(deficit j)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hsplit j
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ = (1 / 2 : ℝ) * ∑ j, deficit j := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
    dsimp [deficit]
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) = 2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdist, htwo]
    ring
  rw [hledger, hsum]
  dsimp [deficit]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]


/--
Strict negativity criterion for a heterogeneous weighted finite-channel
return ledger with arbitrary signed channel balance deficits. The resolved
return work is negative exactly when the total magnitude of negative
channel deficits exceeds the total positive channel deficit mass. Unlike
the channelwise nonpositive witness criterion, this permits mixed signs
and gives the exact aggregate threshold.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; and the heterogeneous weighted full-energy balance. No
sign restriction on channel deficits, weights, or viscosities is imposed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_neg_iff_negative_deficit_mass_exceeds_positive_deficit_mass
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ < 0 ↔
      (∑ j, max
        (w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j) 0) <
      ∑ j, max
        (-(w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
          2 * νᵧ j * Dᵧ j)) 0 := by
  let deficit : Fin r → ℝ := fun j =>
    w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
      2 * νᵧ j * Dᵧ j
  have hsplit : ∀ j, deficit j = max (deficit j) 0 - max (-(deficit j)) 0 := by
    intro j
    by_cases hj : 0 ≤ deficit j
    · rw [max_eq_left hj, max_eq_right (by linarith : -(deficit j) ≤ 0)]
      simp
    · have hj' : deficit j < 0 := lt_of_not_ge hj
      rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith : 0 ≤ -(deficit j))]
      simp
  have hsum :
      (∑ j, deficit j) =
        (∑ j, max (deficit j) 0) -
          ∑ j, max (-(deficit j)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hsplit j
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ = (1 / 2 : ℝ) * ∑ j, deficit j := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
    dsimp [deficit]
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) = 2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdist, htwo]
    ring
  rw [hledger, hsum]
  dsimp [deficit]
  constructor <;> intro h <;> linarith


/--
Signed Jordan-decomposition identity for resolved return work in a
heterogeneous weighted finite-channel ledger. The return work equals
one half of the total positive channel-deficit mass minus one half of
the total magnitude of the negative channel-deficit mass. This retains
the orientation of the aggregate imbalance, complementing the
corresponding absolute-magnitude formula.

**Assumptions:** finite real resolved coordinates and finitely many
finite-dimensional real unresolved channels; arbitrary real channel
weights, channel viscosities and dissipations, resolved viscosity and
dissipation; and the heterogeneous weighted full-energy balance. No
sign restriction on channel deficits, weights, or viscosities is imposed.
-/
theorem finiteResolvedReturnWork_heterogeneous_weighted_family_eq_half_signed_deficit_mass
    {n r : ℕ} (x₀ x₁ : Fin n → ℝ)
    (w : Fin r → ℝ) (y₀ y₁ : Fin r → Fin n → ℝ)
    (νᵧ Dᵧ : Fin r → ℝ) (ν Dₓ : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ +
          finiteLedgerWeightedFamilyNormSq w y₁ -
          finiteLedgerNormSq x₀ -
          finiteLedgerWeightedFamilyNormSq w y₀) =
        -(ν * Dₓ + ∑ j, νᵧ j * Dᵧ j)) :
    finiteResolvedReturnWork x₀ x₁ ν Dₓ =
      (1 / 2 : ℝ) *
        ((∑ j, max
          (w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
            2 * νᵧ j * Dᵧ j) 0) -
          ∑ j, max
          (-(w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
            2 * νᵧ j * Dᵧ j)) 0) := by
  let deficit : Fin r → ℝ := fun j =>
    w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j)) -
      2 * νᵧ j * Dᵧ j
  have hsplit : ∀ j, deficit j = max (deficit j) 0 - max (-(deficit j)) 0 := by
    intro j
    by_cases hj : 0 ≤ deficit j
    · rw [max_eq_left hj, max_eq_right (by linarith : -(deficit j) ≤ 0)]
      simp
    · have hj' : deficit j < 0 := lt_of_not_ge hj
      rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith : 0 ≤ -(deficit j))]
      simp
  have hsum :
      (∑ j, deficit j) =
        (∑ j, max (deficit j) 0) -
          ∑ j, max (-(deficit j)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hsplit j
  have hledger :
      finiteResolvedReturnWork x₀ x₁ ν Dₓ = (1 / 2 : ℝ) * ∑ j, deficit j := by
    rw [finiteResolvedReturnWork_heterogeneous_weighted_family_ledger_identity
      x₀ x₁ w y₀ y₁ νᵧ Dᵧ ν Dₓ hfull]
    dsimp [deficit]
    unfold finiteLedgerWeightedFamilyNormSq
    rw [Finset.sum_sub_distrib]
    have hdist :
        (∑ j, w j * (finiteLedgerNormSq (y₀ j) - finiteLedgerNormSq (y₁ j))) =
          (∑ j, w j * finiteLedgerNormSq (y₀ j)) -
            ∑ j, w j * finiteLedgerNormSq (y₁ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htwo :
        (∑ j, 2 * νᵧ j * Dᵧ j) = 2 * ∑ j, νᵧ j * Dᵧ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdist, htwo]
    ring
  rw [hledger, hsum]
  dsimp [deficit]
  ring


end CRPCRD.Omnidirectional
