import Mathlib

/-!
# Finite orthogonal-return energy ledger

A finite-dimensional energy-balance analogue of Proposition 10.4
in "Omnidirectional Complementary Relational Dynamics".

The resolved and unresolved coordinates are orthogonal components.
The full energy balance and the resolved energy balance are stated
separately; subtracting them identifies the integrated return work
with the negative unresolved energy and unresolved dissipation.
This is an algebraic finite ledger, not a Navier–Stokes or PDE proof.
-/

namespace CRPCRD.Omnidirectional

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
Subtracting the resolved energy balance from the full orthogonal
energy balance gives the exact unresolved return ledger. The initial
unresolved state is zero, as in Proposition 10.4.
-/
theorem finiteResolvedReturnWork_eq_negative_unresolved_ledger
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ W : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) =
        -ν * (Dₓ + Dᵧ))
    (hresolved :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ - finiteLedgerNormSq x₀) =
        -ν * Dₓ + W) :
    W = -(1 / 2 : ℝ) * finiteLedgerNormSq y₁ - ν * Dᵧ := by
  unfold finiteLedgerNormSq at hfull hresolved
  nlinarith [hfull, hresolved]

/-- Nonnegative viscosity and unresolved dissipation force the
integrated return work to be nonpositive. -/
theorem finiteResolvedReturnWork_nonpos
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (ν Dₓ Dᵧ W : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) =
        -ν * (Dₓ + Dᵧ))
    (hresolved :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ - finiteLedgerNormSq x₀) =
        -ν * Dₓ + W)
    (hν : 0 ≤ ν) (hDᵧ : 0 ≤ Dᵧ) :
    W ≤ 0 := by
  rw [finiteResolvedReturnWork_eq_negative_unresolved_ledger
    x₀ x₁ y₁ ν Dₓ Dᵧ W hfull hresolved]
  have hnorm : 0 ≤ finiteLedgerNormSq y₁ := by
    unfold finiteLedgerNormSq
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (y₁ i))
  positivity

/-- In the inviscid finite ledger, return work is exactly minus the
unresolved energy acquired from a zero initial unresolved state. -/
theorem finiteResolvedReturnWork_inviscid
    {n : ℕ} (x₀ x₁ y₁ : Fin n → ℝ)
    (Dₓ Dᵧ W : ℝ)
    (hfull :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ -
          finiteLedgerNormSq x₀) = 0)
    (hresolved :
      (1 / 2 : ℝ) *
        (finiteLedgerNormSq x₁ - finiteLedgerNormSq x₀) = W) :
    W = -(1 / 2 : ℝ) * finiteLedgerNormSq y₁ := by
  have hfull' := hfull
  have hresolved' := hresolved
  unfold finiteLedgerNormSq at hfull' hresolved'
  nlinarith [hfull', hresolved']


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


end CRPCRD.Omnidirectional
