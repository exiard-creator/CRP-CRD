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

end CRPCRD.Omnidirectional
