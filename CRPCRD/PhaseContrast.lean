import Mathlib

/-!
# Four-cell phase contrast

Finite scalar formalization of Proposition 14.1 in
"Omnidirectional Complementary Relational Dynamics".

The four-cell contrast isolates the term odd in both the prepared
flow sign and loop orientation. Preparation-only and loop-only terms
cancel exactly. No approximation or physical phase model is assumed.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- Four-cell contrast under reversal of the preparation and loop signs. -/
def doubleOddContrast (k₀ : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (f k₀ 1 - f (-k₀) 1 - f k₀ (-1) + f (-k₀) (-1)) / 4

/--
The decomposed phase model: a term odd in both signs, a loop-only
term, a preparation-only term, and a residual interaction.
-/
def factorialPhaseModel
    (A : ℝ) (G P : ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (k s : ℝ) : ℝ :=
  s * k * A + G s + P k + E k s

/--
Proposition 14.1: the double-odd contrast cancels all terms that are
even in either sign and returns k₀ A plus the residual interaction
contrast.
-/
theorem doubleOddContrast_factorialPhaseModel
    (k₀ A : ℝ) (G P : ℝ → ℝ) (E : ℝ → ℝ → ℝ) :
    doubleOddContrast k₀ (factorialPhaseModel A G P E) =
      k₀ * A + doubleOddContrast k₀ E := by
  simp [doubleOddContrast, factorialPhaseModel]
  ring

/-- A preparation-independent residual has zero double-odd contrast. -/
theorem doubleOddContrast_eq_zero_of_residual_preparation_independent
    (k₀ : ℝ) (G : ℝ → ℝ) :
    doubleOddContrast k₀ (fun _ s => G s) = 0 := by
  simp [doubleOddContrast]
  ring

/-- A loop-independent residual has zero double-odd contrast. -/
theorem doubleOddContrast_eq_zero_of_residual_loop_independent
    (k₀ : ℝ) (P : ℝ → ℝ) :
    doubleOddContrast k₀ (fun k _ => P k) = 0 := by
  simp [doubleOddContrast]
  ring

end

end CRPCRD.Omnidirectional
