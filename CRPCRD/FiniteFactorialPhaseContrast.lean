import Mathlib

/-!
# Finite factorial contrast for dynamical and geometric phases

A direct finite algebraic formalization of Proposition 14.1 in
"Omnidirectional Complementary Relational Dynamics: Sphere-Indexed
Kernels, Gauge Transport, Memory, and Two-Turn Return".

The four-cell contrast is odd in both the prepared-flow sign and
the loop orientation. It therefore cancels every preparation-only
term and every loop-only term, retaining the bilinear dynamical
contribution plus the corresponding contrast of the residual error.
This is an algebraic discrimination identity, not an experimental
validation or a derivation of the physical radial profile.
-/

namespace CRPCRD.Omnidirectional

/-- The four-cell phase contrast, with the paper's normalization. -/
def finiteDoubleOddContrast (F : ℝ → ℝ → ℝ) (k₀ : ℝ) : ℝ :=
  (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4

/-- A phase table with a bilinear dynamical term, a loop-only
geometric term, a preparation-only term, and a residual interaction. -/
def finiteFactorialPhase
    (k₀ A : ℝ)
    (G P E : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun k s => s * k * A + G s 0 + P k 0 + E k s

/-- The double-odd contrast of the ideal bilinear term is k₀ A. -/
theorem finiteDoubleOddContrast_bilinear
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => s * k * A) k₀ =
      k₀ * A := by
  unfold finiteDoubleOddContrast
  ring

/-- A term independent of prepared-flow sign is canceled by the
double-odd contrast. -/
theorem finiteDoubleOddContrast_loop_only
    (k₀ : ℝ) (G : ℝ → ℝ) :
    finiteDoubleOddContrast (fun _ s => G s) k₀ = 0 := by
  unfold finiteDoubleOddContrast
  ring

/-- A term independent of loop orientation is canceled by the
double-odd contrast. -/
theorem finiteDoubleOddContrast_preparation_only
    (k₀ : ℝ) (P : ℝ → ℝ) :
    finiteDoubleOddContrast (fun k _ => P k) k₀ = 0 := by
  unfold finiteDoubleOddContrast
  ring

/-- The four-cell contrast of the full model separates the
bilinear dynamical contribution from nuisance terms. -/
theorem finiteFactorialPhase_contrast
    (k₀ A : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddContrast
      (finiteFactorialPhase k₀ A G P E) k₀ =
      k₀ * A + finiteDoubleOddContrast E k₀ := by
  unfold finiteDoubleOddContrast finiteFactorialPhase
  ring

/-- If the residual interaction is even in either factor, its
double-odd contrast vanishes. -/
theorem finiteDoubleOddContrast_residual_zero_of_even_flow
    (k₀ : ℝ) (E : ℝ → ℝ → ℝ)
    (heven : ∀ s, E k₀ s = E (-k₀) s) :
    finiteDoubleOddContrast E k₀ = 0 := by
  unfold finiteDoubleOddContrast
  rw [heven 1, heven (-1)]
  ring

/-- If the residual interaction is even under loop reversal, its
double-odd contrast vanishes. -/
theorem finiteDoubleOddContrast_residual_zero_of_even_loop
    (k₀ : ℝ) (E : ℝ → ℝ → ℝ)
    (heven : ∀ k, E k 1 = E k (-1)) :
    finiteDoubleOddContrast E k₀ = 0 := by
  unfold finiteDoubleOddContrast
  rw [heven k₀, heven (-k₀)]
  ring

/-- An aligned-gradient null preparation, represented by A = 0,
has no ideal bilinear double-odd signal. -/
theorem finiteFactorialPhase_aligned_null
    (k₀ : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddContrast
      (finiteFactorialPhase k₀ 0 G P E) k₀ =
      finiteDoubleOddContrast E k₀ := by
  rw [finiteFactorialPhase_contrast]
  ring

/-- Reversing the prepared-flow amplitude reverses the ideal
dynamical contrast. -/
theorem finiteDoubleOddContrast_flow_reversal
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => s * k * (-A)) k₀ =
      - finiteDoubleOddContrast (fun k s => s * k * A) k₀ := by
  unfold finiteDoubleOddContrast
  ring

/-- Reversing the orientation convention changes the sign of the
ideal bilinear dynamical contrast. -/
theorem finiteDoubleOddContrast_loop_reversal
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => (-s) * k * A) k₀ =
      - finiteDoubleOddContrast (fun k s => s * k * A) k₀ := by
  unfold finiteDoubleOddContrast
  ring

end CRPCRD.Omnidirectional
