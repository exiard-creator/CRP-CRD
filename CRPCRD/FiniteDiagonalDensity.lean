import Mathlib

/-!
# Three-level diagonal density states

A finite real specialization of the scalar-readout obstruction on a
three-level density-state simplex. The states are diagonal positive
trace-one matrices, represented by their three populations.
-/

namespace CRPCRD.Omnidirectional

/-- A diagonal three-level density state, represented by its populations. -/
structure FiniteDiagonalDensity3 where
  a : ℝ
  b : ℝ
  c : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  trace_one : a + b + c = 1

/-- A real scalar detector on the three diagonal populations. -/
def diagonalDensityDetector (α β γ : ℝ)
    (ρ : FiniteDiagonalDensity3) : ℝ :=
  α * ρ.a + β * ρ.b + γ * ρ.c

/-- The uniform diagonal state. -/
def diagonalDensityCenter : FiniteDiagonalDensity3 where
  a := 1 / 3
  b := 1 / 3
  c := 1 / 3
  a_nonneg := by norm_num
  b_nonneg := by norm_num
  c_nonneg := by norm_num
  trace_one := by norm_num

/-- The first vertex of the probability simplex. -/
def diagonalDensityVertexA : FiniteDiagonalDensity3 where
  a := 1
  b := 0
  c := 0
  a_nonneg := by norm_num
  b_nonneg := by norm_num
  c_nonneg := by norm_num
  trace_one := by norm_num

/--
A trace-preserving perturbation orthogonal to the detector
coefficients. The scale is chosen uniformly so that all populations
remain nonnegative.
-/
def diagonalDensityPerturbation (α β γ : ℝ) :
    FiniteDiagonalDensity3 := by
  let λ : ℝ := 1 /
    (12 * (1 + |β - γ| + |γ - α| + |α - β|))
  have hden : 0 < 12 *
      (1 + |β - γ| + |γ - α| + |α - β|) := by positivity
  have hλ : 0 < λ := by
    dsimp [λ]
    positivity
  have hab : |λ * (β - γ)| ≤ 1 / 12 := by
    dsimp [λ]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) <
      12 * (1 + |β - γ| + |γ - α| + |α - β|))]
    apply (div_le_iff₀ hden).2
    have h1 := abs_nonneg (γ - α)
    have h2 := abs_nonneg (α - β)
    nlinarith [abs_nonneg (β - γ)]
  have hbc : |λ * (γ - α)| ≤ 1 / 12 := by
    dsimp [λ]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) <
      12 * (1 + |β - γ| + |γ - α| + |α - β|))]
    apply (div_le_iff₀ hden).2
    have h1 := abs_nonneg (β - γ)
    have h2 := abs_nonneg (α - β)
    nlinarith [abs_nonneg (γ - α)]
  have hca : |λ * (α - β)| ≤ 1 / 12 := by
    dsimp [λ]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) <
      12 * (1 + |β - γ| + |γ - α| + |α - β|))]
    apply (div_le_iff₀ hden).2
    have h1 := abs_nonneg (β - γ)
    have h2 := abs_nonneg (γ - α)
    nlinarith [abs_nonneg (α - β)]
  refine
    { a := 1 / 3 + λ * (β - γ)
      b := 1 / 3 + λ * (γ - α)
      c := 1 / 3 + λ * (α - β)
      a_nonneg := ?_
      b_nonneg := ?_
      c_nonneg := ?_
      trace_one := ?_ }
  · have := abs_le.mp hab
    linarith
  · have := abs_le.mp hbc
    linarith
  · have := abs_le.mp hca
    linarith
  · dsimp
    ring

/-- The perturbation has the same detector output as the center. -/
theorem diagonalDensityPerturbation_same_readout
    (α β γ : ℝ) :
    diagonalDensityDetector α β γ
      (diagonalDensityPerturbation α β γ) =
    diagonalDensityDetector α β γ diagonalDensityCenter := by
  simp [diagonalDensityDetector, diagonalDensityPerturbation,
    diagonalDensityCenter]
  ring

/--
Every scalar linear detector on the three-level diagonal density
simplex is non-injective. If its coefficients are all equal, the
detector is constant; otherwise a nonzero trace-preserving
population perturbation is invisible to it.
-/
theorem diagonalDensityDetector_not_injective
    (α β γ : ℝ) :
    ¬ Function.Injective (diagonalDensityDetector α β γ) := by
  intro hinj
  by_cases hconstant : α = β ∧ β = γ
  · have hread :
        diagonalDensityDetector α β γ diagonalDensityCenter =
        diagonalDensityDetector α β γ diagonalDensityVertexA := by
      simp [diagonalDensityDetector, diagonalDensityCenter,
        diagonalDensityVertexA, hconstant.1, hconstant.2]
      ring
    have hstates := hinj hread
    have ha := congrArg FiniteDiagonalDensity3.a hstates
    norm_num [diagonalDensityCenter, diagonalDensityVertexA] at ha
  · have hread := diagonalDensityPerturbation_same_readout α β γ
    have hstates :
        diagonalDensityPerturbation α β γ =
          diagonalDensityCenter := hinj hread
    have ha := congrArg FiniteDiagonalDensity3.a hstates
    have hb := congrArg FiniteDiagonalDensity3.b hstates
    simp [diagonalDensityPerturbation, diagonalDensityCenter] at ha hb
    by_cases hβγ : β = γ
    · have hγα : γ ≠ α := by
        intro h
        exact hconstant ⟨hβγ.symm.trans h, hβγ⟩
      have hλ : 0 <
          1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) := by
        positivity
      have : (1 / (12 * (1 + |β - γ| + |γ - α| +
          |α - β|))) * (γ - α) = 0 := by
        nlinarith [hb]
      have : γ - α = 0 := (mul_eq_zero.mp this).resolve_left hλ.ne'
      exact hγα this
    · have hλ : 0 <
          1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) := by
        positivity
      have : (1 / (12 * (1 + |β - γ| + |γ - α| +
          |α - β|))) * (β - γ) = 0 := by
        nlinarith [ha]
      have : β - γ = 0 := (mul_eq_zero.mp this).resolve_left hλ.ne'
      exact hβγ this

/-- The detector is constant on the simplex exactly when all
three population coefficients agree. -/
theorem diagonalDensityDetector_constant_iff
    (α β γ : ℝ) :
    (∀ ρ₁ ρ₂ : FiniteDiagonalDensity3,
      diagonalDensityDetector α β γ ρ₁ =
        diagonalDensityDetector α β γ ρ₂) ↔
      α = β ∧ β = γ := by
  constructor
  · intro h
    have hab := h diagonalDensityVertexA
      ({ a := 0, b := 1, c := 0,
         a_nonneg := by norm_num, b_nonneg := by norm_num,
         c_nonneg := by norm_num, trace_one := by norm_num } :
        FiniteDiagonalDensity3)
    have hbc := h
      ({ a := 0, b := 1, c := 0,
         a_nonneg := by norm_num, b_nonneg := by norm_num,
         c_nonneg := by norm_num, trace_one := by norm_num } :
        FiniteDiagonalDensity3)
      ({ a := 0, b := 0, c := 1,
         a_nonneg := by norm_num, b_nonneg := by norm_num,
         c_nonneg := by norm_num, trace_one := by norm_num } :
        FiniteDiagonalDensity3)
    simp [diagonalDensityDetector, diagonalDensityVertexA] at hab hbc
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hab, hbc⟩ ρ₁ ρ₂
    simp [diagonalDensityDetector, ← hab, ← hbc]
    rw [← mul_add, ρ₁.trace_one, ρ₂.trace_one]

end CRPCRD.Omnidirectional
