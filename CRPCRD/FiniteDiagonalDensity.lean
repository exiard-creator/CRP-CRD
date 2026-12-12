import Mathlib

/-!
# Three-level diagonal density states

A finite real specialization of the scalar-readout obstruction on a
three-level density-state simplex. The states are diagonal positive
trace-one matrices, represented by their three populations.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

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

/-- A positive scale for the trace-preserving perturbation. -/
def diagonalDensityScale (α β γ : ℝ) : ℝ :=
  1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|))

theorem diagonalDensityScale_pos (α β γ : ℝ) :
    0 < diagonalDensityScale α β γ := by
  unfold diagonalDensityScale
  apply one_div_pos.mpr
  positivity

theorem diagonalDensityPerturbation_bound₁ (α β γ : ℝ) :
    |diagonalDensityScale α β γ * (β - γ)| ≤ 1 / 12 := by
  rw [diagonalDensityScale, abs_mul, abs_of_pos
    (by positivity)]
  have hden : 0 < 12 *
      (1 + |β - γ| + |γ - α| + |α - β|) := by positivity
  have hnum : |β - γ| ≤
      1 + |β - γ| + |γ - α| + |α - β| := by
    have h₁ := abs_nonneg (β - γ)
    have h₂ := abs_nonneg (γ - α)
    have h₃ := abs_nonneg (α - β)
    nlinarith
  calc
    (1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|))) *
        |β - γ| =
        |β - γ| / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) := by ring
    _ ≤ 1 / 12 := (div_le_iff₀ hden).2 (by nlinarith [hnum])

theorem diagonalDensityPerturbation_bound₂ (α β γ : ℝ) :
    |diagonalDensityScale α β γ * (γ - α)| ≤ 1 / 12 := by
  rw [diagonalDensityScale, abs_mul, abs_of_pos
    (by positivity)]
  have hden : 0 < 12 *
      (1 + |β - γ| + |γ - α| + |α - β|) := by positivity
  have hnum : |γ - α| ≤
      1 + |β - γ| + |γ - α| + |α - β| := by
    have h₁ := abs_nonneg (β - γ)
    have h₂ := abs_nonneg (γ - α)
    have h₃ := abs_nonneg (α - β)
    nlinarith
  calc
    (1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|))) *
        |γ - α| =
        |γ - α| / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) := by ring
    _ ≤ 1 / 12 := (div_le_iff₀ hden).2 (by nlinarith [hnum])

theorem diagonalDensityPerturbation_bound₃ (α β γ : ℝ) :
    |diagonalDensityScale α β γ * (α - β)| ≤ 1 / 12 := by
  rw [diagonalDensityScale, abs_mul, abs_of_pos
    (by positivity)]
  have hden : 0 < 12 *
      (1 + |β - γ| + |γ - α| + |α - β|) := by positivity
  have hnum : |α - β| ≤
      1 + |β - γ| + |γ - α| + |α - β| := by
    have h₁ := abs_nonneg (β - γ)
    have h₂ := abs_nonneg (γ - α)
    have h₃ := abs_nonneg (α - β)
    nlinarith
  calc
    (1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|))) *
        |α - β| =
        |α - β| / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) := by ring
    _ ≤ 1 / 12 := (div_le_iff₀ hden).2 (by nlinarith [hnum])

/--
A trace-preserving perturbation orthogonal to the detector
coefficients. The scale keeps all three populations nonnegative.
-/
def diagonalDensityPerturbation (α β γ : ℝ) :
    FiniteDiagonalDensity3 where
  a := 1 / 3 + diagonalDensityScale α β γ * (β - γ)
  b := 1 / 3 + diagonalDensityScale α β γ * (γ - α)
  c := 1 / 3 + diagonalDensityScale α β γ * (α - β)
  a_nonneg := by
    have h := abs_le.mp (diagonalDensityPerturbation_bound₁ α β γ)
    linarith
  b_nonneg := by
    have h := abs_le.mp (diagonalDensityPerturbation_bound₂ α β γ)
    linarith
  c_nonneg := by
    have h := abs_le.mp (diagonalDensityPerturbation_bound₃ α β γ)
    linarith
  trace_one := by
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
        exact hconstant ⟨(hβγ.trans h).symm, hβγ⟩
      have hscalePos : 0 < diagonalDensityScale α β γ :=
        diagonalDensityScale_pos α β γ
      have hzero :
          diagonalDensityScale α β γ * (γ - α) = 0 := by
        rcases hb with hscaleZero | hdiff
        · exact (hscalePos.ne' hscaleZero).elim
        · rw [hdiff]
          ring
      have : γ - α = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hscalePos.ne'
      exact hγα (sub_eq_zero.mp this)
    · have hscalePos : 0 < diagonalDensityScale α β γ :=
        diagonalDensityScale_pos α β γ
      have hzero :
          diagonalDensityScale α β γ * (β - γ) = 0 := by
        rcases ha with hscaleZero | hdiff
        · exact (hscalePos.ne' hscaleZero).elim
        · rw [hdiff]
          ring
      have : β - γ = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hscalePos.ne'
      exact hβγ (sub_eq_zero.mp this)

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
    let eA : FiniteDiagonalDensity3 := diagonalDensityVertexA
    let eB : FiniteDiagonalDensity3 :=
      ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let eC : FiniteDiagonalDensity3 :=
      ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hab := h eA eB
    have hbc := h eB eC
    simp [diagonalDensityDetector, eA, eB, eC,
      diagonalDensityVertexA] at hab hbc
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hab, hbc⟩ ρ₁ ρ₂
    have hαβγ : α = β ∧ α = γ := ⟨hab, hab.trans hbc⟩
    calc
      diagonalDensityDetector α β γ ρ₁ =
          α * (ρ₁.a + ρ₁.b + ρ₁.c) := by
            simp [diagonalDensityDetector, hαβγ.1, hαβγ.2]
            ring
      _ = α := by rw [ρ₁.trace_one]; ring
      _ = α * (ρ₂.a + ρ₂.b + ρ₂.c) := by
            rw [ρ₂.trace_one]
            ring
      _ = diagonalDensityDetector α β γ ρ₂ := by
            simp [diagonalDensityDetector, hαβγ.1, hαβγ.2]
            ring


/--
Two diagonal states have the same scalar detector output exactly when
their population difference is orthogonal to the detector coefficient
triple. This gives an explicit description of every observation fiber.
-/
theorem diagonalDensityDetector_eq_iff
    (α β γ : ℝ) (ρ₁ ρ₂ : FiniteDiagonalDensity3) :
    diagonalDensityDetector α β γ ρ₁ =
      diagonalDensityDetector α β γ ρ₂ ↔
      α * (ρ₁.a - ρ₂.a) +
        β * (ρ₁.b - ρ₂.b) +
        γ * (ρ₁.c - ρ₂.c) = 0 := by
  unfold diagonalDensityDetector
  constructor <;> intro h <;> linarith

/--
The population difference of any two trace-one diagonal states has
zero total mass, independently of whether their detector outputs agree.
-/
theorem diagonalDensity_trace_difference_zero
    (ρ₁ ρ₂ : FiniteDiagonalDensity3) :
    (ρ₁.a - ρ₂.a) + (ρ₁.b - ρ₂.b) +
      (ρ₁.c - ρ₂.c) = 0 := by
  calc
    (ρ₁.a - ρ₂.a) + (ρ₁.b - ρ₂.b) +
        (ρ₁.c - ρ₂.c) =
      (ρ₁.a + ρ₁.b + ρ₁.c) -
        (ρ₂.a + ρ₂.b + ρ₂.c) := by ring
    _ = 0 := by rw [ρ₁.trace_one, ρ₂.trace_one]; ring

/--
The diagonal restriction of the rank-one intensity detector generated
by a complex three-component vector. Only the diagonal populations of
the density state are observed.
-/
def complexDiagonalRankOneDetector
    (ψ : Fin 3 → ℂ) (ρ : FiniteDiagonalDensity3) : ℝ :=
  Complex.normSq (ψ 0) * ρ.a +
    Complex.normSq (ψ 1) * ρ.b +
    Complex.normSq (ψ 2) * ρ.c

/--
Every complex rank-one intensity detector restricted to the diagonal
three-level state simplex is non-injective. This is the diagonal
three-level specialization; it does not include off-diagonal
coherences of general density matrices.
-/
theorem complexDiagonalRankOneDetector_not_injective
    (ψ : Fin 3 → ℂ) :
    ¬ Function.Injective (complexDiagonalRankOneDetector ψ) := by
  simpa [complexDiagonalRankOneDetector, diagonalDensityDetector] using
    (diagonalDensityDetector_not_injective
      (Complex.normSq (ψ 0)) (Complex.normSq (ψ 1))
      (Complex.normSq (ψ 2)))

end

end CRPCRD.Omnidirectional
