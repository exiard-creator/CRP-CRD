import Mathlib

/-!
# Finite two-qubit singlet generator kernel

A computational-basis algebraic specialization of Proposition 16.5
in "Complementary Relational Dynamics and Three-Dimensional Closure".

The simultaneous kernel of the total z- and x-spin generators on
two qubits is exactly the one-dimensional singlet line. This proves
the finite generator-kernel statement in a chosen basis; it does not
construct the full SU(2) representation or prove invariance under
every simultaneous rotation.
-/

namespace CRPCRD

/-- A two-qubit state in the ordered computational basis 00, 01, 10, 11. -/
abbrev TwoQubitState := Fin 4 → ℂ

/-- Total z-spin generator in the computational basis. -/
def totalZGenerator (ψ : TwoQubitState) : TwoQubitState :=
  fun i =>
    if i = 0 then 2 * ψ 0
    else if i = 3 then -2 * ψ 3
    else 0

/-- Total x-spin generator in the computational basis. -/
def totalXGenerator (ψ : TwoQubitState) : TwoQubitState :=
  fun i =>
    if i = 0 then ψ 1 + ψ 2
    else if i = 1 then ψ 0 + ψ 3
    else if i = 2 then ψ 0 + ψ 3
    else ψ 1 + ψ 2

/-- The unnormalized two-qubit singlet vector. -/
def computationalSinglet : TwoQubitState :=
  fun i => if i = 1 then 1 else if i = 2 then -1 else 0

/--
The common kernel of the total x- and z-spin generators is exactly
the complex line spanned by the singlet vector.
-/
theorem common_total_spin_kernel_eq_singlet_line
    (ψ : TwoQubitState) :
    (totalZGenerator ψ = 0 ∧ totalXGenerator ψ = 0) ↔
      ∃ α : ℂ, ψ = α • computationalSinglet := by
  constructor
  · rintro ⟨hz, hx⟩
    have h₀ : ψ 0 = 0 := by
      have h := congrFun hz 0
      simp [totalZGenerator] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have h₃ : ψ 3 = 0 := by
      have h := congrFun hz 3
      simp [totalZGenerator] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have h₁₂ : ψ 2 = -ψ 1 := by
      have h := congrFun hx 0
      simp [totalXGenerator] at h
      have h' : ψ 2 + ψ 1 = 0 := by simpa [add_comm] using h
      exact (add_eq_zero_iff_eq_neg.mp h')
    refine ⟨ψ 1, ?_⟩
    funext i
    fin_cases i <;> simp [computationalSinglet, h₀, h₃, h₁₂]
  · rintro ⟨α, rfl⟩
    constructor <;> funext i <;> fin_cases i <;>
      simp [totalZGenerator, totalXGenerator, computationalSinglet]

/-- The computational singlet is nonzero. -/
theorem computationalSinglet_ne_zero :
    computationalSinglet ≠ 0 := by
  intro h
  have h₁ := congrFun h 1
  simp [computationalSinglet] at h₁

end CRPCRD
