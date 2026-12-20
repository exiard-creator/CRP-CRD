import Mathlib

/-!
# Local Pauli operators on arbitrary finite qubit tensors

A finite tensor product of qubit computational bases is represented
by bit-string configurations. The three Pauli generators are lifted
to any selected tensor site. Their involution identities are proved
for every finite number of sites.

This is an operator-level finite tensor generalization. It does not
claim a classification of all multi-qubit singlet sectors, nor does
it derive a tensor-product composition law from CRP alone.
-/

namespace CRPCRD

/-- A computational-basis configuration of n qubits. -/
abbrev FiniteQubitConfiguration (n : ℕ) := Fin n → Bool

/-- A state vector in the finite n-qubit computational basis. -/
abbrev FiniteQubitTensorState (n : ℕ) :=
  FiniteQubitConfiguration n → ℂ

/-- The Pauli X operator acting at one selected tensor site. -/
def finiteQubitPauliX {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) : FiniteQubitTensorState n :=
  fun x => ψ (Function.update x site (!x site))

/-- The Pauli Z operator acting at one selected tensor site. -/
def finiteQubitPauliZ {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) : FiniteQubitTensorState n :=
  fun x => if x site then -ψ x else ψ x

/-- The Pauli Y operator acting at one selected tensor site, with
the standard matrix convention [[0,-i],[i,0]]. -/
def finiteQubitPauliY {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) : FiniteQubitTensorState n :=
  fun x =>
    if x site then
      Complex.I * ψ (Function.update x site false)
    else
      -Complex.I * ψ (Function.update x site true)

/-- Pauli X squares to the identity at every tensor site. -/
theorem finiteQubitPauliX_square {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliX site (finiteQubitPauliX site ψ) = ψ := by
  funext x
  simp [finiteQubitPauliX]

/-- Pauli Z squares to the identity at every tensor site. -/
theorem finiteQubitPauliZ_square {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliZ site (finiteQubitPauliZ site ψ) = ψ := by
  funext x
  by_cases h : x site <;> simp [finiteQubitPauliZ, h]

/-- Pauli Y squares to the identity at every tensor site. -/
theorem finiteQubitPauliY_square {n : ℕ} (site : Fin n)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliY site (finiteQubitPauliY site ψ) = ψ := by
  funext x
  by_cases h : x site
  · have hnest :
        Function.update (Function.update x site false) site true = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [h]
      · simp [Function.update_of_ne hj]
    simp [finiteQubitPauliY, h, hnest, Function.update_self]
    calc
      -(Complex.I * (Complex.I * ψ x)) =
          -(Complex.I ^ 2 * ψ x) := by ring
      _ = ψ x := by rw [Complex.I_sq]; simp
  · have hnest :
        Function.update (Function.update x site true) site false = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [h]
      · simp [Function.update_of_ne hj]
    simp [finiteQubitPauliY, h, hnest, Function.update_self]
    calc
      -(Complex.I * (Complex.I * ψ x)) =
          -(Complex.I ^ 2 * ψ x) := by ring
      _ = ψ x := by rw [Complex.I_sq]; simp

end CRPCRD
