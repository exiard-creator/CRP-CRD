import Mathlib

/-!
# The diagonal SU(2) action on two qubits

This module introduces the concrete special-unitary matrix group on
the two-dimensional complex computational space and its diagonal
Kronecker action on the two-qubit tensor coordinates.

The identity element is proved to act as the identity. The group
homomorphism law and invariance of the singlet are deliberately left
for the next batch.

UNVERIFIED: this addition has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

/-- The concrete group SU(2), as unitary complex 2×2 matrices
with determinant one. Group operations are inherited from Mathlib. -/
abbrev FiniteQubitSU2 :=
  Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The two-qubit computational state space, indexed by the two
individual qubit basis coordinates. -/
abbrev FiniteTwoQubitTensorState :=
  (Fin 2 × Fin 2) → ℂ

/-- The simultaneous, diagonal action of one SU(2) matrix on both
qubit factors, represented by the Kronecker product U ⊗ U. -/
def finiteTwoQubitDiagonalSU2Action (U : FiniteQubitSU2)
    (ψ : FiniteTwoQubitTensorState) : FiniteTwoQubitTensorState :=
  (Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)).mulVec ψ

/-- The identity element of SU(2) acts as the identity on the
two-qubit computational tensor space. -/
theorem finiteTwoQubitDiagonalSU2Action_one
    (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action (1 : FiniteQubitSU2) ψ = ψ := by
  funext x
  simp [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec,
    Matrix.kronecker]

end CRPCRD
