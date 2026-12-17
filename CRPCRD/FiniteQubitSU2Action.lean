import Mathlib

/-!
# The diagonal SU(2) action on two qubits

Source correspondence: Proposition 16.5 of Section 16 in
*Complementary Relational Dynamics and Three-Dimensional Closure*.

This module defines the simultaneous two-qubit action U ⊗ U for
U ∈ SU(2). It proves the Kronecker mixed-product identity, the
representation law, and invariance of the computational vector
|01⟩ − |10⟩ using det(U)=1. The paper writes the normalized vector
(|01⟩−|10⟩)/√2; the scalar normalization is omitted here because
it does not affect invariance.

Scope limitation: Proposition 16.5 also states uniqueness, up to
overall phase, among normalized vectors invariant under every
U ∈ SU(2). This module proves invariance of the displayed singlet
only; it does not prove that uniqueness statement, normalization, or
the derivation from the infinitesimal generators. It does not claim
that the CRP alone selects the tensor-product Hilbert space or the
SU(2) representation; the paper explicitly treats these as model
premises.

UNVERIFIED: these additions have not yet been checked by the project's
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
noncomputable def finiteTwoQubitDiagonalSU2Action (U : FiniteQubitSU2)
    (ψ : FiniteTwoQubitTensorState) : FiniteTwoQubitTensorState :=
  (Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)).mulVec ψ

/-- The identity element of SU(2) acts as the identity on the
two-qubit computational tensor space. -/
theorem finiteTwoQubitDiagonalSU2Action_one
    (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action (1 : FiniteQubitSU2) ψ = ψ := by
  classical
  funext x
  rcases x with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The mixed-product identity for the diagonal Kronecker action:
(UV) ⊗ (UV) = (U ⊗ U)(V ⊗ V). -/
theorem finiteTwoQubitDiagonalSU2Action_kronecker_mul
    (U V : FiniteQubitSU2) :
    Matrix.kronecker
        ((U * V : FiniteQubitSU2) : Matrix (Fin 2) (Fin 2) ℂ)
        ((U * V : FiniteQubitSU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
        (U : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.kronecker (V : Matrix (Fin 2) (Fin 2) ℂ)
        (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  change Matrix.kronecker
      ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        (V : Matrix (Fin 2) (Fin 2) ℂ))
      ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)) = _
  exact Matrix.mul_kronecker_mul
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ)

/-- Multiplication in SU(2) acts by composition:
the action of U * V is U acting after V. -/
theorem finiteTwoQubitDiagonalSU2Action_mul
    (U V : FiniteQubitSU2) (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action (U * V) ψ =
      finiteTwoQubitDiagonalSU2Action U
        (finiteTwoQubitDiagonalSU2Action V ψ) := by
  simp only [finiteTwoQubitDiagonalSU2Action]
  rw [finiteTwoQubitDiagonalSU2Action_kronecker_mul]
  exact (Matrix.mulVec_mulVec ψ
    (Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
      (U : Matrix (Fin 2) (Fin 2) ℂ))
    (Matrix.kronecker (V : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2) (Fin 2) ℂ))).symm

/-- The unnormalized computational two-qubit singlet
|01⟩ − |10⟩ in pair-indexed tensor coordinates. -/
def finiteTwoQubitSU2Singlet : FiniteTwoQubitTensorState :=
  fun x => if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

set_option maxHeartbeats 1000000 in
/-- Coordinate formula for the diagonal action on the singlet.
The antisymmetric two-index expression is the 2×2 determinant. -/
theorem finiteTwoQubitDiagonalSU2Action_singlet_apply
    (U : FiniteQubitSU2) (i j : Fin 2) :
    finiteTwoQubitDiagonalSU2Action U finiteTwoQubitSU2Singlet (i, j) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) i 0 *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j 1 -
        (U : Matrix (Fin 2) (Fin 2) ℂ) i 1 *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j 0 := by
  classical
  fin_cases i <;> fin_cases j <;>
    simp [finiteTwoQubitDiagonalSU2Action, finiteTwoQubitSU2Singlet,
      Matrix.mulVec, Matrix.kronecker, Matrix.kroneckerMap, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.zero_eta, Fin.isValue] <;>
      ring

set_option maxHeartbeats 1000000 in
/-- Every SU(2) element fixes the two-qubit singlet. The proof uses
det(U)=1, which is the special-unitary condition. -/
theorem finiteTwoQubitDiagonalSU2Action_singlet
    (U : FiniteQubitSU2) :
    finiteTwoQubitDiagonalSU2Action U finiteTwoQubitSU2Singlet =
      finiteTwoQubitSU2Singlet := by
  have hdet :
      (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have hdet' := hdet
  rw [Matrix.det_fin_two] at hdet'
  funext x
  rcases x with ⟨i, j⟩
  rw [finiteTwoQubitDiagonalSU2Action_singlet_apply]
  fin_cases i <;> fin_cases j
  · simp [finiteTwoQubitSU2Singlet, Fin.ext_iff]
  · simp [finiteTwoQubitSU2Singlet, Prod.mk.injEq, Fin.ext_iff]
    ring
  · simpa [finiteTwoQubitSU2Singlet, Prod.mk.injEq, Fin.ext_iff] using hdet'
  · simp [finiteTwoQubitSU2Singlet, Prod.mk.injEq, Fin.ext_iff]
    linear_combination -hdet'
  · simp [finiteTwoQubitSU2Singlet, Prod.mk.injEq, Fin.ext_iff]
    ring

end CRPCRD
