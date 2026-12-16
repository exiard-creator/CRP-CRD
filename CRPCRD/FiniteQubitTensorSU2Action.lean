import CRPCRD.FiniteQubitSU2Action

/-!
# Componentwise diagonal SU(2) matrices on finite bit strings

For a finite number n of qubits, this module defines the matrix A(U)
directly by its computational-basis entries:
  A(U) x y = ∏ i, U (x i) (y i).
It proves that the identity element of SU(2) gives the identity matrix.

UNVERIFIED: this addition has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build. The composition law and standard
even-qubit singlet invariance are not included in this batch.
-/

namespace CRPCRD

/-- Computational basis labels for n qubits, represented as bit-strings. -/
abbrev FiniteQubitBitString (n : Nat) := Fin n → Fin 2

/-- The componentwise diagonal action matrix on n-qubit bit-strings.
Its (x,y) entry is the product of the one-qubit matrix entries
U (x i) (y i) over all sites i. -/
def finiteQubitDiagonalSU2Matrix (n : Nat) (U : FiniteQubitSU2) :
    Matrix (FiniteQubitBitString n) (FiniteQubitBitString n) ℂ :=
  fun x y => ∏ i, (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)

/-- The componentwise matrix associated with the identity SU(2)
element is the identity matrix on the full bit-string space. -/
theorem finiteQubitDiagonalSU2Matrix_one (n : Nat) :
    finiteQubitDiagonalSU2Matrix n (1 : FiniteQubitSU2) = 1 := by
  classical
  ext x y
  simp only [finiteQubitDiagonalSU2Matrix, Matrix.one_apply]
  change (∏ i : Fin n, if x i = y i then (1 : ℂ) else 0) =
    if x = y then 1 else 0
  by_cases hxy : x = y
  · subst y
    simp
  · have hcoord : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hcoord
    have hzero : (if x i = y i then (1 : ℂ) else 0) = 0 := by
      simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [hxy]

end CRPCRD
