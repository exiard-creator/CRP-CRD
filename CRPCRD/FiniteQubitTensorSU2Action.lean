import CRPCRD.FiniteQubitSU2Action

/-!
# Componentwise diagonal SU(2) matrices on finite bit strings

For a finite number n of qubits, this module defines the matrix A(U)
directly by its computational-basis entries:
  A(U) x y = ∏ i, U (x i) (y i).
It proves that the identity element of SU(2) gives the identity matrix.

UNVERIFIED: this addition has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build. It proves the identity and composition
laws; standard even-qubit singlet invariance is not included in this batch.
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

/-- The componentwise diagonal action respects multiplication in SU(2):
the matrix associated with U * V is the product of the matrices
associated with U and V. -/
theorem finiteQubitDiagonalSU2Matrix_mul (n : Nat)
    (U V : FiniteQubitSU2) :
    finiteQubitDiagonalSU2Matrix n (U * V) =
      finiteQubitDiagonalSU2Matrix n U *
        finiteQubitDiagonalSU2Matrix n V := by
  classical
  ext x z
  simp only [finiteQubitDiagonalSU2Matrix, Matrix.mul_apply]
  calc
    (∑ y : FiniteQubitBitString n,
        (∏ i, (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
          (∏ i, (V : Matrix (Fin 2) (Fin 2) ℂ) (y i) (z i))) =
      ∑ y : FiniteQubitBitString n,
        ∏ i, ((U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) *
          (V : Matrix (Fin 2) (Fin 2) ℂ) (y i) (z i)) := by
        congr 1
        funext y
        rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Fin 2,
        ((U : Matrix (Fin 2) (Fin 2) ℂ) (x i) b *
          (V : Matrix (Fin 2) (Fin 2) ℂ) b (z i)) := by
        rw [← Finset.prod_univ_sum]
        simp
    _ = ∏ i, ((U * V : Matrix (Fin 2) (Fin 2) ℂ) (x i) (z i)) := by
        congr 1
        funext i
        simp [Matrix.mul_apply]

end CRPCRD
