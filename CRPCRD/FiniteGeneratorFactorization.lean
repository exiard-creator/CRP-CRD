import Mathlib

/-!
# Finite-dimensional generator factorization

A matrix-level specialization of Theorem 8.2 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

An orthogonal complex structure J and a skew-symmetric generator K
that commutes with J determine a symmetric operator Ω = JK, and
K = -JΩ. The factor Ω is unique. This is a finite real matrix result;
it does not formalize unbounded operators, operator domains, or the
general Hilbert-space theorem.
-/

namespace CRPCRD

variable {n : ℕ}

abbrev RealOperator (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/--
If J is orthogonal and J² = -I, then its transpose is -J.
The hypothesis Matrix.transpose J multiplied by J equals the identity is the coordinate orthogonality condition.
-/
theorem transpose_eq_neg_of_orthogonal_and_square
    (J : RealOperator n)
    (horth : Matrix.transpose J * J = 1)
    (hsquare : J * J = -1) :
    Matrix.transpose J = -J := by
  calc
    Matrix.transpose J = Matrix.transpose J * 1 := by simp
    _ = Matrix.transpose J * (J * (-J)) := by simp [hsquare]
    _ = (Matrix.transpose J * J) * (-J) := by rw [mul_assoc]
    _ = 1 * (-J) := by rw [horth]
    _ = -J := by simp

/-- The self-adjoint candidate Ω = JK in the finite matrix model. -/
def finiteSpatialGenerator
    (J K : RealOperator n) : RealOperator n :=
  J * K

/--
Finite-dimensional version of the symmetry conclusion in Theorem 8.2.
If J is an orthogonal complex structure, K is skew-symmetric, and
J commutes with K, then Ω = JK is symmetric.
-/
theorem finiteSpatialGenerator_symmetric
    (J K : RealOperator n)
    (horth : Matrix.transpose J * J = 1)
    (hsquare : J * J = -1)
    (hskew : Matrix.transpose K = -K)
    (hcomm : J * K = K * J) :
    Matrix.transpose (finiteSpatialGenerator J K) =
      finiteSpatialGenerator J K := by
  have hJtranspose :=
    transpose_eq_neg_of_orthogonal_and_square J horth hsquare
  rw [finiteSpatialGenerator, Matrix.transpose_mul,
    hskew, hJtranspose]
  simp [hcomm]

/--
The compatible skew generator factors as K = -JΩ with Ω = JK.
-/
theorem finiteSpatialGenerator_factorization
    (J K : RealOperator n)
    (hsquare : J * J = -1) :
    K = (-J) * finiteSpatialGenerator J K := by
  unfold finiteSpatialGenerator
  calc
    K = -((-1) * K) := by simp
    _ = -((J * J) * K) := by rw [← hsquare]
    _ = -(J * (J * K)) := by rw [mul_assoc]
    _ = (-J) * (J * K) := by simp

/--
The factor Ω in K = -JΩ is unique when J² = -I.
-/
theorem finiteSpatialGenerator_unique
    (J K Ω : RealOperator n)
    (hsquare : J * J = -1)
    (hfactor : K = (-J) * Ω) :
    Ω = finiteSpatialGenerator J K := by
  unfold finiteSpatialGenerator
  have hJneg : J * (-J) = 1 := by
    calc
      J * (-J) = -(J * J) := by simp
      _ = -(-1) := by rw [hsquare]
      _ = 1 := by norm_num
  have h : J * K = Ω := by
    calc
      J * K = J * ((-J) * Ω) := by rw [hfactor]
      _ = (J * (-J)) * Ω := by rw [mul_assoc]
      _ = Ω := by rw [hJneg]; simp
  exact h.symm

end CRPCRD
