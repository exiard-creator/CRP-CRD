import Mathlib

/-!
# General symmetric implicit connection damping

This file isolates a finite-step consequence of the positive-definite
connection matrix in Theorem 11.1 of
"Omnidirectional Complementary Relational Dynamics".

The result is stated on a real inner-product space and does not assume
that the self-adjoint positive operator is diagonal or that its matrix
has a small absolute row sum. It proves an energy identity for one
implicit-Euler resolvent step. It does not construct the resolvent,
prove the continuous trace-class ODE, or establish the full coupled
kernel–connection well-posedness theorem.
-/

namespace CRPCRD.Omnidirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact energy identity for one implicit-Euler step
x = y + τ K y, where K is self-adjoint. -/
theorem symmetricImplicitConnection_energy_identity
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (τ : ℝ) (y : E) :
    @inner ℝ E _ (K (y + τ • K y)) (y + τ • K y) =
      @inner ℝ E _ (K y) y
        + (2 * τ) * @inner ℝ E _ (K y) (K y)
        + τ ^ 2 * @inner ℝ E _ (K (K y)) (K y) := by
  have hmap : K (y + τ • K y) = K y + τ • K (K y) := by
    simp
  rw [hmap]
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hcross : @inner ℝ E _ (K (K y)) y =
      @inner ℝ E _ (K y) (K y) := by
    rw [hK (K y) y]
  rw [hcross]
  ring

/-- For a positive-semidefinite self-adjoint connection operator,
the implicit-Euler resolvent step cannot decrease its K-energy. -/
theorem symmetricImplicitConnection_energy_le
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (y : E) :
    @inner ℝ E _ (K y) y ≤
      @inner ℝ E _ (K (y + τ • K y)) (y + τ • K y) := by
  rw [symmetricImplicitConnection_energy_identity K hK τ y]
  have hnorm : 0 ≤ @inner ℝ E _ (K y) (K y) :=
    inner_self_nonneg
  have hlast : 0 ≤ @inner ℝ E _ (K (K y)) (K y) :=
    hpos (K y)
  have hmiddle : 0 ≤ (2 * τ) * @inner ℝ E _ (K y) (K y) :=
    mul_nonneg (mul_nonneg (by norm_num) hτ) hnorm
  have htail : 0 ≤ τ ^ 2 * @inner ℝ E _ (K (K y)) (K y) :=
    mul_nonneg (sq_nonneg τ) hlast
  linarith


/-- The same implicit-Euler step is contractive in the ambient
Hilbert norm: the squared norm of the old state is the squared norm
of the new state plus nonnegative damping terms. -/
theorem symmetricImplicitConnection_inner_norm_identity
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (τ : ℝ) (y : E) :
    @inner ℝ E _ (y + τ • K y) (y + τ • K y) =
      @inner ℝ E _ y y
        + (2 * τ) * @inner ℝ E _ (K y) y
        + τ ^ 2 * @inner ℝ E _ (K y) (K y) := by
  simp [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  rw [hK y y]
  ring

/-- A positive-semidefinite self-adjoint operator makes its
implicit-Euler resolvent step nonexpansive in the Hilbert norm. -/
theorem symmetricImplicitConnection_inner_norm_le
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (y : E) :
    @inner ℝ E _ y y ≤
      @inner ℝ E _ (y + τ • K y) (y + τ • K y) := by
  rw [symmetricImplicitConnection_inner_norm_identity K hK τ y]
  have hmiddle : 0 ≤ (2 * τ) * @inner ℝ E _ (K y) y :=
    mul_nonneg (mul_nonneg (by norm_num) hτ) (hpos y)
  have htail : 0 ≤ τ ^ 2 * @inner ℝ E _ (K y) (K y) :=
    mul_nonneg (sq_nonneg τ) inner_self_nonneg
  linarith

end CRPCRD.Omnidirectional
