import Mathlib
import CRPCRD.FiniteContinuity

/-!
# Finite Hermitian-coupling quantum edge current

A finite graph specialization of the covariant-current structure in
Proposition 22.18 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

For a complex amplitude at each vertex and a Hermitian coupling
matrix, the imaginary part of the amplitude-weighted edge coupling
defines an antisymmetric real current. Its total graph divergence
therefore vanishes. This captures the finite algebraic cancellation
behind current conservation, but does not derive the continuum
Schrödinger continuity equation or the covariant differential current.
-/

namespace CRPCRD

/-- Real edge current induced by a finite complex amplitude and
Hermitian pair coupling. -/
def finiteHermitianEdgeCurrent {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (i j : Fin n) : ℝ :=
  2 * (Complex.conj (ψ i) * H i j * ψ j).im

/-- Hermitian pair couplings induce an antisymmetric edge current. -/
theorem finiteHermitianEdgeCurrent_antisymmetric
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = Complex.conj (H i j))
    (i j : Fin n) :
    finiteHermitianEdgeCurrent H ψ j i =
      -finiteHermitianEdgeCurrent H ψ i j := by
  have hterm :
      Complex.conj (ψ j) * H j i * ψ i =
        Complex.conj (Complex.conj (ψ i) * H i j * ψ j) := by
    simp [hH i j, mul_assoc, mul_comm, mul_left_comm]
  simp [finiteHermitianEdgeCurrent, hterm]

/-- Divergence of the finite Hermitian-coupling edge current. -/
def finiteHermitianCurrentDivergence {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) : ℝ :=
  ∑ j, finiteHermitianEdgeCurrent H ψ i j

/-- The total divergence of the Hermitian-coupling current vanishes. -/
theorem finiteHermitianCurrent_total_divergence_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = Complex.conj (H i j)) :
    ∑ i, finiteHermitianCurrentDivergence H ψ i = 0 := by
  exact finiteDivergence_total_zero
    (finiteHermitianEdgeCurrent H ψ)
    (finiteHermitianEdgeCurrent_antisymmetric H ψ hH)

/-- The net current through the boundary of the complete finite
vertex set is zero. -/
theorem finiteHermitianCurrent_net_flux_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = Complex.conj (H i j)) :
    ∑ i, ∑ j, finiteHermitianEdgeCurrent H ψ i j = 0 := by
  exact finiteHermitianCurrent_total_divergence_zero H ψ hH

end CRPCRD
