import Mathlib
import CRPCRD.FiniteHermitianCurrent

/-!
# Finite discrete component of Theorem 24.1

This module packages only the finite-dimensional continuity conclusion
corresponding to clause (d) of the paper's conditional theorem.
The finite model uses a Hermitian coupling matrix as its self-adjoint
generator. It does not identify this finite model with the paper's
smooth covariant field, and it does not claim the other conclusions
of Theorem 24.1.
-/

namespace CRPCRD

/-- Finite conditional package for the continuity part of Theorem 24.1.

For a finite complex amplitude evolved by a Hermitian coupling matrix,
the induced edge current is antisymmetric, satisfies the local discrete
continuity equation, has zero total divergence, and gives the exact
regional boundary-flux balance. This is the finite graph Schrödinger
specialization only; it is not the continuum covariant-current theorem. -/
theorem finiteTheorem24_1_continuity_package
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    (∀ i, finiteQuantumDensityDerivative H ψ i +
        finiteHermitianCurrentDivergence H ψ i = 0) ∧
    (∀ i j,
      finiteHermitianEdgeCurrent H ψ j i =
        -finiteHermitianEdgeCurrent H ψ i j) ∧
    (∑ i, finiteHermitianCurrentDivergence H ψ i = 0) ∧
    (∀ S : Finset (Fin n),
      (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) =
        -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact finiteQuantumContinuityEquation H ψ i
  · intro i j
    exact finiteHermitianEdgeCurrent_antisymmetric H ψ hH i j
  · exact finiteHermitianCurrent_total_divergence_zero H ψ hH
  · intro S
    exact finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH S

end CRPCRD
