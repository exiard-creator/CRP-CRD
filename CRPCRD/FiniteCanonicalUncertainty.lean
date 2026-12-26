import Mathlib

/-!
# Finite-dimensional obstruction to simultaneous sharpness

A finite-dimensional state cannot be a common eigenvector of two
linear observables when their commutator acts on that state as a
nonzero scalar. This is the state-level finite counterpart of the
no-simultaneous-sharpness consequence in Corollary 10.2.

This result does not assume a global canonical commutation relation
(which is independently obstructed in finite dimension).
-/

namespace CRPCRD

/-- If two finite-dimensional linear observables have a common
eigenvector, their commutator annihilates that vector. -/
theorem finiteCommonEigenvector_commutator_eq_zero
    {ι : Type*} [Fintype ι]
    (Q P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (ψ : ι → ℂ) (q p : ℂ)
    (hQ : Q ψ = q • ψ) (hP : P ψ = p • ψ) :
    (Q.comp P - P.comp Q) ψ = 0 := by
  change Q (P ψ) - P (Q ψ) = 0
  rw [hP, hQ, map_smul, map_smul, hQ, hP, smul_smul, smul_smul,
    mul_comm p q, sub_self]

/-- Finite-dimensional no-simultaneous-sharpness criterion: if the
commutator acts on a nonzero state as a nonzero scalar, the state
cannot be a common eigenvector of the two observables. -/
theorem finiteNoSimultaneousSharpness_of_commutator_scalar
    {ι : Type*} [Fintype ι]
    (Q P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (ψ : ι → ℂ) (q p c : ℂ)
    (hQ : Q ψ = q • ψ) (hP : P ψ = p • ψ)
    (hcomm : (Q.comp P - P.comp Q) ψ = c • ψ)
    (hc : c ≠ 0) (hψ : ψ ≠ 0) :
    False := by
  have hz := finiteCommonEigenvector_commutator_eq_zero Q P ψ q p hQ hP
  have hcz : c • ψ = 0 := hcomm.symm.trans hz
  rcases smul_eq_zero.mp hcz with hzero | hzero
  · exact hc hzero
  · exact hψ hzero

end CRPCRD
