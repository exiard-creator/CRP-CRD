import Mathlib
import CRPCRD.FiniteComplexPureKernel

/-!
# Reconstruction of a finite pure-state ray from its relation kernel

Finite-dimensional complex form of Proposition 9.4 in
"Omnidirectional Complementary Relational Dynamics".

The result states that equality of all pairwise Hermitian products
determines a nonzero vector up to one common unit-modulus phase.
-/

namespace CRPCRD.Omnidirectional

/-- Equality of all entries of two nonzero finite pure relation
kernels is equivalent to equality of their generating vectors up
to a common unit-modulus complex phase. -/
theorem finiteComplexPureKernel_pairwise_eq_iff_commonPhase
    {N : ℕ} (ψ φ : Fin N → ℂ) (k : Fin N)
    (hψ : ψ k ≠ 0) :
    (∀ i j, finiteComplexPureKernel ψ i j =
        finiteComplexPureKernel φ i j) ↔
      ∃ θ : ℂ, Complex.normSq θ = 1 ∧
        ∀ j, φ j = θ * ψ j := by
  constructor
  · intro hkernel
    have hdiag :
        star (ψ k) * ψ k =
          star (φ k) * φ k := by
      simpa [finiteComplexPureKernel] using hkernel k k
    have hnormC :
        (Complex.normSq (ψ k) : ℂ) =
          Complex.normSq (φ k) := by
      rw [Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self]
      exact hdiag
    have hnorm : Complex.normSq (ψ k) =
        Complex.normSq (φ k) := by
      exact_mod_cast hnormC
    have hnormpos : 0 < Complex.normSq (ψ k) :=
      (Complex.normSq_pos).2 hψ
    have hnormposφ : 0 < Complex.normSq (φ k) := by
      rw [← hnorm]
      exact hnormpos
    let θ : ℂ := φ k / ψ k
    have hθ : Complex.normSq θ = 1 := by
      dsimp [θ]
      rw [Complex.normSq_div, hnorm]
      exact div_self (ne_of_gt hnormposφ)
    have hφk : φ k = θ * ψ k := by
      dsimp [θ]
      field_simp [hψ]
    have hθC : (Complex.normSq θ : ℂ) = 1 := by
      exact_mod_cast hθ
    have hθunit : θ * star θ = 1 := by
      calc
        θ * star θ = (Complex.normSq θ : ℂ) := by
          rw [mul_comm]
          exact Complex.normSq_eq_conj_mul_self.symm
        _ = 1 := hθC
    have hconjψ : star (ψ k) ≠ 0 := by
      intro hzero
      have hback := congrArg star hzero
      apply hψ
      simpa using hback
    refine ⟨θ, hθ, ?_⟩
    intro j
    have hpair :
        star (ψ k) * ψ j =
          star (φ k) * φ j := by
      simpa [finiteComplexPureKernel] using hkernel k j
    have hcancel :
        star (ψ k) * ψ j =
          star (ψ k) * (star θ * φ j) := by
      calc
        star (ψ k) * ψ j =
            star (φ k) * φ j := hpair
        _ = star (θ * ψ k) * φ j := by rw [hφk]
        _ = star (ψ k) *
            (star θ * φ j) := by
              simp only [star_mul]
              ring
    have hrelative :
        ψ j = star θ * φ j :=
      (mul_left_cancel₀ hconjψ) hcancel
    calc
      φ j = 1 * φ j := by simp
      _ = (θ * star θ) * φ j := by rw [hθunit]
      _ = θ * (star θ * φ j) := by ring
      _ = θ * ψ j := by rw [← hrelative]
  · rintro ⟨θ, hθ, hφ⟩ i j
    change star (ψ i) * ψ j = star (φ i) * φ j
    rw [hφ i, hφ j]
    exact (finiteComplexPureKernel_commonPhase_invariant
      ψ θ hθ i j).symm

/-- The diagonal of a pure relation kernel is the squared magnitude
of the corresponding component. -/
theorem finiteComplexPureKernel_diagonal_eq_normSq
    {N : ℕ} (ψ : Fin N → ℂ) (i : Fin N) :
    finiteComplexPureKernel ψ i i = Complex.normSq (ψ i) := by
  unfold finiteComplexPureKernel
  exact (Complex.normSq_eq_conj_mul_self).symm

/-- Equality of pure relation kernels preserves every component
magnitude, including zero components. -/
theorem finiteComplexPureKernel_pairwise_eq_diagonal
    {N : ℕ} (ψ φ : Fin N → ℂ)
    (hkernel : ∀ i j,
      finiteComplexPureKernel ψ i j =
        finiteComplexPureKernel φ i j)
    (i : Fin N) :
    Complex.normSq (ψ i) = Complex.normSq (φ i) := by
  have h := hkernel i i
  rw [finiteComplexPureKernel_diagonal_eq_normSq,
    finiteComplexPureKernel_diagonal_eq_normSq] at h
  exact_mod_cast h


/-- Equal pure relation kernels have exactly the same component
support: a component vanishes in one vector iff it vanishes in the
other. -/
theorem finiteComplexPureKernel_pairwise_eq_support
    {N : ℕ} (ψ φ : Fin N → ℂ)
    (hkernel : ∀ i j,
      finiteComplexPureKernel ψ i j =
        finiteComplexPureKernel φ i j)
    (i : Fin N) :
    ψ i = 0 ↔ φ i = 0 := by
  have hnorm :=
    finiteComplexPureKernel_pairwise_eq_diagonal ψ φ hkernel i
  constructor
  · intro hψzero
    have hφnorm : Complex.normSq (φ i) = 0 := by
      simpa [hψzero] using hnorm.symm
    exact Complex.normSq_eq_zero.mp hφnorm
  · intro hφzero
    have hψnorm : Complex.normSq (ψ i) = 0 := by
      simpa [hφzero] using hnorm
    exact Complex.normSq_eq_zero.mp hψnorm

/-- Equality of pure relation kernels preserves the total finite
population, namely the sum of all component squared magnitudes. -/
theorem finiteComplexPureKernel_pairwise_eq_totalPopulation
    {N : ℕ} (ψ φ : Fin N → ℂ)
    (hkernel : ∀ i j,
      finiteComplexPureKernel ψ i j =
        finiteComplexPureKernel φ i j) :
    (∑ i, Complex.normSq (ψ i)) =
      ∑ i, Complex.normSq (φ i) := by
  apply Finset.sum_congr rfl
  intro i hi
  exact finiteComplexPureKernel_pairwise_eq_diagonal
    ψ φ hkernel i


end CRPCRD.Omnidirectional
