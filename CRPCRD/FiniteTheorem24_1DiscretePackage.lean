import Mathlib
import CRPCRD.FiniteHermitianCurrent
import CRPCRD.PairExchange
import CRPCRD.FiniteGaugeCovariantDerivative
import CRPCRD.CrossProduct
import CRPCRD.GeneralHodgeDegree
import CRPCRD.FiniteWinding
import CRPCRD.FiniteTheorem24_1DiscreteShear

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

/-- Finite-coordinate package for conclusion (b) of Theorem 24.1.

The oriented quarter-turn on the real pair plane squares to minus the
identity, preserves the positive pair norm, has determinant one, and
agrees with multiplication by the imaginary unit under the pair-to-complex
identification. This is the exact two-dimensional coordinate model; it
does not derive the orientation or exchange postulates from a static pair.
-/
theorem finiteTheorem24_1_complex_structure_package
    (x : RealPair) :
    pairExchange (pairExchange x) = -x ∧
    pairNormSq (pairExchange x) = pairNormSq x ∧
    pairJMatrix 0 0 * pairJMatrix 1 1 -
      pairJMatrix 0 1 * pairJMatrix 1 0 = 1 ∧
    pairToComplex (pairExchange x) =
      Complex.I * pairToComplex x := by
  exact ⟨pairExchange_square x, pairExchange_normSq x,
    pairJMatrix_det, pairExchange_complexCorrespondence x⟩


/-- Finite discrete package for conclusion (c) of Theorem 24.1.

On a finite vertex set, a vertex-dependent phase transforms the
link-covariant difference by the phase at its target. The oriented
real/imaginary wedge of two such differences is invariant. No additional
hypothesis is imposed: the unit-modulus identity follows from the
definition of the exponential phase. -/
theorem finiteTheorem24_1_gauge_covariance_package
    {V : Type*} [Fintype V]
    (A : V → V → ℝ) (ψ φ : V → ℂ) (θ : V → ℝ) :
    (∀ x y,
      finiteCovariantDifference (finiteLinkGaugeTransform A θ)
        (finiteComplexGaugeTransform ψ θ) x y =
      finiteUnitPhase (θ y) * finiteCovariantDifference A ψ x y) ∧
    (∀ x y,
      finiteComplexPairWedge
        (finiteCovariantDifference (finiteLinkGaugeTransform A θ)
          (finiteComplexGaugeTransform ψ θ) x y)
        (finiteCovariantDifference (finiteLinkGaugeTransform A θ)
          (finiteComplexGaugeTransform φ θ) x y) =
      finiteComplexPairWedge
        (finiteCovariantDifference A ψ x y)
        (finiteCovariantDifference A φ x y)) := by
  constructor
  · intro x y
    exact finiteCovariantDifference_gauge_covariant A ψ θ x y
  · intro x y
    rw [finiteCovariantDifference_gauge_covariant,
      finiteCovariantDifference_gauge_covariant]
    apply finiteComplexPairWedge_mul_unit
    have hnorm : ‖finiteUnitPhase (θ y)‖ = 1 := by
      simp [finiteUnitPhase, Complex.norm_exp]
    have hnormSq : Complex.normSq (finiteUnitPhase (θ y)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    simpa [pow_two] using hnormSq


/-- Finite-coordinate package for conclusion (a) of Theorem 24.1.

For the nonzero complementary pair (a, -a), the balance readout given
by addition is zero although the pair itself is nonzero. The sole
mathematical premise is a ≠ 0, matching the paper's nonzero-pair
assumption; no further premise is introduced.
-/
theorem finiteTheorem24_1_balance_readout_package
    (a : ℝ) (ha : a ≠ 0) :
    (a, -a) ≠ (0, 0) ∧ a + (-a) = 0 := by
  constructor
  · intro h
    have hfirst : a = 0 := by
      exact congrArg Prod.fst h
    exact ha hfirst
  · ring


/-- Finite-coordinate package for conclusion (h) of Theorem 24.1.

For vectors in the paper's three-dimensional coordinate model, the
generated cross-product direction vanishes exactly when the first
input is zero or the second is parallel to it. Under the explicitly
stated nonzero/independence conditions it is nonzero, and the two
iterated cross products remain in the span of the original inputs.
These are algebraic hypotheses on the chosen finite vectors, not
additional dynamical or physical postulates.
-/
theorem finiteTheorem24_1_cross_product_closure_package
    (a b : CRPCRD.SpatialClosure.Vec3) :
    (CRPCRD.SpatialClosure.cross3 a b = 0 ↔
      a = 0 ∨ ∃ r : ℝ, b = r • a) ∧
    (a ≠ 0 →
      ((¬ ∃ r : ℝ, b = r • a) →
        CRPCRD.SpatialClosure.cross3 a b ≠ 0 ∧
        CRPCRD.SpatialClosure.cross3 a
          (CRPCRD.SpatialClosure.cross3 a b) ∈
            Submodule.span ℝ ({a, b} : Set CRPCRD.SpatialClosure.Vec3) ∧
        CRPCRD.SpatialClosure.cross3 b
          (CRPCRD.SpatialClosure.cross3 a b) ∈
            Submodule.span ℝ ({a, b} : Set CRPCRD.SpatialClosure.Vec3))) := by
  constructor
  · exact CRPCRD.SpatialClosure.cross3_eq_zero_iff_parallel a b
  · intro ha hnot
    exact ⟨
      CRPCRD.SpatialClosure.cross3_ne_zero_of_independent_pair a b ha hnot,
      CRPCRD.SpatialClosure.cross3_left_mem_span a b,
      CRPCRD.SpatialClosure.cross3_right_mem_span a b⟩


/-- Finite degree-bookkeeping package for conclusion (e) of Theorem 24.1.

For the finite Hodge-degree model, a two-form complement has one-form
degree exactly in dimension three. This is the degree-matching
consequence only; it does not formalize the full SO(n)-natural
primitive-free return-map classification or derive the minimality
postulate. -/
theorem finiteTheorem24_1_same_type_degree_package
    (n : ℕ) (hn : 2 ≤ n) :
    CRPCRD.SpatialClosure.generalHodgeComplementDegree n 2 = 1 ↔
      n = 3 := by
  exact CRPCRD.SpatialClosure.generalHodge_two_form_output_one_iff_three
    n hn

/-- Finite degree-exclusion package for conclusion (g) of Theorem 24.1.

In dimension seven the Hodge complement of a two-form has degree five,
not the one-form degree required for same-type return. This excludes
the seven-dimensional branch only within the Hodge-only minimal-degree
model; it does not formalize the exceptional G2 multiplication data
or prove a general classification of seven-dimensional cross products. -/
theorem finiteTheorem24_1_seven_dimensional_hodge_exclusion_package :
    CRPCRD.SpatialClosure.generalHodgeComplementDegree 7 2 = 5 ∧
      CRPCRD.SpatialClosure.generalHodgeComplementDegree 7 2 ≠ 1 := by
  exact CRPCRD.SpatialClosure.generalHodge_two_form_seven_dimensional

/-- Finite lifted-phase analogue for conclusion (i) of Theorem 24.1.

For a finite sampled real phase lift, an endpoint-preserving perturbation
preserves the integer winding label. The endpoint condition is explicit:
this is not the continuous homotopy-invariance theorem for a
circle-valued field on a spatial loop, nor does it identify nodal
defect-line directions. -/
theorem finiteTheorem24_1_finite_winding_package
    (θ δ : ℕ → ℝ) (n : ℕ) (m : ℤ)
    (hperiodic : δ n = δ 0) :
    CRPCRD.HasFinitePhaseWinding (fun i => θ i + δ i) n m ↔
      CRPCRD.HasFinitePhaseWinding θ n m := by
  exact CRPCRD.finitePhaseWinding_iff_after_periodic_perturbation
    θ δ n m hperiodic


/-- Finite periodic-grid package for conclusion (f) of Theorem 24.1.
The exact endpoint-average product rule yields a density/phase shear
term plus a density-weighted vorticity term. The latter is staggered
by edge averages, as required on this finite grid; it is not asserted
to be the continuum pointwise product rho times curl(v). -/
theorem finiteTheorem24_1_curl_shear_package
    (rho : CRPCRD.FiniteShearGrid → ℝ)
    (v : CRPCRD.FiniteShearVector)
    (m hbar : ℝ) (hm : m ≠ 0) (hhbar : hbar ≠ 0) :
    CRPCRD.finiteShearCurl
        (CRPCRD.finiteTheorem24_1DiscreteCurrent rho v m) =
      CRPCRD.finiteShearScale (2 * hbar / m)
        (CRPCRD.finiteTheorem24_1DiscreteShear rho v hbar) +
      CRPCRD.finiteTheorem24_1DiscreteWeightedVorticity rho v m := by
  exact CRPCRD.finiteTheorem24_1_discrete_current_curl_shear
    rho v m hbar hm hhbar


/-- The same finite shear identity with the phase-flow input written
explicitly as the discrete covariant phase gradient dS/hbar - A. -/
theorem finiteTheorem24_1_curl_shear_from_phase_connection_package
    (rho S : CRPCRD.FiniteShearGrid → ℝ)
    (A : CRPCRD.FiniteShearVector)
    (m hbar : ℝ) (hm : m ≠ 0) (hhbar : hbar ≠ 0) :
    CRPCRD.finiteShearCurl
        (CRPCRD.finiteTheorem24_1DiscreteCurrent rho
          (CRPCRD.finiteTheorem24_1DiscretePhaseFlow S A hbar) m) =
      CRPCRD.finiteShearScale (2 * hbar / m)
        (CRPCRD.finiteTheorem24_1DiscreteShear rho
          (CRPCRD.finiteTheorem24_1DiscretePhaseFlow S A hbar) hbar) +
      CRPCRD.finiteTheorem24_1DiscreteWeightedVorticity rho
        (CRPCRD.finiteTheorem24_1DiscretePhaseFlow S A hbar) m := by
  exact CRPCRD.finiteTheorem24_1_discrete_current_curl_shear
    rho (CRPCRD.finiteTheorem24_1DiscretePhaseFlow S A hbar)
    m hbar hm hhbar

end CRPCRD
