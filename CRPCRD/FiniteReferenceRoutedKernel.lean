import Mathlib
import CRPCRD.FiniteComplexGramKernel

/-!
# Finite reference-routed positive kernels

A finite specialization of Theorem 8.5 and Proposition 8.3 in
"Omnidirectional Complementary Relational Dynamics".

Each directional feature vector is multiplied by its chosen
unit-modulus transport factor into one common reference fiber.
The resulting two-point kernel is a Gram kernel, hence Hermitian
and positive even when the transport phases depend on the endpoint.
Changing the chosen paths changes the kernel by endpoint holonomy
factors, preserving positivity.
-/

namespace CRPCRD.Omnidirectional

/-- Feature values after transporting each endpoint to a common
reference fiber using its selected path phase. -/
def finiteReferenceRoutedFeatures {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ) :
    Fin N → Fin M → ℂ :=
  fun i k => τ i * φ i k

/-- The relation kernel obtained from the reference-routed features. -/
def finiteReferenceRoutedKernel {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ) :
    Fin N → Fin N → ℂ :=
  finiteComplexGramKernel (finiteReferenceRoutedFeatures φ τ)

/-- Coherent reference routing preserves Hermiticity. -/
theorem finiteReferenceRoutedKernel_hermitian {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ) (i j : Fin N) :
    finiteReferenceRoutedKernel φ τ j i =
      Complex.conj (finiteReferenceRoutedKernel φ τ i j) :=
  finiteComplexGramKernel_hermitian (finiteReferenceRoutedFeatures φ τ) i j

/-- Coherent reference routing preserves positive semidefiniteness,
without requiring the transport phase to be independent of direction. -/
theorem finiteReferenceRoutedKernel_positive {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteReferenceRoutedKernel φ τ) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteReferenceRoutedKernel φ τ) c).im = 0 :=
  finiteComplexGramKernel_positive
    (finiteReferenceRoutedFeatures φ τ) c

/-- The path-change law: changing the route to each endpoint by a
complex endpoint factor ρᵢ multiplies the two-point kernel by the
conjugate factor at its first endpoint and the factor at its second
endpoint. The unit-modulus condition is needed for the invariance
corollaries below, not for this algebraic covariance identity. -/
theorem finiteReferenceRoutedKernel_path_change {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ ρ : Fin N → ℂ)
    (i j : Fin N) :
    finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i j =
      Complex.conj (ρ i) *
        finiteReferenceRoutedKernel φ τ i j * ρ j := by
  change
    (∑ k, Complex.conj ((ρ i * τ i) * φ i k) *
      ((ρ j * τ j) * φ j k)) =
      Complex.conj (ρ i) *
        (∑ k, Complex.conj (τ i * φ i k) *
          (τ j * φ j k)) * ρ j
  calc
    (∑ k, Complex.conj ((ρ i * τ i) * φ i k) *
        ((ρ j * τ j) * φ j k)) =
      ∑ k, (Complex.conj (ρ i) *
        (Complex.conj (τ i * φ i k) * (τ j * φ j k))) * ρ j := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Complex.conj_mul]
          ring
    _ = (∑ k, Complex.conj (ρ i) *
        (Complex.conj (τ i * φ i k) * (τ j * φ j k))) * ρ j := by
          rw [Finset.sum_mul]
    _ = (Complex.conj (ρ i) *
        (∑ k, Complex.conj (τ i * φ i k) *
          (τ j * φ j k))) * ρ j := by
          rw [Finset.mul_sum]

/-- A unit-modulus route change leaves the diagonal population
unchanged. -/
theorem finiteReferenceRoutedKernel_diagonal_path_invariant
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (hρ : ∀ i, Complex.normSq (ρ i) = 1)
    (i : Fin N) :
    finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
      finiteReferenceRoutedKernel φ τ i i := by
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i i]
  have hunit : Complex.conj (ρ i) * ρ i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hρ]
    norm_num
  calc
    Complex.conj (ρ i) *
        finiteReferenceRoutedKernel φ τ i i * ρ i =
      (Complex.conj (ρ i) * ρ i) *
        finiteReferenceRoutedKernel φ τ i i := by
          ring
    _ = finiteReferenceRoutedKernel φ τ i i := by
          rw [hunit]
          ring


/-- Package a reference-routed finite kernel with its Hermitian and
positive-semidefinite proofs. -/
def finiteReferenceRoutedPositiveKernel {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ) :
    FiniteComplexPositiveKernel N :=
  finiteComplexGramPositiveKernel (finiteReferenceRoutedFeatures φ τ)

/-- Nonnegative quadrature weights preserve positivity after
coherent reference routing. This combines the reference-fiber Gram
construction with the finite weighted-sampling result for Proposition
4.3. -/
theorem finiteWeightedReferenceRoutedKernel_positive {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel
          (finiteReferenceRoutedPositiveKernel φ τ).kernel w) c).re ∧
      (finiteComplexKernelQuadratic
        (finiteWeightedSampleKernel
          (finiteReferenceRoutedPositiveKernel φ τ).kernel w) c).im = 0 :=
  finiteWeightedSampleKernel_positive
    (finiteReferenceRoutedPositiveKernel φ τ) w c


/-- The detector coefficient vector transforms contragrediently to
the endpoint transport phases. The resulting sesquilinear readout is
gauge invariant under independent unit-modulus path changes. -/
theorem finiteReferenceRoutedKernel_readout_gauge_invariant {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ ρ : Fin N → ℂ)
    (hρ : ∀ i, Complex.normSq (ρ i) = 1)
    (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
      (finiteReferenceRoutedKernel φ (fun a => ρ a * τ a))
      (fun i => Complex.conj (ρ i) * c i) =
    finiteComplexKernelQuadratic (finiteReferenceRoutedKernel φ τ) c := by
  classical
  unfold finiteComplexKernelQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i j]
  simp only [Complex.conj_mul, Complex.conj_conj]
  have hiunit : ρ i * Complex.conj (ρ i) = 1 := by
    rw [Complex.mul_conj, hρ i]
    norm_num
  have hjunit : ρ j * Complex.conj (ρ j) = 1 := by
    rw [Complex.mul_conj, hρ j]
    norm_num
  calc
    (ρ i * Complex.conj (c i)) *
        (Complex.conj (ρ i) *
          finiteReferenceRoutedKernel φ τ i j * ρ j) *
        (Complex.conj (ρ j) * c j) =
      (ρ i * Complex.conj (ρ i)) *
        (ρ j * Complex.conj (ρ j)) *
        (Complex.conj (c i) *
          finiteReferenceRoutedKernel φ τ i j * c j) := by
            ring
    _ = Complex.conj (c i) *
        finiteReferenceRoutedKernel φ τ i j * c j := by
          rw [hiunit, hjunit]
          ring


/-- After nonnegative sampling, a coherently routed kernel is still
a Gram kernel. Its feature vector includes both the route transport
and the square-root quadrature weight. -/
theorem finiteWeightedReferenceRoutedKernel_eq_gram {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (w : FiniteNonnegativeWeights N) :
    finiteWeightedSampleKernel
      (finiteReferenceRoutedKernel φ τ) w =
    finiteComplexGramKernel
      (fun i k => (Real.sqrt (w.value i) : ℂ) * τ i * φ i k) := by
  simpa [finiteReferenceRoutedKernel, finiteReferenceRoutedFeatures,
    mul_assoc] using
    (finiteWeightedSampleGramKernel_eq_gram
      (finiteReferenceRoutedFeatures φ τ) w)

/-- The endpoint path-change law remains valid after weighted
sampling; the real quadrature factors are unaffected by gauge
transport. -/
theorem finiteWeightedReferenceRoutedKernel_path_change
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N)
    (i j : Fin N) :
    finiteWeightedSampleKernel
      (finiteReferenceRoutedKernel φ (fun a => ρ a * τ a)) w i j =
      Complex.conj (ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j * ρ j := by
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i j]
  simp only [finiteWeightedSampleKernel]
  ring

/-- The weighted coherent readout is gauge invariant when detector
coefficients are transformed contragrediently with the endpoint
transport factors. -/
theorem finiteWeightedReferenceRoutedKernel_readout_gauge_invariant
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N)
    (hρ : ∀ i, Complex.normSq (ρ i) = 1)
    (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
      (finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ (fun a => ρ a * τ a)) w)
      (fun i => Complex.conj (ρ i) * c i) =
    finiteComplexKernelQuadratic
      (finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ τ) w) c := by
  classical
  unfold finiteComplexKernelQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteWeightedReferenceRoutedKernel_path_change
    φ τ ρ w i j]
  simp only [Complex.conj_mul, Complex.conj_conj]
  have hiunit : ρ i * Complex.conj (ρ i) = 1 := by
    rw [Complex.mul_conj, hρ i]
    norm_num
  have hjunit : ρ j * Complex.conj (ρ j) = 1 := by
    rw [Complex.mul_conj, hρ j]
    norm_num
  calc
    (ρ i * Complex.conj (c i)) *
        (Complex.conj (ρ i) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i j * ρ j) *
        (Complex.conj (ρ j) * c j) =
      (ρ i * Complex.conj (ρ i)) *
        (ρ j * Complex.conj (ρ j)) *
        (Complex.conj (c i) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i j * c j) := by
              ring
    _ = Complex.conj (c i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j * c j := by
            rw [hiunit, hjunit]
            ring


/-- A finite endpoint gauge transformation of a complex field. -/
def finiteGaugeTransformField {N : ℕ}
    (g ψ : Fin N → ℂ) : Fin N → ℂ :=
  fun i => g i * ψ i

/-- Gauge-covariant transformation of an oriented edge transport
factor. The first endpoint contributes the inverse phase and the
second endpoint contributes the phase. -/
def finiteGaugeTransformTransport {N : ℕ}
    (g : Fin N → ℂ) (T : Fin N → Fin N → ℂ) :
    Fin N → Fin N → ℂ :=
  fun i j => Complex.conj (g i) * T i j * g j

/-- Two-point relational amplitude after transport along a declared
oriented edge. -/
def finiteTransportedRelationalAmplitude {N : ℕ}
    (ψ : Fin N → ℂ) (T : Fin N → Fin N → ℂ) :
    Fin N → Fin N → ℂ :=
  fun i j => ψ i * Complex.conj (ψ j) * T i j

/-- Finite edge-level gauge invariance: transforming the endpoint
fields and the connection transport together leaves the transported
two-point relation exactly unchanged. -/
theorem finiteTransportedRelationalAmplitude_gauge_invariant
    {N : ℕ} (g ψ : Fin N → ℂ)
    (T : Fin N → Fin N → ℂ)
    (hunit : ∀ i, Complex.normSq (g i) = 1)
    (i j : Fin N) :
    finiteTransportedRelationalAmplitude
      (finiteGaugeTransformField g ψ)
      (finiteGaugeTransformTransport g T) i j =
    finiteTransportedRelationalAmplitude ψ T i j := by
  unfold finiteTransportedRelationalAmplitude
    finiteGaugeTransformField finiteGaugeTransformTransport
  have hi : g i * Complex.conj (g i) = 1 := by
    rw [Complex.mul_conj, hunit i]
    norm_num
  have hj : Complex.conj (g j) * g j = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hunit j]
    norm_num
  calc
    (g i * ψ i) * Complex.conj (g j * ψ j) *
        (Complex.conj (g i) * T i j * g j) =
      (g i * Complex.conj (g i)) *
        (Complex.conj (g j) * g j) *
        (ψ i * Complex.conj (ψ j) * T i j) := by
          simp only [Complex.conj_mul]
          ring
    _ = ψ i * Complex.conj (ψ j) * T i j := by
      rw [hi, hj]
      ring

end CRPCRD.Omnidirectional
