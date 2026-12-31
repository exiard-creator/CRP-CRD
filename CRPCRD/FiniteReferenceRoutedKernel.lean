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

noncomputable section

private theorem routedStarMul_eq_normSq (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem routedMulStar_eq_normSq (z : ℂ) :
    z * star z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact routedStarMul_eq_normSq z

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
      star (finiteReferenceRoutedKernel φ τ i j) :=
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
      star (ρ i) *
        finiteReferenceRoutedKernel φ τ i j * ρ j := by
  change
    (∑ k, star ((ρ i * τ i) * φ i k) *
      ((ρ j * τ j) * φ j k)) =
      star (ρ i) *
        (∑ k, star (τ i * φ i k) *
          (τ j * φ j k)) * ρ j
  calc
    (∑ k, star ((ρ i * τ i) * φ i k) *
        ((ρ j * τ j) * φ j k)) =
      ∑ k, (star (ρ i) *
        (star (τ i * φ i k) * (τ j * φ j k))) * ρ j := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [star_mul]
          ring
    _ = (∑ k, star (ρ i) *
        (star (τ i * φ i k) * (τ j * φ j k))) * ρ j := by
          rw [Finset.sum_mul]
    _ = (star (ρ i) *
        (∑ k, star (τ i * φ i k) *
          (τ j * φ j k))) * ρ j := by
          rw [Finset.mul_sum]

/-- Two successive endpoint route changes compose to the single
route change given by the pointwise product of their factors. This is
the finite gauge-action composition law for the reference-routed
kernel; no unit-modulus assumption is needed.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
feature values, an initial route factor, and two arbitrary complex
endpoint gauge factors. -/
theorem finiteReferenceRoutedKernel_path_change_comp {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ ρ σ : Fin N → ℂ)
    (i j : Fin N) :
    finiteReferenceRoutedKernel φ
        (fun a => σ a * (ρ a * τ a)) i j =
      star (σ i * ρ i) *
        finiteReferenceRoutedKernel φ τ i j * (σ j * ρ j) := by
  calc
    finiteReferenceRoutedKernel φ
        (fun a => σ a * (ρ a * τ a)) i j =
      star (σ i) *
        finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i j *
          σ j := by
            exact finiteReferenceRoutedKernel_path_change
              φ (fun a => ρ a * τ a) σ i j
    _ = star (σ i) *
        (star (ρ i) * finiteReferenceRoutedKernel φ τ i j * ρ j) *
          σ j := by
            rw [finiteReferenceRoutedKernel_path_change φ τ ρ i j]
    _ = star (σ i * ρ i) *
        finiteReferenceRoutedKernel φ τ i j * (σ j * ρ j) := by
            simp only [star_mul]
            ring

/-- A unit-modulus route change leaves the diagonal population
unchanged. -/
theorem finiteReferenceRoutedKernel_diagonal_path_invariant
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (hρ : ∀ i, Complex.normSq (ρ i) = 1)
    (i : Fin N) :
    finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
      finiteReferenceRoutedKernel φ τ i i := by
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i i]
  have hunit : star (ρ i) * ρ i = 1 := by
    calc
      star (ρ i) * ρ i = (Complex.normSq (ρ i) : ℂ) :=
        routedStarMul_eq_normSq (ρ i)
      _ = 1 := by exact_mod_cast hρ i
  calc
    star (ρ i) *
        finiteReferenceRoutedKernel φ τ i i * ρ i =
      (star (ρ i) * ρ i) *
        finiteReferenceRoutedKernel φ τ i i := by
          ring
    _ = finiteReferenceRoutedKernel φ τ i i := by
          rw [hunit]
          ring


/-- The diagonal population of a reference-routed Gram kernel
scales by the squared magnitude of the endpoint route factor. Unlike
the unit-phase invariance statement, this identity allows arbitrary
complex route factors and quantifies exactly how non-unit transport
changes the local population.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and one endpoint. No normalization or
unit-modulus condition is imposed on the route factor. -/
theorem finiteReferenceRoutedKernel_diagonal_scale {N M : ℕ}
    (φ : Fin N → Fin M → ℂ) (τ ρ : Fin N → ℂ)
    (i : Fin N) :
    finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
      (Complex.normSq (ρ i) : ℂ) *
        finiteReferenceRoutedKernel φ τ i i := by
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i i]
  calc
    star (ρ i) * finiteReferenceRoutedKernel φ τ i i * ρ i =
        (star (ρ i) * ρ i) *
          finiteReferenceRoutedKernel φ τ i i := by ring
    _ = (Complex.normSq (ρ i) : ℂ) *
          finiteReferenceRoutedKernel φ τ i i := by
            rw [routedStarMul_eq_normSq]


/-- For a reference-routed Gram kernel with nonzero diagonal
population at every endpoint, invariance of every diagonal population
under a route rescaling is equivalent to unit squared magnitude of
every endpoint rescaling factor.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and nonzero original diagonal kernel
entries at all endpoints. -/
theorem finiteReferenceRoutedKernel_diagonal_path_invariant_iff_unit
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ)
    (hdiag : ∀ i,
      finiteReferenceRoutedKernel φ τ i i ≠ 0) :
    (∀ i,
      finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
        finiteReferenceRoutedKernel φ τ i i) ↔
    (∀ i, Complex.normSq (ρ i) = 1) := by
  constructor
  · intro hinv i
    have hscale :=
      finiteReferenceRoutedKernel_diagonal_scale φ τ ρ i
    rw [hinv i] at hscale
    have hfactor :
        ((Complex.normSq (ρ i) : ℂ) - 1) *
          finiteReferenceRoutedKernel φ τ i i = 0 := by
      calc
        ((Complex.normSq (ρ i) : ℂ) - 1) *
            finiteReferenceRoutedKernel φ τ i i =
          (Complex.normSq (ρ i) : ℂ) *
              finiteReferenceRoutedKernel φ τ i i -
            finiteReferenceRoutedKernel φ τ i i := by ring
        _ = finiteReferenceRoutedKernel φ τ i i -
              finiteReferenceRoutedKernel φ τ i i := by
                rw [← hscale]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfactor with hunit | hzero
    · have hreal : Complex.normSq (ρ i) - 1 = 0 := by
        exact_mod_cast hunit
      exact sub_eq_zero.mp hreal
    · exact absurd hzero (hdiag i)
  · intro hunit i
    exact finiteReferenceRoutedKernel_diagonal_path_invariant
      φ τ ρ hunit i


/-- A reference-routed diagonal population is invariant under an
endpoint rescaling exactly when that rescaling has unit squared
magnitude or the original endpoint carries no population. This gives
the support-sensitive form of the diagonal phase criterion without
assuming every endpoint is active.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and one endpoint. No nonzero-population
or unit-modulus assumption is imposed. -/
theorem finiteReferenceRoutedKernel_diagonal_invariant_iff_unit_or_inactive
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (i : Fin N) :
    finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
      finiteReferenceRoutedKernel φ τ i i ↔
    Complex.normSq (ρ i) = 1 ∨
      finiteReferenceRoutedKernel φ τ i i = 0 := by
  constructor
  · intro hinv
    have hscale :=
      finiteReferenceRoutedKernel_diagonal_scale φ τ ρ i
    rw [hinv] at hscale
    have hfactor :
        ((Complex.normSq (ρ i) : ℂ) - 1) *
          finiteReferenceRoutedKernel φ τ i i = 0 := by
      calc
        ((Complex.normSq (ρ i) : ℂ) - 1) *
            finiteReferenceRoutedKernel φ τ i i =
          (Complex.normSq (ρ i) : ℂ) *
              finiteReferenceRoutedKernel φ τ i i -
            finiteReferenceRoutedKernel φ τ i i := by ring
        _ = finiteReferenceRoutedKernel φ τ i i -
              finiteReferenceRoutedKernel φ τ i i := by
                rw [← hscale]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfactor with hunit | hinactive
    · left
      have hreal : Complex.normSq (ρ i) - 1 = 0 := by
        exact_mod_cast hunit
      exact sub_eq_zero.mp hreal
    · exact Or.inr hinactive
  · rintro (hunit | hinactive)
    · have hscale :=
        finiteReferenceRoutedKernel_diagonal_scale φ τ ρ i
      calc
        finiteReferenceRoutedKernel φ (fun a => ρ a * τ a) i i =
            (Complex.normSq (ρ i) : ℂ) *
              finiteReferenceRoutedKernel φ τ i i := hscale
        _ = finiteReferenceRoutedKernel φ τ i i := by
              simp [hunit]
    · have hscale :=
        finiteReferenceRoutedKernel_diagonal_scale φ τ ρ i
      rw [hinactive] at hscale
      simpa [hinactive] using hscale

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
      (fun i => star (ρ i) * c i) =
    finiteComplexKernelQuadratic (finiteReferenceRoutedKernel φ τ) c := by
  classical
  unfold finiteComplexKernelQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteReferenceRoutedKernel_path_change φ τ ρ i j]
  simp only [star_mul, star_star]
  have hiunit : ρ i * star (ρ i) = 1 := by
    calc
      ρ i * star (ρ i) = (Complex.normSq (ρ i) : ℂ) :=
        routedMulStar_eq_normSq (ρ i)
      _ = 1 := by exact_mod_cast hρ i
  have hjunit : ρ j * star (ρ j) = 1 := by
    calc
      ρ j * star (ρ j) = (Complex.normSq (ρ j) : ℂ) :=
        routedMulStar_eq_normSq (ρ j)
      _ = 1 := by exact_mod_cast hρ j
  calc
    (star (c i) * ρ i) *
        (star (ρ i) *
          finiteReferenceRoutedKernel φ τ i j * ρ j) *
        (star (ρ j) * c j) =
      (ρ i * star (ρ i)) *
        (ρ j * star (ρ j)) *
        (star (c i) *
          finiteReferenceRoutedKernel φ τ i j * c j) := by
            ring
    _ = star (c i) *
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
      star (ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j * ρ j := by
  simp [finiteWeightedSampleKernel, finiteReferenceRoutedKernel_path_change,
    mul_assoc] <;> ring

/-- Two successive endpoint route changes compose to one weighted
route change by the pointwise product of their factors. The identity
holds for arbitrary complex factors, including non-unit and zero
values, and is preserved by nonnegative finite sampling.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features, initial route factors, two arbitrary complex endpoint
rescalings, and nonnegative sampling weights. -/
theorem finiteWeightedReferenceRoutedKernel_path_change_comp
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ σ : Fin N → ℂ) (w : FiniteNonnegativeWeights N)
    (i j : Fin N) :
    finiteWeightedSampleKernel
      (finiteReferenceRoutedKernel φ
        (fun a => σ a * (ρ a * τ a))) w i j =
      star (σ i * ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j *
        (σ j * ρ j) := by
  calc
    finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ
          (fun a => σ a * (ρ a * τ a))) w i j =
      star (σ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ (fun a => ρ a * τ a)) w i j *
        σ j := by
          exact finiteWeightedReferenceRoutedKernel_path_change
            φ (fun a => ρ a * τ a) σ w i j
    _ = star (σ i) *
        (star (ρ i) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i j * ρ j) *
        σ j := by
          rw [finiteWeightedReferenceRoutedKernel_path_change
            φ τ ρ w i j]
    _ = star (σ i * ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j *
        (σ j * ρ j) := by
          simp only [star_mul]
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
      (fun i => star (ρ i) * c i) =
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
  simp only [star_mul, star_star]
  have hiunit : ρ i * star (ρ i) = 1 := by
    calc
      ρ i * star (ρ i) = (Complex.normSq (ρ i) : ℂ) :=
        routedMulStar_eq_normSq (ρ i)
      _ = 1 := by exact_mod_cast hρ i
  have hjunit : ρ j * star (ρ j) = 1 := by
    calc
      ρ j * star (ρ j) = (Complex.normSq (ρ j) : ℂ) :=
        routedMulStar_eq_normSq (ρ j)
      _ = 1 := by exact_mod_cast hρ j
  calc
    (star (c i) * ρ i) *
        (star (ρ i) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i j * ρ j) *
        (star (ρ j) * c j) =
      (ρ i * star (ρ i)) *
        (ρ j * star (ρ j)) *
        (star (c i) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i j * c j) := by
              ring
    _ = star (c i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j * c j := by
            rw [hiunit, hjunit]
            ring


/-- Arbitrary invertible endpoint route changes leave the
weighted coherent quadratic readout invariant when detector
coefficients are transformed contragrediently by the inverse route
factor. This extends unit-phase covariance to non-unit complex
rescalings.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, nonzero route factor at every endpoint,
nonnegative sampling weights, and arbitrary detector coefficients.
-/
theorem finiteWeightedReferenceRoutedKernel_readout_covariant
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N)
    (hρ : ∀ i, ρ i ≠ 0) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
      (finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ (fun a => ρ a * τ a)) w)
      (fun i => c i / ρ i) =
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
  simp only [star_div, star_star]
  field_simp [hρ i, hρ j]
  <;> ring



/-- The full sesquilinear detector pairing is invariant under arbitrary
nonzero endpoint route rescalings when both detector slots are transformed
contragrediently. This extends quadratic readout covariance to two
independent input and output detector profiles.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, nonzero route factors at every endpoint,
nonnegative sampling weights, and arbitrary left and right detector
profiles. -/
theorem finiteWeightedReferenceRoutedKernel_bilinear_readout_covariant
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N)
    (hρ : ∀ i, ρ i ≠ 0) (a b : Fin N → ℂ) :
    (∑ i, ∑ j,
      star (a i / ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ (fun k => ρ k * τ k)) w i j *
        (b j / ρ j)) =
    (∑ i, ∑ j,
      star (a i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i j *
        b j) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteWeightedReferenceRoutedKernel_path_change
    φ τ ρ w i j]

  field_simp [hρ i, hρ j]
  <;> ring


/-- Coherent reference routing and nonnegative sampling are
compatible with rectangular isometric changes of the finite feature
space. Thus a route-dependent reference fiber does not obstruct
feature-space embeddings that preserve the Gram inner product.

**Assumptions:** finite endpoint and feature sets; arbitrary complex
feature and route data; a rectangular feature map whose rows are
orthonormal; and nonnegative sampling weights. No unit-modulus
condition on the route factors is required. -/
theorem finiteWeightedReferenceRoutedKernel_isometricFeatureEmbedding_invariant
    {N M L : ℕ} (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (U : Fin M → Fin L → ℂ)
    (hU : ∀ k m, ∑ l, star (U k l) * U m l =
      if k = m then 1 else 0)
    (w : FiniteNonnegativeWeights N) :
    finiteWeightedSampleKernel
      (finiteReferenceRoutedKernel
        (finiteIsometricFeatureEmbedding φ U) τ) w =
    finiteWeightedSampleKernel
      (finiteReferenceRoutedKernel φ τ) w := by
  have hroute :
      finiteReferenceRoutedFeatures
          (finiteIsometricFeatureEmbedding φ U) τ =
        finiteIsometricFeatureEmbedding
          (finiteReferenceRoutedFeatures φ τ) U := by
    funext i l
    change
      τ i * (∑ k, φ i k * U k l) =
        ∑ k, (τ i * φ i k) * U k l
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hkernel :
      finiteReferenceRoutedKernel
          (finiteIsometricFeatureEmbedding φ U) τ =
        finiteReferenceRoutedKernel φ τ := by
    funext i j
    unfold finiteReferenceRoutedKernel
    rw [hroute]
    exact finiteComplexGramKernel_isometricFeatureEmbedding_invariant
      (finiteReferenceRoutedFeatures φ τ) U hU i j
  funext i j
  simp only [finiteWeightedSampleKernel]
  rw [hkernel]


/-- The quadratic form of a weighted, reference-routed Gram kernel
after a rectangular isometric feature embedding is an explicit finite
sum of squared magnitudes. This gives a constructive positivity
certificate with all three operations visible in the feature
coordinates.

**Assumptions:** finite endpoint, source-feature, and target-feature
sets; arbitrary complex feature and route factors; row-orthonormality
of the rectangular embedding; and nonnegative endpoint weights. -/
theorem finiteWeightedReferenceRoutedKernel_isometricEmbedding_quadratic_eq_sum_normSq
    {N M L : ℕ} (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (U : Fin M → Fin L → ℂ)
    (hU : ∀ k m, ∑ l, star (U k l) * U m l =
      if k = m then 1 else 0)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
      (finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel
          (finiteIsometricFeatureEmbedding φ U) τ) w) c =
      (∑ l, Complex.normSq
        (∑ i, c i * (Real.sqrt (w.value i) : ℂ) * τ i *
          (∑ k, φ i k * U k l)) : ℝ) := by
  rw [finiteWeightedReferenceRoutedKernel_eq_gram]
  rw [finiteComplexGramQuadratic_eq_factorized]
  unfold finiteComplexGramFactorized
  apply congrArg
  apply Finset.sum_congr rfl
  intro l hl
  apply congrArg
  apply Finset.sum_congr rfl
  intro i hi
  unfold finiteIsometricFeatureEmbedding
  ring


/-- The weighted reference-routed quadratic form admits an explicit
sum-of-squares factorization for every finite rectangular complex feature
map, without requiring its rows to be orthonormal.

**Assumptions:** finite endpoint, source-feature, and target-feature
sets; arbitrary complex feature and route factors; and nonnegative
endpoint weights. No isometry or unit-modulus condition is required. -/
theorem finiteWeightedReferenceRoutedKernel_quadratic_eq_sum_normSq
    {N M L : ℕ} (φ : Fin N → Fin M → ℂ) (τ : Fin N → ℂ)
    (U : Fin M → Fin L → ℂ)
    (w : FiniteNonnegativeWeights N) (c : Fin N → ℂ) :
    finiteComplexKernelQuadratic
      (finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel
          (finiteIsometricFeatureEmbedding φ U) τ) w) c =
      (∑ l, Complex.normSq
        (∑ i, c i * (Real.sqrt (w.value i) : ℂ) * τ i *
          (∑ k, φ i k * U k l)) : ℝ) := by
  rw [finiteWeightedReferenceRoutedKernel_eq_gram]
  rw [finiteComplexGramQuadratic_eq_factorized]
  unfold finiteComplexGramFactorized
  apply congrArg
  apply Finset.sum_congr rfl
  intro l hl
  apply congrArg
  apply Finset.sum_congr rfl
  intro i hi
  unfold finiteIsometricFeatureEmbedding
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
  fun i j => star (g i) * T i j * g j

/-- Two-point relational amplitude after transport along a declared
oriented edge. -/
def finiteTransportedRelationalAmplitude {N : ℕ}
    (ψ : Fin N → ℂ) (T : Fin N → Fin N → ℂ) :
    Fin N → Fin N → ℂ :=
  fun i j => ψ i * star (ψ j) * T i j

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
  have hi : g i * star (g i) = 1 := by
    calc
      g i * star (g i) = (Complex.normSq (g i) : ℂ) :=
        routedMulStar_eq_normSq (g i)
      _ = 1 := by exact_mod_cast hunit i
  have hj : star (g j) * g j = 1 := by
    calc
      star (g j) * g j = (Complex.normSq (g j) : ℂ) :=
        routedStarMul_eq_normSq (g j)
      _ = 1 := by exact_mod_cast hunit j
  calc
    (g i * ψ i) * star (g j * ψ j) *
        (star (g i) * T i j * g j) =
      (g i * star (g i)) *
        (star (g j) * g j) *
        (ψ i * star (ψ j) * T i j) := by
          simp only [star_mul]
          ring
    _ = ψ i * star (ψ j) * T i j := by
      rw [hi, hj]
      ring

end


/-- The total diagonal population (finite trace) of a weighted
reference-routed kernel transforms by the endpoint-wise squared
magnitudes of arbitrary route rescalings. This aggregates the local
diagonal scaling law into an exact global population balance.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and nonnegative sampling weights. No
normalization or unit-modulus condition is imposed on the route
factors. -/
theorem finiteWeightedReferenceRoutedKernel_trace_route_scale
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N) :
    (∑ i,
      finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ (fun k => ρ k * τ k)) w i i) =
    ∑ i, (Complex.normSq (ρ i) : ℂ) *
      finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ τ) w i i := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteWeightedReferenceRoutedKernel_path_change
    φ τ ρ w i i]
  calc
    star (ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i i * ρ i =
      (star (ρ i) * ρ i) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i i := by ring
    _ = (Complex.normSq (ρ i) : ℂ) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i i := by
            rw [routedStarMul_eq_normSq]



/-- Global trace preservation under arbitrary endpoint route rescaling
is equivalent to exact cancellation of the weighted local population
defects. Unlike pointwise diagonal invariance, this criterion permits
compensation between endpoints whose route factors amplify or attenuate
their original populations.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and nonnegative endpoint sampling weights.
No normalization, unit-modulus, or nonzero-population assumption is
imposed. -/
theorem finiteWeightedReferenceRoutedKernel_trace_preserved_iff_weighted_defect_balance
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ ρ : Fin N → ℂ) (w : FiniteNonnegativeWeights N) :
    (∑ i,
      finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ (fun k => ρ k * τ k)) w i i) =
      ∑ i,
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i i
    ↔
    (∑ i,
      ((Complex.normSq (ρ i) : ℂ) - 1) *
        finiteWeightedSampleKernel
          (finiteReferenceRoutedKernel φ τ) w i i) = 0 := by
  have hscale :=
    finiteWeightedReferenceRoutedKernel_trace_route_scale φ τ ρ w
  have hdefect :
      (∑ i, (Complex.normSq (ρ i) : ℂ) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i i) -
        (∑ i,
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i i) =
      ∑ i,
        ((Complex.normSq (ρ i : Fin N) : ℂ) - 1) *
          finiteWeightedSampleKernel
            (finiteReferenceRoutedKernel φ τ) w i i := by
    rw [Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  constructor
  · intro h
    rw [hscale] at h
    have hz :
        (∑ i, (Complex.normSq (ρ i) : ℂ) *
            finiteWeightedSampleKernel
              (finiteReferenceRoutedKernel φ τ) w i i) -
          (∑ i,
            finiteWeightedSampleKernel
              (finiteReferenceRoutedKernel φ τ) w i i) = 0 :=
      sub_eq_zero.mpr h
    rw [hdefect] at hz
    exact hz
  · intro h
    have hz :
        (∑ i, (Complex.normSq (ρ i) : ℂ) *
            finiteWeightedSampleKernel
              (finiteReferenceRoutedKernel φ τ) w i i) -
          (∑ i,
            finiteWeightedSampleKernel
              (finiteReferenceRoutedKernel φ τ) w i i) = 0 := by
      rw [hdefect]
      exact h
    have heq := sub_eq_zero.mp hz
    rw [← hscale]
    exact heq



/-- The finite trace of a weighted reference-routed Gram kernel is
the total squared feature magnitude after incorporating both the
endpoint route factor and the square-root sampling weight. This gives
an explicit feature-coordinate population formula, rather than only
the endpoint rescaling law.

**Assumptions:** finite endpoint and feature sets, arbitrary complex
features and route factors, and nonnegative endpoint sampling weights.
No normalization or unit-modulus condition is imposed. -/
theorem finiteWeightedReferenceRoutedKernel_trace_eq_weighted_routed_feature_normSq
    {N M : ℕ} (φ : Fin N → Fin M → ℂ)
    (τ : Fin N → ℂ) (w : FiniteNonnegativeWeights N) :
    (∑ i,
      finiteWeightedSampleKernel
        (finiteReferenceRoutedKernel φ τ) w i i) =
    ∑ i, (Real.sqrt (w.value i) : ℂ) *
      (∑ k, (Complex.normSq (τ i * φ i k) : ℂ)) *
      (Real.sqrt (w.value i) : ℂ) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteWeightedSampleKernel, finiteReferenceRoutedKernel,
    finiteComplexGramKernel, finiteReferenceRoutedFeatures]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← routedStarMul_eq_normSq]

end CRPCRD.Omnidirectional
