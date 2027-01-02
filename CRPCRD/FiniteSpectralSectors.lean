import Mathlib

/-!
# Finite spectral sectors and block-preserving coupling

A finite-dimensional algebraic analogue of Theorem 9.4 and
Corollary 9.5 in "Omnidirectional Complementary Relational Dynamics".

A diagonal mode operator assigns a spectral value to each finite
mode. Eigenvectors are supported only on modes with the matching
spectral value. A coupling matrix with no entries between distinct
spectral sectors preserves each such sector. This is a finite
coordinate model, not the continuum spherical-harmonic theorem.
-/

namespace CRPCRD.Omnidirectional


/--
The scalar degree eigenvalue ℓ(ℓ+1) appearing in the spherical
Laplacian spectrum. This records the degree dependence only; it
does not construct spherical harmonics.
-/
def sphereDegreeEigenvalue (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + 1)

/-- The scalar spherical degree eigenvalue is nonnegative. -/
theorem sphereDegreeEigenvalue_nonneg (ℓ : ℕ) :
    0 ≤ sphereDegreeEigenvalue ℓ := by
  apply mul_nonneg
  · exact_mod_cast (Nat.zero_le ℓ)
  · positivity

/-- Only the zero degree has zero scalar spherical eigenvalue. -/
theorem sphereDegreeEigenvalue_eq_zero_iff (ℓ : ℕ) :
    sphereDegreeEigenvalue ℓ = 0 ↔ ℓ = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (ℓ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hplus : 0 < (ℓ : ℝ) + 1 := by positivity
    have hprod := mul_pos hpos hplus
    dsimp [sphereDegreeEigenvalue] at h
    linarith
  · rintro rfl
    simp [sphereDegreeEigenvalue]

/-- The degree eigenvalue is strictly increasing with ℓ. -/
theorem sphereDegreeEigenvalue_strictMono :
    StrictMono sphereDegreeEigenvalue := by
  intro ℓ m hℓm
  have hcast : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓm
  have hsum : 0 < (m : ℝ) + (ℓ : ℝ) + 1 := by positivity
  have hdiff : 0 < (m : ℝ) - (ℓ : ℝ) := sub_pos.mpr hcast
  have hprod := mul_pos hdiff hsum
  dsimp [sphereDegreeEigenvalue]
  nlinarith

/-- Distinct nonnegative degrees have distinct scalar eigenvalues. -/
theorem sphereDegreeEigenvalue_injective :
    Function.Injective sphereDegreeEigenvalue :=
  sphereDegreeEigenvalue_strictMono.injective

/-- A diagonal operator specified by a spectral value for each mode. -/
def finiteDiagonalModeOperator {n : ℕ}
    (eigenvalue : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => eigenvalue i * x i

/--
An eigenvector of the diagonal mode operator has zero coordinates
outside the level set of its eigenvalue.
-/
theorem finiteModeEigenvector_support
    {n : ℕ} (eigenvalue x : Fin n → ℝ) (μ : ℝ)
    (heigen :
      finiteDiagonalModeOperator eigenvalue x = fun i => μ * x i) :
    ∀ i, eigenvalue i ≠ μ → x i = 0 := by
  intro i hi
  have hcoord := congrFun heigen i
  dsimp [finiteDiagonalModeOperator] at hcoord
  have hzero : (eigenvalue i - μ) * x i = 0 := by
    nlinarith [hcoord]
  have hne : eigenvalue i - μ ≠ 0 := sub_ne_zero.mpr hi
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- A finite mode-coupling operator represented by a real matrix. -/
def finiteModeCoupling {n : ℕ}
    (V : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, V i j * x j

/--
A coupling with no matrix entries between distinct spectral values
preserves every spectral sector. Any vector supported on eigenvalue = μ is
mapped to another vector supported on eigenvalue = μ.
-/
theorem finiteModeCoupling_preserves_spectral_sector
    {n : ℕ} (eigenvalue : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : ℝ)
    (hsupport : ∀ j, eigenvalue j ≠ μ → x j = 0)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0) :
    ∀ i, eigenvalue i ≠ μ → finiteModeCoupling V x i = 0 := by
  intro i hi
  unfold finiteModeCoupling
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hEq : eigenvalue i = eigenvalue j
  · have hjneq : eigenvalue j ≠ μ := by
      intro h
      exact hi (hEq.trans h)
    simp [hsupport j hjneq]
  · simp [hblock i j hEq]


/--
A finite mode coupling preserves every eigenspace of a diagonal
mode operator if and only if it has no matrix entries between
distinct spectral values. The forward implication is tested on each
coordinate basis vector, so no symmetry or sign condition on the
coupling matrix is needed.
-/
theorem finiteModeCoupling_preserves_spectral_sector_iff_block_diagonal
    {n : ℕ} (eigenvalue : Fin n → ℝ) (V : Fin n → Fin n → ℝ) :
    (∀ μ (x : Fin n → ℝ),
      (∀ j, eigenvalue j ≠ μ → x j = 0) →
      ∀ i, eigenvalue i ≠ μ → finiteModeCoupling V x i = 0) ↔
    (∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0) := by
  constructor
  · intro h i j hij
    let x : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hsupport : ∀ k, eigenvalue k ≠ eigenvalue j → x k = 0 := by
      intro k hk
      dsimp [x]
      by_cases hkj : k = j
      · subst k
        exact (hk rfl).elim
      · simp [hkj]
    have hpres := h (eigenvalue j) x hsupport i hij
    have hsum : finiteModeCoupling V x i = V i j := by
      simp [finiteModeCoupling, x]
    rw [hsum] at hpres
    exact hpres
  · intro h μ x hsupport i hi
    exact finiteModeCoupling_preserves_spectral_sector
      eigenvalue V x μ hsupport h i hi


/-- Finite diagonal spectral energy for mode amplitudes. -/
def finiteModeDirichletEnergy {n : ℕ}
    (eigenvalue f : Fin n → ℝ) : ℝ :=
  ∑ i, eigenvalue i * (f i) ^ 2

/-- Energy retained by a selected set of finite modes. -/
def finiteModeRetainedEnergy {n : ℕ}
    (eigenvalue f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] : ℝ :=
  ∑ i, if P i then eigenvalue i * (f i) ^ 2 else 0

/-- Exact energy in the discarded finite mode tail. -/
def finiteModeDiscardedTailEnergy {n : ℕ}
    (eigenvalue f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] : ℝ :=
  ∑ i, if P i then 0 else eigenvalue i * (f i) ^ 2

/-- Exact finite spectral-tail identity: total energy is the sum of
the retained-mode energy and the discarded tail. -/
theorem finiteModeDirichletEnergy_eq_retained_add_tail
    {n : ℕ} (eigenvalue f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] :
    finiteModeDirichletEnergy eigenvalue f =
      finiteModeRetainedEnergy eigenvalue f P +
        finiteModeDiscardedTailEnergy eigenvalue f P := by
  classical
  unfold finiteModeDirichletEnergy finiteModeRetainedEnergy
    finiteModeDiscardedTailEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P i <;> simp [h]

/-- Nonnegative spectral values make the discarded finite tail
nonnegative, independently of the selected cutoff. -/
theorem finiteModeDiscardedTailEnergy_nonneg
    {n : ℕ} (eigenvalue f : Fin n → ℝ) (P : Fin n → Prop)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    [DecidablePred P] :
    0 ≤ finiteModeDiscardedTailEnergy eigenvalue f P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : P i
  · simp [h]
  · simp [h]
    exact mul_nonneg (heigenvalue i) (sq_nonneg (f i))

/-- The finite retained-energy truncation error is exactly the
discarded spectral tail. -/
theorem finiteModeDirichletEnergy_sub_retained_eq_tail
    {n : ℕ} (eigenvalue f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] :
    finiteModeDirichletEnergy eigenvalue f -
      finiteModeRetainedEnergy eigenvalue f P =
        finiteModeDiscardedTailEnergy eigenvalue f P := by
  classical
  rw [finiteModeDirichletEnergy_eq_retained_add_tail (P := P)]
  ring


/-- Finite diagonal heat evolution generated by the spectral values. -/
noncomputable def finiteModeHeatEvolution {n : ℕ}
    (κ t : ℝ) (eigenvalue f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (-κ * t * eigenvalue i) * f i

/-- The diagonal spectral evolution has the semigroup property. -/
theorem finiteModeHeatEvolution_semigroup
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ) :
    finiteModeHeatEvolution κ s eigenvalue
      (finiteModeHeatEvolution κ t eigenvalue f) =
    finiteModeHeatEvolution κ (s + t) eigenvalue f := by
  funext i
  simp only [finiteModeHeatEvolution]
  calc
    Real.exp (-κ * s * eigenvalue i) *
        (Real.exp (-κ * t * eigenvalue i) * f i) =
      (Real.exp (-κ * s * eigenvalue i) *
        Real.exp (-κ * t * eigenvalue i)) * f i := by ring
    _ = Real.exp ((-κ * s * eigenvalue i) + (-κ * t * eigenvalue i)) * f i := by
      rw [← Real.exp_add]
    _ = Real.exp (-κ * (s + t) * eigenvalue i) * f i := by
      congr 1
      ring


/-- Successive finite diagonal heat evolutions with different damping
coefficients combine by adding the coefficients.

**Assumptions:** a finite coordinate type, arbitrary real spectral values,
real time, arbitrary initial profile, and arbitrary real damping
coefficients. No positivity or normalization assumptions are required. -/
theorem finiteModeHeatEvolution_damping_add
    {n : ℕ} (κ₁ κ₂ t : ℝ) (eigenvalue f : Fin n → ℝ) :
    finiteModeHeatEvolution κ₁ t eigenvalue
        (finiteModeHeatEvolution κ₂ t eigenvalue f) =
      finiteModeHeatEvolution (κ₁ + κ₂) t eigenvalue f := by
  funext i
  simp only [finiteModeHeatEvolution]
  calc
    Real.exp (-κ₁ * t * eigenvalue i) *
        (Real.exp (-κ₂ * t * eigenvalue i) * f i) =
      (Real.exp (-κ₁ * t * eigenvalue i) *
        Real.exp (-κ₂ * t * eigenvalue i)) * f i := by ring
    _ = Real.exp ((-κ₁ * t * eigenvalue i) +
        (-κ₂ * t * eigenvalue i)) * f i := by
      rw [← Real.exp_add]
    _ = Real.exp (-(κ₁ + κ₂) * t * eigenvalue i) * f i := by
      congr 1
      ring

/-- Successive finite diagonal heat evolutions with independently
chosen damping coefficients and time intervals combine through the sum
of their damping-time exposures. This extends the equal-time and
equal-damping semigroup laws to arbitrary pairs of evolution intervals.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, two arbitrary real damping coefficients, two arbitrary real
times, and an arbitrary initial profile. No sign, ordering, or
normalization assumptions are required. -/
theorem finiteModeHeatEvolution_compose_exposure
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue f : Fin n → ℝ) :
    finiteModeHeatEvolution κ₁ t₁ eigenvalue
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue f) =
      finiteModeHeatEvolution (κ₁ * t₁ + κ₂ * t₂) 1 eigenvalue f := by
  funext i
  simp only [finiteModeHeatEvolution]
  calc
    Real.exp (-κ₁ * t₁ * eigenvalue i) *
        (Real.exp (-κ₂ * t₂ * eigenvalue i) * f i) =
      (Real.exp (-κ₁ * t₁ * eigenvalue i) *
        Real.exp (-κ₂ * t₂ * eigenvalue i)) * f i := by ring
    _ = Real.exp ((-κ₁ * t₁ * eigenvalue i) +
        (-κ₂ * t₂ * eigenvalue i)) * f i := by
      rw [← Real.exp_add]
    _ = Real.exp (-(κ₁ * t₁ + κ₂ * t₂) * 1 * eigenvalue i) * f i := by
      congr 1
      ring


/-- Successive finite diagonal heat evolutions generated by
different spectral profiles combine by adding their coordinatewise
damping-time exposures. Unlike the scalar-exposure composition law,
the two generators need not share the same eigenvalue profile.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, two arbitrary real spectral profiles, and an
arbitrary initial profile. No sign, ordering, or normalization
assumption is imposed. -/
theorem finiteModeHeatEvolution_compose_distinct_spectra
    {n : ℕ} (κ₁ t₁ κ₂ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ f : Fin n → ℝ) :
    finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      (fun i =>
        Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i)) * f i) := by
  funext i
  simp only [finiteModeHeatEvolution]
  calc
    Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
        (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
      (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
        Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
    _ = Real.exp ((-κ₁ * t₁ * eigenvalue₁ i) +
        (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by
      rw [← Real.exp_add]
    _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i)) * f i := by
      congr 1
      ring



/--
An independently damped finite cross-pairing has an exact
coordinatewise exposure representation. The two profiles may use
different real spectra, damping coefficients, and times; their
combined attenuation at each coordinate is the exponential of the
sum of the two spectral exposures. This identifies the full
weighted bilinear interaction, not only the separate profile norms.

**Assumptions:** a finite coordinate type, arbitrary real weights,
two arbitrary real spectral profiles, two arbitrary real damping
coefficients and times, and arbitrary real initial profiles. No
positivity, spectral agreement, or normalization assumption is
required.
-/
theorem finiteModeHeatEvolution_independent_exposure_weighted_cross_pairing
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f g : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁ f i *
        finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ g i)) =
    ∑ i : Fin n, weight i *
      (Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i)) * (f i * g i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteModeHeatEvolution]
  calc
    weight i *
        ((Real.exp (-κ₁ * t₁ * eigenvalue₁ i) * f i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * g i)) =
      weight i *
        ((Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * (f i * g i)) := by ring
    _ = weight i *
        (Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i)) * (f i * g i)) := by
      rw [← Real.exp_add]
      congr 2
      ring



/--
The change in an independently damped finite weighted cross-pairing
is exactly the finite sum of coordinatewise attenuation defects.
This gives a signed, cancellation-sensitive balance law: the total
pairing can be conserved even when individual coordinates change.

**Assumptions:** a finite coordinate type, arbitrary real weights,
two arbitrary real spectral profiles, two arbitrary real damping
coefficients and times, and arbitrary real initial profiles. No
positivity or nonzero assumptions are imposed.
-/
theorem finiteModeHeatEvolution_independent_exposure_weighted_cross_pairing_exact_defect
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f g : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁ f i *
        finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ g i)) -
      (∑ i : Fin n, weight i * (f i * g i)) =
    ∑ i : Fin n, weight i *
      ((Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i)) - 1) * (f i * g i)) := by
  rw [finiteModeHeatEvolution_independent_exposure_weighted_cross_pairing]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/--
The change in an arbitrary signed weighted quadratic energy under a
finite diagonal heat evolution is exactly the sum of its
coordinatewise attenuation defects. The identity remains valid for
negative damping, negative spectral values, and negative coordinate
weights; it is an exact balance law rather than a monotonicity claim.

**Assumptions:** a finite coordinate type, arbitrary real damping and
time, an arbitrary real spectral profile, arbitrary real coordinate
weights, and an arbitrary real initial profile. No sign or
normalization assumptions are imposed.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect
    {n : ℕ} (κ t : ℝ)
    (eigenvalue weight f : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) -
      (∑ i : Fin n, weight i * f i ^ 2) =
    ∑ i : Fin n, weight i *
      ((Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * f i ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteModeHeatEvolution]
  have hexp :
      Real.exp (-κ * t * eigenvalue i) *
          Real.exp (-κ * t * eigenvalue i) =
        Real.exp (-(2 * κ * t * eigenvalue i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination (weight i * f i ^ 2) * hexp


/--
The weighted quadratic-energy defect of two successive finite
diagonal heat exposures is the sum of the first exposure's defect
evaluated on the intermediate profile and the second exposure's
defect evaluated on the initial profile. This is an exact
two-stage cocycle law; the weights and both exposure parameters may
have arbitrary real signs.

**Assumptions:** a finite coordinate type, two arbitrary real damping
coefficients and times, arbitrary real spectral values and weights,
and an arbitrary real initial profile.
-/
theorem finiteModeHeatEvolution_two_exposure_weighted_quadratic_energy_cocycle
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue weight f : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue f) i) ^ 2) -
      (∑ i : Fin n, weight i * f i ^ 2) =
    ∑ i : Fin n, weight i *
      (((Real.exp (-(2 * κ₁ * t₁ * eigenvalue i)) - 1) *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue f i) ^ 2) +
        ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue i)) - 1) *
          f i ^ 2)) := by
  calc
    (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue f) i) ^ 2) -
        (∑ i : Fin n, weight i * f i ^ 2) =
      ((∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₁ t₁ eigenvalue
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue f) i) ^ 2) -
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue f i) ^ 2)) +
      ((∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue f i) ^ 2) -
        (∑ i : Fin n, weight i * f i ^ 2)) := by ring
    _ = (∑ i : Fin n, weight i *
          ((Real.exp (-(2 * κ₁ * t₁ * eigenvalue i)) - 1) *
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue f i) ^ 2)) +
        (∑ i : Fin n, weight i *
          ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue i)) - 1) *
            f i ^ 2)) := by
          rw [finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect,
            finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect]
    _ = ∑ i : Fin n, weight i *
        (((Real.exp (-(2 * κ₁ * t₁ * eigenvalue i)) - 1) *
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue f i) ^ 2) +
          ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue i)) - 1) *
            f i ^ 2)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring


/--
Exact weighted quadratic-energy cocycle for two successive finite
diagonal heat exposures with different spectra. The first-stage
defect is evaluated on the intermediate profile using the first
spectrum, while the second-stage defect is evaluated on the initial
profile using the second spectrum. The two spectra, damping
coefficients, times, and coordinate weights are unrestricted real
data.

**Assumptions:** a finite coordinate type, two arbitrary real
spectral profiles, two arbitrary real damping coefficients and times,
arbitrary real coordinate weights, and an arbitrary real initial
profile.
-/
theorem finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_cocycle
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) -
      (∑ i : Fin n, weight i * f i ^ 2) =
    ∑ i : Fin n, weight i *
      (((Real.exp (-(2 * κ₁ * t₁ * eigenvalue₁ i)) - 1) *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f i) ^ 2) +
        ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue₂ i)) - 1) *
          f i ^ 2)) := by
  calc
    (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) -
        (∑ i : Fin n, weight i * f i ^ 2) =
      ((∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) -
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f i) ^ 2)) +
      ((∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f i) ^ 2) -
        (∑ i : Fin n, weight i * f i ^ 2)) := by ring
    _ = (∑ i : Fin n, weight i *
          ((Real.exp (-(2 * κ₁ * t₁ * eigenvalue₁ i)) - 1) *
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f i) ^ 2)) +
        (∑ i : Fin n, weight i *
          ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue₂ i)) - 1) *
            f i ^ 2)) := by
          rw [finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect,
            finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect]
    _ = ∑ i : Fin n, weight i *
        (((Real.exp (-(2 * κ₁ * t₁ * eigenvalue₁ i)) - 1) *
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f i) ^ 2) +
          ((Real.exp (-(2 * κ₂ * t₂ * eigenvalue₂ i)) - 1) *
            f i ^ 2)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring



/--
A finite diagonal heat evolution cannot increase a nonnegative
weighted quadratic energy when the damping, time, spectral values,
and coordinate weights are all nonnegative.

**Assumptions:** a finite coordinate type, nonnegative damping and
time, pointwise nonnegative spectral values and weights, and an
arbitrary real initial profile.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_nonincreasing
    {n : ℕ} (κ t : ℝ) (eigenvalue weight f : Fin n → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) ≤
      ∑ i : Fin n, weight i * f i ^ 2 := by
  apply Finset.sum_le_sum
  intro i hi
  have hexp : Real.exp (-(2 * κ * t * eigenvalue i)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hprod : 0 ≤ 2 * κ * t * eigenvalue i :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) ht)
        (heigenvalue i)
    linarith
  have hfactor :
      (Real.exp (-κ * t * eigenvalue i)) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]
    convert hexp using 1 <;> ring
  have hsq : 0 ≤ f i ^ 2 := sq_nonneg _
  have hterm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hfactor hsq) (hweight i)
  simpa [finiteModeHeatEvolution, mul_pow] using hterm


/--
A finite diagonal heat evolution is nonincreasing for every
nonnegative weighted quadratic energy and every initial profile
exactly when its effective exposure is nonnegative on the support
of the weights. The damping coefficient and time may have either
sign separately; only their product with each spectral value matters.

**Assumptions:** a finite coordinate type, arbitrary real damping,
time, and spectral profile, nonnegative coordinate weights, and
an arbitrary real initial profile. The universal monotonicity
criterion is equivalent to nonnegative effective exposure at every
coordinate with nonzero weight.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_nonincreasing_iff_nonnegative_exposure_on_weight_support
    {n : ℕ} (κ t : ℝ) (eigenvalue weight : Fin n → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∀ f : Fin n → ℝ,
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) ≤
      ∑ i : Fin n, weight i * f i ^ 2) ↔
    ∀ i, weight i = 0 ∨ 0 ≤ κ * t * eigenvalue i := by
  constructor
  · intro h i
    by_cases hw : weight i = 0
    · exact Or.inl hw
    · right
      have hwpos : 0 < weight i :=
        lt_of_le_of_ne (hweight i) (Ne.symm hw)
      by_contra hexposure
      have hexposure_neg : κ * t * eigenvalue i < 0 :=
        lt_of_not_ge hexposure
      let f : Fin n → ℝ := fun j => if j = i then 1 else 0
      have htest := h f
      have hexp : 1 < Real.exp (-(2 * κ * t * eigenvalue i)) :=
        Real.one_lt_exp_iff.mpr (by nlinarith)
      have hterm :
          0 < weight i *
            ((Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * (1 : ℝ) ^ 2) := by
        have hgap :
            0 < Real.exp (-(2 * κ * t * eigenvalue i)) - 1 := by
          linarith
        positivity
      have hsum :
          0 < ∑ j : Fin n, weight j *
            ((Real.exp (-(2 * κ * t * eigenvalue j)) - 1) * f j ^ 2) := by
        rw [Finset.sum_eq_single i]
        · simpa [f] using hterm
        · intro j hj hji
          simp [f, hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have hbalance :=
        finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect
          κ t eigenvalue weight f
      have hle :
          (∑ j : Fin n, weight j *
            (finiteModeHeatEvolution κ t eigenvalue f j) ^ 2) -
            (∑ j : Fin n, weight j * f j ^ 2) ≤ 0 := by
        exact sub_nonpos.mpr htest
      rw [hbalance] at hle
      linarith
  · intro hexposure f
    rw [← sub_nonpos]
    rw [finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect]
    apply Finset.sum_nonpos
    intro i hi
    rcases hexposure i with hw | he
    · simp [hw]
    · have harg : -(2 * κ * t * eigenvalue i) ≤ 0 := by
        nlinarith
      have hexp : Real.exp (-(2 * κ * t * eigenvalue i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg
      have hgap :
          (Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * f i ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (hweight i) hgap

/--
The finite diagonal heat-evolution map is bijective for every real
time, including negative time. Its inverse is the evolution at the
opposite time, by the additive-time semigroup law.

**Assumptions:** a finite coordinate type, arbitrary real damping,
arbitrary real spectral values, and arbitrary real time. No
nonnegativity, nonzero-mode, or normalization assumption is required.
-/
theorem finiteModeHeatEvolution_bijective
    {n : ℕ} (κ t : ℝ) (eigenvalue : Fin n → ℝ) :
    Function.Bijective
      (fun f : Fin n → ℝ =>
        finiteModeHeatEvolution κ t eigenvalue f) := by
  have hzero : ∀ u : Fin n → ℝ,
      finiteModeHeatEvolution κ 0 eigenvalue u = u := by
    intro u
    funext i
    simp [finiteModeHeatEvolution]
  constructor
  · intro f g hfg
    have hcancel :=
      congrArg
        (fun u : Fin n → ℝ =>
          finiteModeHeatEvolution κ (-t) eigenvalue u) hfg
    simp only [] at hcancel
    rw [finiteModeHeatEvolution_semigroup,
      finiteModeHeatEvolution_semigroup] at hcancel
    simpa [hzero] using hcancel
  · intro g
    refine ⟨finiteModeHeatEvolution κ (-t) eigenvalue g, ?_⟩
    show finiteModeHeatEvolution κ t eigenvalue
        (finiteModeHeatEvolution κ (-t) eigenvalue g) = g
    rw [finiteModeHeatEvolution_semigroup]
    simpa [hzero]

/--
The weighted quadratic energy strictly decreases under a finite
diagonal heat evolution exactly when at least one positively weighted,
initially active mode has a positive eigenvalue, provided damping and
time are strictly positive. All other modes contribute nonpositive
defects, so strictness cannot be cancelled.

**Assumptions:** a finite coordinate type, strictly positive damping
and time, nonnegative eigenvalues and coordinate weights, and an
arbitrary real initial profile. Strict decrease is characterized by
one coordinate with positive weight, nonzero initial amplitude, and
positive eigenvalue.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ t : ℝ) (eigenvalue weight f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : 0 < t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) <
      ∑ i : Fin n, weight i * f i ^ 2 ↔
    ∃ i, 0 < weight i ∧ f i ≠ 0 ∧ 0 < eigenvalue i := by
  have hbalance := finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect
    κ t eigenvalue weight f
  constructor
  · intro hdec
    by_contra hnone
    push_neg at hnone
    have hzero : ∀ i : Fin n,
        weight i *
          ((Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * f i ^ 2) = 0 := by
      intro i
      by_cases hwi : weight i = 0
      · simp [hwi]
      · have hwi_pos : 0 < weight i := lt_of_le_of_ne (hweight i) (Ne.symm hwi)
        by_cases hfi : f i = 0
        · simp [hfi]
        · have hei : eigenvalue i = 0 :=
            le_antisymm (hnone i hwi_pos hfi) (heigenvalue i)
          simp [hei]
    have hsum : ∑ i : Fin n,
        weight i *
          ((Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * f i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i
    linarith [hbalance]
  · rintro ⟨i, hwi, hfi, hei⟩
    have harg : 0 < 2 * κ * t * eigenvalue i :=
      mul_pos (mul_pos (mul_pos (by norm_num) hκ) ht) hei
    have hexp : Real.exp (-(2 * κ * t * eigenvalue i)) < 1 :=
      (Real.exp_lt_one_iff).2 (by linarith)
    have hgap :
        Real.exp (-(2 * κ * t * eigenvalue i)) - 1 < 0 := by linarith
    have hsq : 0 < f i ^ 2 := sq_pos_of_ne_zero hfi
    have hstrict :
        weight i *
          ((Real.exp (-(2 * κ * t * eigenvalue i)) - 1) * f i ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hwi (mul_neg_of_neg_of_pos hgap hsq)
    have hle : ∀ j : Fin n,
        weight j *
          ((Real.exp (-(2 * κ * t * eigenvalue j)) - 1) * f j ^ 2) ≤ 0 := by
      intro j
      have hargj : 0 ≤ 2 * κ * t * eigenvalue j :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ.le) ht.le)
          (heigenvalue j)
      have hexpj : Real.exp (-(2 * κ * t * eigenvalue j)) ≤ 1 :=
        (Real.exp_le_one_iff).2 (by linarith)
      have hgapj : Real.exp (-(2 * κ * t * eigenvalue j)) - 1 ≤ 0 :=
        by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hweight j)
        (mul_nonpos_of_nonpos_of_nonneg hgapj (sq_nonneg _))
    have hsum : (∑ j : Fin n,
        weight j *
          ((Real.exp (-(2 * κ * t * eigenvalue j)) - 1) * f j ^ 2)) < 0 := by
      have hlt := Finset.sum_lt_sum
        (s := Finset.univ)
        (fun j hj => hle j)
        ⟨i, Finset.mem_univ _, hstrict⟩
      simpa using hlt
    linarith [hbalance]


/--
The weighted quadratic energy strictly decreases whenever the total
exposure product is positive, even if the damping coefficient or
elapsed time is individually negative. The dissipation criterion
depends only on their product, not on their separate signs.

**Assumptions:** a finite coordinate type, an arbitrary real damping
coefficient and time whose product is strictly positive, pointwise
nonnegative spectral values and coordinate weights, and an arbitrary
real initial profile. Strict decrease is equivalent to the existence
of a positively weighted, nonzero initial mode with positive
eigenvalue.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_positive_exposure_or_zero_initial
    {n : ℕ} (κ t : ℝ) (eigenvalue weight f : Fin n → ℝ)
    (hexposure : 0 < κ * t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) <
      ∑ i : Fin n, weight i * f i ^ 2 ↔
    ∃ i, 0 < weight i ∧ f i ≠ 0 ∧ 0 < eigenvalue i := by
  have hprofile :
      finiteModeHeatEvolution κ t eigenvalue f =
        finiteModeHeatEvolution (κ * t) 1 eigenvalue f := by
    funext i
    simp [finiteModeHeatEvolution]
  rw [hprofile]
  exact finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_exists_active_positive_mode
    (κ * t) 1 eigenvalue weight f hexposure (by norm_num)
    heigenvalue hweight


/--
The weighted quadratic energy is unchanged by a strictly positive
finite diagonal heat exposure exactly when every mode with positive
weight and nonzero initial amplitude has zero spectral value. This
classifies equality, complementing the strict-decrease criterion.

**Assumptions:** a finite coordinate type, strictly positive damping
and time, nonnegative spectral values and coordinate weights, and an
arbitrary real initial profile.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_equal_iff_no_active_positive_mode
    {n : ℕ} (κ t : ℝ) (eigenvalue weight f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : 0 < t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) =
      ∑ i : Fin n, weight i * f i ^ 2 ↔
    ∀ i, 0 < weight i → f i = 0 ∨ eigenvalue i = 0 := by
  have hstrict :=
    finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_exists_active_positive_mode
      κ t eigenvalue weight f hκ ht heigenvalue hweight
  have hmono :=
    finiteModeHeatEvolution_weighted_quadratic_energy_nonincreasing
      κ t eigenvalue weight f hκ.le ht.le heigenvalue hweight
  constructor
  · intro heq i hwi
    by_cases hfi : f i = 0
    · exact Or.inl hfi
    · right
      by_contra hei
      have hpos : 0 < eigenvalue i :=
        lt_of_le_of_ne (heigenvalue i) (Ne.symm hei)
      have hexists : ∃ j, 0 < weight j ∧ f j ≠ 0 ∧ 0 < eigenvalue j :=
        ⟨i, hwi, hfi, hpos⟩
      have hdec := hstrict.mpr hexists
      linarith
  · intro hzero
    have hnot : ¬ (∃ i, 0 < weight i ∧ f i ≠ 0 ∧ 0 < eigenvalue i) := by
      rintro ⟨i, hwi, hfi, heigi⟩
      rcases hzero i hwi with hf | he
      · exact hfi hf
      · linarith
    have hnotlt :
        ¬ ((∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) <
          ∑ i : Fin n, weight i * f i ^ 2) := by
      intro hlt
      exact hnot (hstrict.mp hlt)
    linarith


/--
Equality of weighted quadratic energy after two successive finite
diagonal heat exposures with distinct spectral profiles holds exactly
when every positively weighted active coordinate has zero initial
amplitude or both of its spectral values vanish. Thus two individually
dissipative exposures cannot compensate one another on an active mode.

**Assumptions:** a finite coordinate type, strictly positive damping
coefficients and times for both exposures, pointwise nonnegative values
of both spectral profiles and the coordinate weights, and an arbitrary
real initial profile.
-/
theorem finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_equal_iff_no_active_mode
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heigenvalue₁ : ∀ i, 0 ≤ eigenvalue₁ i)
    (heigenvalue₂ : ∀ i, 0 ≤ eigenvalue₂ i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) =
        ∑ i : Fin n, weight i * f i ^ 2 ↔
      ∀ i, 0 < weight i →
        f i = 0 ∨ (eigenvalue₁ i = 0 ∧ eigenvalue₂ i = 0) := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    funext i
    simp only [finiteModeHeatEvolution, combined, one_mul, mul_one]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          rw [← Real.exp_add]
          congr 2 <;> ring
      _ = Real.exp (-1 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          congr 2
          ring
  have hcombined : ∀ i, 0 ≤ combined i := by
    intro i
    dsimp [combined]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hκ₁.le ht₁.le) (heigenvalue₁ i))
      (mul_nonneg (mul_nonneg hκ₂.le ht₂.le) (heigenvalue₂ i))
  have hsingle :=
    finiteModeHeatEvolution_weighted_quadratic_energy_equal_iff_no_active_positive_mode
      1 1 combined weight f (by norm_num) (by norm_num) hcombined hweight
  rw [hprofile, hsingle]
  constructor
  · intro h i hwi
    rcases h i hwi with hf | hc
    · exact Or.inl hf
    · right
      have hprod₁ : 0 < κ₁ * t₁ := mul_pos hκ₁ ht₁
      have hprod₂ : 0 < κ₂ * t₂ := mul_pos hκ₂ ht₂
      have hnonneg₁ : 0 ≤ eigenvalue₁ i := heigenvalue₁ i
      have hnonneg₂ : 0 ≤ eigenvalue₂ i := heigenvalue₂ i
      have hzero₁ : eigenvalue₁ i = 0 := by
        dsimp [combined] at hc
        nlinarith
      have hzero₂ : eigenvalue₂ i = 0 := by
        dsimp [combined] at hc
        nlinarith
      exact ⟨hzero₁, hzero₂⟩
  · intro h i hwi
    rcases h i hwi with hf | ⟨hzero₁, hzero₂⟩
    · exact Or.inl hf
    · right
      simp [combined, hzero₁, hzero₂]


/--
The weighted quadratic energy strictly decreases after two successive
finite diagonal heat exposures exactly when some positively weighted,
nonzero initial mode has a positive spectral value in at least one
exposure. Thus dissipation is characterized by the union of the two
active positive spectral supports, even when the two spectral profiles
are different.

**Assumptions:** a finite coordinate type, strictly positive damping
coefficients and exposure times, pointwise nonnegative values of both
spectral profiles and coordinate weights, and an arbitrary real
initial profile.
-/
theorem finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_strict_iff_exists_active_mode
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heigenvalue₁ : ∀ i, 0 ≤ eigenvalue₁ i)
    (heigenvalue₂ : ∀ i, 0 ≤ eigenvalue₂ i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) <
        ∑ i : Fin n, weight i * f i ^ 2 ↔
      ∃ i, 0 < weight i ∧ f i ≠ 0 ∧
        (0 < eigenvalue₁ i ∨ 0 < eigenvalue₂ i) := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    funext i
    simp only [finiteModeHeatEvolution, combined, one_mul, mul_one]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          rw [← Real.exp_add]
          congr 2 <;> ring
      _ = Real.exp (-1 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          congr 2
          ring
  have hcombined : ∀ i, 0 ≤ combined i := by
    intro i
    dsimp [combined]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hκ₁.le ht₁.le) (heigenvalue₁ i))
      (mul_nonneg (mul_nonneg hκ₂.le ht₂.le) (heigenvalue₂ i))
  have hstrict :=
    finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_exists_active_positive_mode
      1 1 combined weight f (by norm_num) (by norm_num) hcombined hweight
  rw [hprofile, hstrict]
  constructor
  · rintro ⟨i, hwi, hfi, hci⟩
    have hsome : 0 < eigenvalue₁ i ∨ 0 < eigenvalue₂ i := by
      by_contra hnone
      push_neg at hnone
      have hzero₁ : eigenvalue₁ i = 0 :=
        le_antisymm hnone.1 (heigenvalue₁ i)
      have hzero₂ : eigenvalue₂ i = 0 :=
        le_antisymm hnone.2 (heigenvalue₂ i)
      simp [combined, hzero₁, hzero₂] at hci
    exact ⟨i, hwi, hfi, hsome⟩
  · rintro ⟨i, hwi, hfi, hpositive⟩
    have hprod₁ : 0 < κ₁ * t₁ := mul_pos hκ₁ ht₁
    have hprod₂ : 0 < κ₂ * t₂ := mul_pos hκ₂ ht₂
    have hci : 0 < combined i := by
      dsimp [combined]
      rcases hpositive with hpositive | hpositive
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hprod₁ hpositive)
          (mul_nonneg (le_of_lt hprod₂) (heigenvalue₂ i))
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt hprod₁) (heigenvalue₁ i))
          (mul_pos hprod₂ hpositive)
    exact ⟨i, hwi, hfi, hci⟩


/--
The weighted quadratic energy after two successive finite diagonal
heat exposures with distinct spectra strictly decreases exactly when
some positively weighted, initially nonzero mode has positive
cumulative exposure. Unlike the preceding criterion, each damping-time
product may be zero; only nonnegativity of each exposure product is
required, and the two spectral contributions are tested through their
sum.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times whose two products are nonnegative, pointwise
nonnegative values of both spectral profiles and coordinate weights,
and an arbitrary real initial profile. No strict positivity of an
individual damping coefficient, time, or exposure is required.
-/
theorem finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_strict_iff_positive_combined_exposure
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ)
    (hExposure₁ : 0 ≤ κ₁ * t₁)
    (hExposure₂ : 0 ≤ κ₂ * t₂)
    (heigenvalue₁ : ∀ i, 0 ≤ eigenvalue₁ i)
    (heigenvalue₂ : ∀ i, 0 ≤ eigenvalue₂ i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) <
        ∑ i : Fin n, weight i * f i ^ 2 ↔
      ∃ i, 0 < weight i ∧ f i ≠ 0 ∧
        0 < κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    funext i
    simp only [finiteModeHeatEvolution]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          rw [← Real.exp_add]
          congr 2 <;> ring
      _ = Real.exp (-1 * 1 * combined i) * f i := by
          congr 2
          show -(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i) = -1 * 1 * combined i
          dsimp only [combined]
          ring
  have hcombined : ∀ i, 0 ≤ combined i := by
    intro i
    dsimp [combined]
    exact add_nonneg
      (mul_nonneg hExposure₁ (heigenvalue₁ i))
      (mul_nonneg hExposure₂ (heigenvalue₂ i))
  rw [hprofile]
  exact
    finiteModeHeatEvolution_weighted_quadratic_energy_strict_iff_positive_exposure_or_zero_initial
      1 1 combined weight f (by norm_num) hcombined hweight


/-- A selected finite spectral sector, represented by a coordinate
projection. -/
def finiteModeCutoff {n : ℕ}
    (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if P i then f i else 0


/--
A finite mode coupling commutes with a selected coordinate cutoff
exactly when it has no matrix entries crossing the selected/discarded
partition. This characterizes cutoff invariance for arbitrary input
vectors, not only for eigenvalue-level sectors.

**Assumptions:** a finite coordinate type, an arbitrary predicate
selecting modes, and an arbitrary real coupling matrix. No symmetry,
positivity, or spectral nondegeneracy is required.
-/
theorem finiteModeCoupling_commutes_cutoff_iff_no_cross_terms
    {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (V : Fin n → Fin n → ℝ) :
    (∀ x : Fin n → ℝ,
      finiteModeCutoff P (finiteModeCoupling V x) =
        finiteModeCoupling V (finiteModeCutoff P x)) ↔
    (∀ i j, (P i ∧ ¬ P j) ∨ (¬ P i ∧ P j) → V i j = 0) := by
  constructor
  · intro h i j hcross
    let e : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hentry :
        (if P i then V i j else 0) =
          (if P j then V i j else 0) := by
      have h := congrFun (h e) i
      simp only [finiteModeCutoff, finiteModeCoupling, e, mul_ite, mul_one, mul_zero] at h
      rw [Finset.sum_eq_single j (s := Finset.univ) (f := fun x => if P x then if x = j then V i x else 0 else 0)] at h
      · simpa using h
      · intro x _ hxj
        by_cases hPx : P x <;> simp [hPx, hxj]
      · simp
    rcases hcross with hleft | hright
    · simp [hleft.1, hleft.2] at hentry
      exact hentry
    · simp [hright.1, hright.2] at hentry
      exact hentry.symm
  · intro h x
    funext i
    by_cases hi : P i
    · simp only [finiteModeCutoff, finiteModeCoupling, if_pos hi]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjP : P j
      · simp [hjP]
      · have hz := h i j (Or.inl ⟨hi, hjP⟩)
        simp [hjP, hz]
    · simp only [finiteModeCutoff, finiteModeCoupling, if_neg hi]
      have hzero : ∀ j, V i j * (if P j then x j else 0) = 0 := by
        intro j
        by_cases hjP : P j
        · have hz := h i j (Or.inr ⟨hi, hjP⟩)
          simp [hjP, hz]
        · simp [hjP]
      simp [hzero]

/-- A diagonal spectral evolution preserves every selected mode
sector and commutes with its coordinate cutoff. -/
theorem finiteModeHeatEvolution_commutes_cutoff
    {n : ℕ} (κ t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeCutoff P (finiteModeHeatEvolution κ t eigenvalue f) =
      finiteModeHeatEvolution κ t eigenvalue (finiteModeCutoff P f) := by
  funext i
  by_cases h : P i <;> simp [finiteModeCutoff, finiteModeHeatEvolution, h]

/-- The exact time-dependent energy carried by discarded finite
spectral modes under diagonal heat evolution. -/
theorem finiteModeDiscardedTailEnergy_heat_formula
    {n : ℕ} (κ t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeDiscardedTailEnergy eigenvalue
      (finiteModeHeatEvolution κ t eigenvalue f) P =
    ∑ i, if P i then 0 else
      eigenvalue i * (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 := by
  rfl


/-- Under nonnegative damping and spectral values, every discarded
mode's contribution decreases with time. This is the finite exact
monotonicity counterpart of the heat evolution in Corollary 9.5. -/
theorem finiteModeDiscardedTailEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (ht : t₁ ≤ t₂) :
    finiteModeDiscardedTailEnergy eigenvalue
      (finiteModeHeatEvolution κ t₂ eigenvalue f) P ≤
    finiteModeDiscardedTailEnergy eigenvalue
      (finiteModeHeatEvolution κ t₁ eigenvalue f) P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp [hP]
  · simp only [if_neg hP]
    have hprod : κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂ :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (heigenvalue i))
    have hexp :
        Real.exp (-κ * t₂ * eigenvalue i) ≤ Real.exp (-κ * t₁ * eigenvalue i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ : 0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hexp₁_nonneg :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hexp₂_nonneg :
        0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hexp₁_nonneg :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hexp₂_nonneg :
        0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hnonneg₁ : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hnonneg₂ : 0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hdiff : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) -
        Real.exp (-κ * t₂ * eigenvalue i) := sub_nonneg.mpr hexp
    have hsum : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) +
        Real.exp (-κ * t₂ * eigenvalue i) := add_nonneg hnonneg₁ hnonneg₂
    have hsquare :
        (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
      have hp := mul_nonneg hdiff hsum
      nlinarith [hp]
    have hweighted := mul_le_mul_of_nonneg_left hsquare (heigenvalue i)
    have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield

/-- The total finite spectral Dirichlet energy is nonincreasing
under the same diagonal heat evolution. -/
theorem finiteModeDirichletEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 ≤ κ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (ht : t₁ ≤ t₂) :
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₂ eigenvalue f) ≤
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₁ eigenvalue f) := by
  unfold finiteModeDirichletEnergy
  apply Finset.sum_le_sum
  intro i hi
  have hprod : κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂ :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (heigenvalue i))
  have hexp :
      Real.exp (-κ * t₂ * eigenvalue i) ≤ Real.exp (-κ * t₁ * eigenvalue i) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hprod]
  have hexp₁_nonneg :
      0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
  have hexp₂_nonneg :
      0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
  have hsquare :
      (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 ≤
        (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
    have hdiff :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) -
          Real.exp (-κ * t₂ * eigenvalue i) := sub_nonneg.mpr hexp
    have hsum :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) +
          Real.exp (-κ * t₂ * eigenvalue i) :=
      add_nonneg hexp₁_nonneg hexp₂_nonneg
    have hprod := mul_nonneg hdiff hsum
    nlinarith [hprod]
  have hweighted := mul_le_mul_of_nonneg_left hsquare (heigenvalue i)
  have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
  simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
    mul_left_comm, mul_comm] using hfield

/-- The total finite spectral Dirichlet energy is nonincreasing
under diagonal heat evolution even when the spectral values have
arbitrary signs. Positive modes decay in magnitude, while negative
weighted contributions become more negative; both effects give the
same energy ordering.

**Assumptions:** a finite coordinate type, nonnegative damping, ordered
real times, arbitrary real spectral values (with no sign restriction),
and arbitrary initial amplitudes. -/
theorem finiteModeDirichletEnergy_heat_antitone_all_spectral_values
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 ≤ κ) (ht : t₁ ≤ t₂) :
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₂ eigenvalue f) ≤
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₁ eigenvalue f) := by
  unfold finiteModeDirichletEnergy
  apply Finset.sum_le_sum
  intro i hi
  by_cases heig : 0 ≤ eigenvalue i
  · have hprod :
        κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂ :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hκ heig)
    have hexp :
        Real.exp (-κ * t₂ * eigenvalue i) ≤
          Real.exp (-κ * t₁ * eigenvalue i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hnonneg₂ :
        0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hsquare :
        (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
      have hdiff :
          0 ≤ Real.exp (-κ * t₁ * eigenvalue i) -
            Real.exp (-κ * t₂ * eigenvalue i) :=
        sub_nonneg.mpr hexp
      have hsum :
          0 ≤ Real.exp (-κ * t₁ * eigenvalue i) +
            Real.exp (-κ * t₂ * eigenvalue i) :=
        add_nonneg hnonneg₁ hnonneg₂
      nlinarith [mul_nonneg hdiff hsum]
    have hweighted :=
      mul_le_mul_of_nonneg_left hsquare heig
    have hfield :=
      mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield
  · have heig' : eigenvalue i ≤ 0 := le_of_lt (lt_of_not_ge heig)
    have hprod :
        κ * eigenvalue i * t₂ ≤ κ * eigenvalue i * t₁ :=
      mul_le_mul_of_nonpos_left ht (mul_nonpos_of_nonneg_of_nonpos hκ heig')
    have hexp :
        Real.exp (-κ * t₁ * eigenvalue i) ≤
          Real.exp (-κ * t₂ * eigenvalue i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hnonneg₂ :
        0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hsquare :
        (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 ≤
          (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 := by
      have hdiff :
          0 ≤ Real.exp (-κ * t₂ * eigenvalue i) -
            Real.exp (-κ * t₁ * eigenvalue i) :=
        sub_nonneg.mpr hexp
      have hsum :
          0 ≤ Real.exp (-κ * t₂ * eigenvalue i) +
            Real.exp (-κ * t₁ * eigenvalue i) :=
        add_nonneg hnonneg₂ hnonneg₁
      nlinarith [mul_nonneg hdiff hsum]
    have hweighted :=
      mul_le_mul_of_nonpos_left hsquare heig'
    have hfield :=
      mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield

/-- If at least one mode with positive spectral value is active,
then positive damping makes the total finite spectral energy strictly
decrease between any two strictly ordered times. The finite-dimensional
claim requires no uniform spectral gap: one active positive mode is
enough. -/
theorem finiteModeDirichletEnergy_heat_strict
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hactive : ∃ i, 0 < eigenvalue i ∧ f i ≠ 0) :
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₂ eigenvalue f) <
    finiteModeDirichletEnergy eigenvalue
      (finiteModeHeatEvolution κ t₁ eigenvalue f) := by
  classical
  unfold finiteModeDirichletEnergy
  apply Finset.sum_lt_sum
  · intro i hi
    have hprod : κ * eigenvalue i * t₁ ≤
        κ * eigenvalue i * t₂ :=
      mul_le_mul_of_nonneg_left (le_of_lt ht)
        (mul_nonneg (le_of_lt hκ) (heigenvalue i))
    have hexp :
        Real.exp (-κ * t₂ * eigenvalue i) ≤
          Real.exp (-κ * t₁ * eigenvalue i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hnonneg₂ :
        0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hdiff :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) -
          Real.exp (-κ * t₂ * eigenvalue i) :=
      sub_nonneg.mpr hexp
    have hsum :
        0 ≤ Real.exp (-κ * t₁ * eigenvalue i) +
          Real.exp (-κ * t₂ * eigenvalue i) :=
      add_nonneg hnonneg₁ hnonneg₂
    have hsquare :
        (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
      nlinarith [mul_nonneg hdiff hsum]
    have hweighted := mul_le_mul_of_nonneg_left hsquare
      (heigenvalue i)
    have hfield := mul_le_mul_of_nonneg_right hweighted
      (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield
  · obtain ⟨i, heig, hf⟩ := hactive
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hprod : κ * eigenvalue i * t₁ <
        κ * eigenvalue i * t₂ :=
      mul_lt_mul_of_pos_left ht (mul_pos hκ heig)
    have harg : -κ * t₂ * eigenvalue i <
        -κ * t₁ * eigenvalue i := by
      nlinarith [hprod]
    have hexp :
        Real.exp (-κ * t₂ * eigenvalue i) <
          Real.exp (-κ * t₁ * eigenvalue i) :=
      Real.exp_lt_exp.mpr harg
    have hsq :
        (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 <
          (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
      have hpos := Real.exp_pos (-κ * t₂ * eigenvalue i)
      nlinarith
    have hweighted := mul_lt_mul_of_pos_left hsq heig
    have hfield := mul_lt_mul_of_pos_right hweighted
      (sq_pos_of_ne_zero hf)
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield


/-- The retained finite spectral energy is also nonincreasing:
the cutoff commutes with the diagonal evolution and each retained
mode decays independently. -/
theorem finiteModeRetainedEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (ht : t₁ ≤ t₂) :
    finiteModeRetainedEnergy eigenvalue
      (finiteModeHeatEvolution κ t₂ eigenvalue f) P ≤
    finiteModeRetainedEnergy eigenvalue
      (finiteModeHeatEvolution κ t₁ eigenvalue f) P := by
  classical
  unfold finiteModeRetainedEnergy
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp only [if_pos hP]
    have hprod : κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂ :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (heigenvalue i))
    have hexp :
        Real.exp (-κ * t₂ * eigenvalue i) ≤ Real.exp (-κ * t₁ * eigenvalue i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) := by positivity
    have hnonneg₂ : 0 ≤ Real.exp (-κ * t₂ * eigenvalue i) := by positivity
    have hdiff : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) -
        Real.exp (-κ * t₂ * eigenvalue i) := sub_nonneg.mpr hexp
    have hsum : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i) +
        Real.exp (-κ * t₂ * eigenvalue i) := add_nonneg hnonneg₁ hnonneg₂
    have hsquare :
        (Real.exp (-κ * t₂ * eigenvalue i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * eigenvalue i)) ^ 2 := by
      have hp := mul_nonneg hdiff hsum
      nlinarith [hp]
    have hweighted := mul_le_mul_of_nonneg_left hsquare (heigenvalue i)
    have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield
  · simp [hP]



/--
The decrease of the total finite spectral heat energy splits exactly
into the decreases of the retained and discarded spectral sectors.
Under nonnegative damping, nonnegative spectral values, and forward
time ordering, both sector losses are nonnegative.

**Assumptions:** finite coordinate type, a decidable spectral cutoff,
nonnegative damping and eigenvalues, and t₁ ≤ t₂. No spectral gap,
symmetry, or nonzero-mode assumption is required.
-/
theorem finiteModeHeatEnergy_loss_eq_retained_add_discarded
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (ht : t₁ ≤ t₂) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) -
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) =
      (finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue f) P -
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue f) P) +
      (finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue f) P -
        finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue f) P) ∧
    0 ≤ finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue f) P -
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue f) P ∧
    0 ≤ finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue f) P -
        finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue f) P := by
  have hsplit₁ := finiteModeDirichletEnergy_eq_retained_add_tail
    eigenvalue (finiteModeHeatEvolution κ t₁ eigenvalue f) P
  have hsplit₂ := finiteModeDirichletEnergy_eq_retained_add_tail
    eigenvalue (finiteModeHeatEvolution κ t₂ eigenvalue f) P
  have hretained := finiteModeRetainedEnergy_heat_antitone
    κ t₁ t₂ eigenvalue f P hκ heigenvalue ht
  have hdiscarded := finiteModeDiscardedTailEnergy_heat_antitone
    κ t₁ t₂ eigenvalue f P hκ heigenvalue ht
  refine ⟨?_, sub_nonneg.mpr hretained, sub_nonneg.mpr hdiscarded⟩
  linarith



/-- A uniform spectral gap on the discarded modes gives an
exponential bound on the entire discarded energy tail. The estimate
is finite-dimensional and assumes nonnegative time, damping, and
spectral weights. -/
theorem finiteModeDiscardedTailEnergy_heat_gap_bound
    {n : ℕ} (κ t μ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hgap : ∀ i, ¬ P i → μ ≤ eigenvalue i) :
    finiteModeDiscardedTailEnergy eigenvalue
      (finiteModeHeatEvolution κ t eigenvalue f) P ≤
    Real.exp (-2 * κ * t * μ) *
      finiteModeDiscardedTailEnergy eigenvalue f P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  have hfactor :
      Real.exp (-κ * t * μ) ^ 2 =
        Real.exp (-2 * κ * t * μ) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    (∑ i, if P i then 0 else
      eigenvalue i * (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2) ≤
      ∑ i, Real.exp (-2 * κ * t * μ) *
        (if P i then 0 else eigenvalue i * (f i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hP : P i
      · simp [hP]
      · simp only [if_neg hP]
        have harg : -κ * t * eigenvalue i ≤ -κ * t * μ := by
          have hmul := mul_le_mul_of_nonneg_left (hgap i hP)
            (mul_nonneg hκ ht)
          nlinarith [hmul]
        have hexp :
            Real.exp (-κ * t * eigenvalue i) ≤
              Real.exp (-κ * t * μ) :=
          Real.exp_le_exp.mpr harg
        have hnonneg₁ :
            0 ≤ Real.exp (-κ * t * eigenvalue i) := by positivity
        have hnonneg₂ :
            0 ≤ Real.exp (-κ * t * μ) := by positivity
        have hsquare :
            (Real.exp (-κ * t * eigenvalue i)) ^ 2 ≤
              (Real.exp (-κ * t * μ)) ^ 2 := by
          nlinarith [sq_nonneg
            (Real.exp (-κ * t * μ) -
              Real.exp (-κ * t * eigenvalue i))]
        calc
          eigenvalue i *
              (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 =
            (eigenvalue i *
              (Real.exp (-κ * t * eigenvalue i)) ^ 2) * (f i) ^ 2 := by ring
          _ ≤ (eigenvalue i *
              (Real.exp (-κ * t * μ)) ^ 2) * (f i) ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsquare (heigenvalue i))
              (sq_nonneg (f i))
          _ = Real.exp (-2 * κ * t * μ) *
              (eigenvalue i * (f i) ^ 2) := by
            rw [← hfactor]
            ring
    _ = Real.exp (-2 * κ * t * μ) *
        (∑ i, if P i then 0 else eigenvalue i * (f i) ^ 2) := by
      rw [Finset.mul_sum]


/--
A skew-symmetric coupling that is block diagonal with respect to the
spectral values has zero instantaneous contribution to the weighted
spectral energy. The block condition is essential: it ensures that
every nonzero coupling coefficient connects equal spectral weights.
-/
theorem finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
    {n : ℕ} (eigenvalue x : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0) :
    ∑ i, eigenvalue i * x i *
      (∑ j, V i j * x j) = 0 := by
  classical
  have hterm (i j : Fin n) :
      eigenvalue i * x i * (V i j * x j) =
        -(eigenvalue j * x j * (V j i * x i)) := by
    by_cases heq : eigenvalue i = eigenvalue j
    · rw [hskew i j, heq]
      ring
    · have h₁ : V i j = 0 := hblock i j heq
      have h₂ : V j i = 0 := hblock j i (Ne.symm heq)
      simp [h₁, h₂]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        eigenvalue j * x j * (V j i * x i)) =
      ∑ i : Fin n, ∑ j : Fin n,
        eigenvalue i * x i * (V i j * x j) := by
    rw [Finset.sum_comm]
  have hneg :
      (∑ i : Fin n, ∑ j : Fin n,
        eigenvalue i * x i * (V i j * x j)) =
      -(∑ i : Fin n, ∑ j : Fin n,
        eigenvalue j * x j * (V j i * x i)) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          eigenvalue i * x i * (V i j * x j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          -(eigenvalue j * x j * (V j i * x i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hterm i j
      _ = -(∑ i : Fin n, ∑ j : Fin n,
          eigenvalue j * x j * (V j i * x i)) := by simp
  rw [hswap] at hneg
  have hdist : (∑ i, eigenvalue i * x i * (∑ j, V i j * x j)) =
      ∑ i, ∑ j, eigenvalue i * x i * (V i j * x j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [hdist]
  linarith


/--
An implicit-midpoint step for a skew-symmetric, spectrally block-diagonal
finite mode coupling preserves the weighted spectral energy exactly.
The update equation is an explicit hypothesis; this theorem does not
assert solvability or uniqueness of the implicit linear system.
-/
theorem finiteModeCoupling_implicitMidpoint_spectralEnergy_eq
    {n : ℕ} (eigenvalue x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    finiteModeDirichletEnergy eigenvalue xNext =
      finiteModeDirichletEnergy eigenvalue x := by
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hzero :=
    finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      eigenvalue mid V hskew hblock
  have hdiff :
      finiteModeDirichletEnergy eigenvalue xNext -
        finiteModeDirichletEnergy eigenvalue x = 0 := by
    unfold finiteModeDirichletEnergy
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, (eigenvalue i * (xNext i) ^ 2 -
          eigenvalue i * (x i) ^ 2)) =
        ∑ i, 2 * τ *
          (eigenvalue i * mid i * finiteModeCoupling V mid i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hs := hstep i
            have hfactor : eigenvalue i * (xNext i) ^ 2 -
                eigenvalue i * (x i) ^ 2 =
                2 * eigenvalue i * mid i * (xNext i - x i) := by
              dsimp [mid]
              ring
            rw [hfactor, hs]
            dsimp [mid]
            ring
      _ = 2 * τ *
          (∑ i, eigenvalue i * mid i *
            (∑ j, V i j * mid j)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            simp [finiteModeCoupling, mul_assoc]
      _ = 0 := by rw [hzero]; ring
  exact sub_eq_zero.mp hdiff


/--
Exact criterion for conservation of a diagonal weighted quadratic
energy in one implicit-midpoint step. Without a skew-adjointness
assumption, conservation holds precisely when the weighted midpoint
power supplied by the coupling vanishes.

**Assumptions:** finite coordinates, arbitrary real diagonal weights,
an arbitrary real coupling matrix, a nonzero step size, and the
implicit-midpoint update equation.
-/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_conserved_iff_zero_power
    {n : ℕ} (w : Fin n → ℝ) (x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hτ : τ ≠ 0) :
    (∑ i : Fin n, w i * xNext i ^ 2) =
        ∑ i : Fin n, w i * x i ^ 2 ↔
      (∑ i : Fin n, w i * ((xNext i + x i) / 2) *
        finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) = 0 := by
  classical
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hbalance :
      (∑ i : Fin n, w i * xNext i ^ 2) -
          ∑ i : Fin n, w i * x i ^ 2 =
        2 * τ *
          (∑ i : Fin n, w i * mid i *
            finiteModeCoupling V mid i) := by
    calc
      (∑ i : Fin n, w i * xNext i ^ 2) -
          ∑ i : Fin n, w i * x i ^ 2 =
        ∑ i : Fin n, w i * (xNext i - x i) *
          (xNext i + x i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i : Fin n, w i *
          (τ * finiteModeCoupling V mid i) * (2 * mid i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
            dsimp [mid]
            ring
      _ = 2 * τ *
          (∑ i : Fin n, w i * mid i *
            finiteModeCoupling V mid i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  constructor
  · intro henergy
    have hzero :
        2 * τ *
          (∑ i : Fin n, w i * mid i *
            finiteModeCoupling V mid i) = 0 := by
      rw [← hbalance, henergy]
      ring
    rcases mul_eq_zero.mp hzero with htwo | hpower
    · exact absurd
        ((mul_eq_zero.mp htwo).resolve_left (by norm_num)) hτ
    · exact hpower
  · intro hpower
    have hdiff :
        (∑ i : Fin n, w i * xNext i ^ 2) -
          ∑ i : Fin n, w i * x i ^ 2 = 0 := by
      rw [hbalance, hpower]
      ring
    exact sub_eq_zero.mp hdiff



/-- Exact energy balance for an arbitrary weighted implicit-midpoint
update, without assuming skew-symmetry or conservation. The complete
change in the weighted quadratic energy is twice the step size times
the weighted midpoint power. In particular, the identity quantifies
the energy defect when the weighted-skew condition fails.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, state vectors, coupling matrix and step size, and the
coordinatewise implicit-midpoint update equation. No sign or symmetry
condition is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_balance
    {n : ℕ} (w : Fin n → ℝ) (x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    (∑ i : Fin n, w i * xNext i ^ 2) -
        ∑ i : Fin n, w i * x i ^ 2 =
      2 * τ *
        (∑ i : Fin n,
          w i * ((xNext i + x i) / 2) *
            finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) := by
  calc
    (∑ i : Fin n, w i * xNext i ^ 2) -
        ∑ i : Fin n, w i * x i ^ 2 =
      ∑ i : Fin n, w i * (xNext i - x i) *
        (xNext i + x i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i : Fin n,
        w i * (τ * finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i) *
          (2 * ((xNext i + x i) / 2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hstep i]
          ring
    _ = 2 * τ *
        (∑ i : Fin n,
          w i * ((xNext i + x i) / 2) *
            finiteModeCoupling V
              (fun j => (xNext j + x j) / 2) i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring



/-- A weighted coupling has identically zero quadratic power on every
real profile if and only if its matrix is skew with respect to the
diagonal weighted pairing. This gives a converse to the weighted
skew-symmetry hypothesis used in the implicit-midpoint conservation
theorem, and remains valid for weights that vanish or have mixed signs.

**Assumptions:** a finite coordinate type and arbitrary real weights
and coupling coefficients; no positivity or nondegeneracy of the
weights is required. -/
theorem finiteModeCoupling_weightedPower_vanishes_iff_weighted_skew
    {n : ℕ} (w : Fin n → ℝ) (V : Fin n → Fin n → ℝ) :
    (∀ x : Fin n → ℝ,
      (∑ i : Fin n, w i * x i * finiteModeCoupling V x i) = 0) ↔
    (∀ i j, w i * V i j = -(w j * V j i)) := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst j
      have hs := h ((fun k => if k = i then (1 : ℝ) else 0))
      have hd : w i * V i i = 0 := by
        simpa [finiteModeCoupling] using hs
      linarith
    · let e : Fin n → ℝ := fun k =>
        ((fun k => if k = i then (1 : ℝ) else 0)) k + ((fun k => if k = j then (1 : ℝ) else 0)) k
      have hi := h ((fun k => if k = i then (1 : ℝ) else 0))
      have hj := h ((fun k => if k = j then (1 : ℝ) else 0))
      have he := h e
      have hcross :
          (∑ k : Fin n, w k * e k * finiteModeCoupling V e k) =
            w i * V i i + w i * V i j +
              (w j * V j i + w j * V j j) := by
        have hsub :
            (∑ k : Fin n, w k * e k * finiteModeCoupling V e k) =
              ∑ k ∈ ({i, j} : Finset (Fin n)),
                w k * e k * finiteModeCoupling V e k := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton,
            not_or] at hk
          simp [e, hk.1, hk.2]
        rw [hsub, Finset.sum_pair hij]
        simp [e, finiteModeCoupling, hij, Ne.symm hij, mul_add,
          Finset.sum_add_distrib]
      have hdi : w i * V i i = 0 := by
        simpa [finiteModeCoupling] using hi
      have hdj : w j * V j j = 0 := by
        simpa [finiteModeCoupling] using hj
      rw [hcross] at he
      linarith
  · intro h x
    classical
    have hdouble :
        (∑ i : Fin n, ∑ j : Fin n,
          (w i * x i * V i j * x j +
            w j * x j * V j i * x i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      calc
        w i * x i * V i j * x j +
            w j * x j * V j i * x i =
          (w i * V i j + w j * V j i) * (x i * x j) := by ring
        _ = 0 := by rw [h i j]; ring
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n,
          w j * x j * V j i * x i) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * x i * V i j * x j := by
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            w j * x j * V j i * x i) =
          ∑ j : Fin n, ∑ i : Fin n,
            w j * x j * V j i * x i := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n,
            w i * x i * V i j * x j := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n,
          (w i * x i * V i j * x j +
            w j * x j * V j i * x i)) =
        (∑ i : Fin n, ∑ j : Fin n,
          w i * x i * V i j * x j) +
        (∑ i : Fin n, ∑ j : Fin n,
          w j * x j * V j i * x i) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hswap] at hdouble
    have hS :
        (∑ i : Fin n, ∑ j : Fin n,
          w i * x i * V i j * x j) = 0 := by
      linarith
    have hconv :
        (∑ i : Fin n, w i * x i *
          finiteModeCoupling V x i) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * x i * V i j * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [finiteModeCoupling]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hconv]
    exact hS


/-- Exact finite cutoff energy exchange under a skew, spectrally
block-diagonal implicit-midpoint coupling. The change in energy retained
by an arbitrary selected set of modes is precisely the flux from the
discarded modes into that set, evaluated at the midpoint state. By
conservation of the total weighted spectral energy, the discarded-tail
change is the negative of this same flux.

**Assumptions:** a finite coordinate type; arbitrary real spectral
weights, state vectors, coupling matrix, and step size; skew-symmetry
of the coupling; block-diagonality across unequal spectral weights;
and the stated implicit-midpoint update equation. No positivity of
the spectral weights, cutoff closure, or step-size restriction is
assumed. -/
theorem finiteModeCoupling_implicitMidpoint_cutoff_energy_exchange
    {n : ℕ} (eigenvalue x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hskew : ∀ i j, V i j = -V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    finiteModeRetainedEnergy eigenvalue xNext P -
        finiteModeRetainedEnergy eigenvalue x P =
      2 * τ *
        (∑ i, if P i then
          eigenvalue i * ((xNext i + x i) / 2) *
            finiteModeCoupling V
              (fun j => if P j then 0 else (xNext j + x j) / 2) i
          else 0) ∧
    finiteModeDiscardedTailEnergy eigenvalue xNext P -
        finiteModeDiscardedTailEnergy eigenvalue x P =
      -(2 * τ *
        (∑ i, if P i then
          eigenvalue i * ((xNext i + x i) / 2) *
            finiteModeCoupling V
              (fun j => if P j then 0 else (xNext j + x j) / 2) i
          else 0)) := by
  classical
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  let cut : Fin n → ℝ := finiteModeCutoff P mid
  have hlin (i : Fin n) :
      finiteModeCoupling V mid i =
        finiteModeCoupling V cut i +
          finiteModeCoupling V (mid - cut) i := by
    unfold finiteModeCoupling
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.sub_apply]
    ring
  have hinternal :
      (∑ i, if P i then
        eigenvalue i * mid i * finiteModeCoupling V cut i else 0) = 0 := by
    calc
      (∑ i, if P i then
        eigenvalue i * mid i * finiteModeCoupling V cut i else 0) =
        ∑ i, eigenvalue i * cut i * finiteModeCoupling V cut i := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hp : P i
          · simp [cut, finiteModeCutoff, hp]
          · simp [cut, finiteModeCutoff, hp]
      _ = 0 := by
        have hz :=
          finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
            eigenvalue cut V hskew hblock
        simpa [finiteModeCoupling, mul_assoc] using hz
  have hsplit :
      (∑ i, if P i then
        eigenvalue i * mid i * finiteModeCoupling V mid i else 0) =
      (∑ i, if P i then
        eigenvalue i * mid i * finiteModeCoupling V cut i else 0) +
      (∑ i, if P i then
        eigenvalue i * mid i * finiteModeCoupling V (mid - cut) i else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : P i <;> simp [hp, hlin, mul_add, add_mul]
  have hretained :
      finiteModeRetainedEnergy eigenvalue xNext P -
          finiteModeRetainedEnergy eigenvalue x P =
        2 * τ *
          (∑ i, if P i then
            eigenvalue i * mid i *
              finiteModeCoupling V (mid - cut) i else 0) := by
    unfold finiteModeRetainedEnergy
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, ((if P i then eigenvalue i * (xNext i) ^ 2 else 0) -
        (if P i then eigenvalue i * (x i) ^ 2 else 0))) =
        ∑ i, if P i then
          2 * τ * eigenvalue i * mid i *
            finiteModeCoupling V mid i else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hp : P i
              · simp only [if_pos hp]
                dsimp [mid]
                linear_combination (eigenvalue i * (xNext i + x i)) * hstep i
              · simp [hp]
      _ = 2 * τ *
          (∑ i, if P i then
            eigenvalue i * mid i * finiteModeCoupling V mid i else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hp : P i <;> simp [hp] <;> ring
      _ = 2 * τ *
          ((∑ i, if P i then
            eigenvalue i * mid i * finiteModeCoupling V cut i else 0) +
           (∑ i, if P i then
            eigenvalue i * mid i * finiteModeCoupling V (mid - cut) i else 0)) := by
              rw [hsplit]
      _ = 2 * τ *
          (∑ i, if P i then
            eigenvalue i * mid i * finiteModeCoupling V (mid - cut) i else 0) := by
              rw [hinternal]
              simp
  have htotal :=
    finiteModeCoupling_implicitMidpoint_spectralEnergy_eq
      eigenvalue x xNext V τ hskew hblock hstep
  have hretained_tail (z : Fin n → ℝ) :
      finiteModeDirichletEnergy eigenvalue z =
        finiteModeRetainedEnergy eigenvalue z P +
          finiteModeDiscardedTailEnergy eigenvalue z P :=
    finiteModeDirichletEnergy_eq_retained_add_tail eigenvalue z P
  have hmidcut : mid - cut =
      (fun j => if P j then 0 else (xNext j + x j) / 2) := by
    funext j
    by_cases hp : P j <;> simp [mid, cut, finiteModeCutoff, hp]
  rw [hmidcut] at hretained
  refine ⟨?_, ?_⟩
  · simpa [mid] using hretained
  · have htotal' := htotal
    rw [hretained_tail x, hretained_tail xNext] at htotal'
    have hretained' : finiteModeRetainedEnergy eigenvalue xNext P -
        finiteModeRetainedEnergy eigenvalue x P =
      2 * τ *
        (∑ i, if P i then
          eigenvalue i * ((xNext i + x i) / 2) *
            finiteModeCoupling V
              (fun j => if P j then 0 else (xNext j + x j) / 2) i
          else 0) := by
      simpa [mid] using hretained
    linarith [hretained']


/-- Characterization of exact retained-energy conservation for a
single implicit-midpoint step. When the step size is nonzero, the
selected spectral sector conserves its energy exactly when the
midpoint coupling flux across the cutoff boundary vanishes. This
allows cancellation between different boundary edges; it does not
require the coupling to preserve the cutoff coordinatewise.

**Assumptions:** finite coordinates, arbitrary real spectral weights,
state vectors, skew-symmetric coupling with no entries between
unequal spectral values, nonzero step size, and the implicit-midpoint
update equation. -/
theorem finiteModeCoupling_implicitMidpoint_cutoff_energy_conserved_iff_zero_cross_flux
    {n : ℕ} (eigenvalue x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hskew : ∀ i j, V i j = -V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hτ : τ ≠ 0) :
    finiteModeRetainedEnergy eigenvalue xNext P =
        finiteModeRetainedEnergy eigenvalue x P ↔
      (∑ i, if P i then
        eigenvalue i * ((xNext i + x i) / 2) *
          finiteModeCoupling V
            (fun j => if P j then 0 else (xNext j + x j) / 2) i
        else 0) = 0 := by
  have hexchange :=
    finiteModeCoupling_implicitMidpoint_cutoff_energy_exchange
      eigenvalue x xNext V τ P hskew hblock hstep
  constructor
  · intro henergy
    have hzero :
        2 * τ *
          (∑ i, if P i then
            eigenvalue i * ((xNext i + x i) / 2) *
              finiteModeCoupling V
                (fun j => if P j then 0 else (xNext j + x j) / 2) i
            else 0) = 0 := by
      rw [← hexchange.1]
      rw [henergy]
      ring
    rcases mul_eq_zero.mp hzero with htwo | hrest
    · exact absurd
        ((mul_eq_zero.mp htwo).resolve_left (by norm_num)) hτ
    · exact hrest
  · intro hflux
    have hdiff :
        finiteModeRetainedEnergy eigenvalue xNext P -
            finiteModeRetainedEnergy eigenvalue x P = 0 := by
      rw [hexchange.1, hflux]
      ring
    linarith

/--
An implicit-midpoint update driven by a skew-symmetric finite
mode-coupling matrix preserves the Euclidean squared norm exactly.
No spectral block-diagonality or step-size restriction is required.
-/
theorem finiteModeCoupling_implicitMidpoint_normSq_eq
    {n : ℕ} (x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    (∑ i : Fin n, xNext i ^ 2) = ∑ i : Fin n, x i ^ 2 := by
  classical
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hzero : ∑ i : Fin n, mid i * finiteModeCoupling V mid i = 0 := by
    have h := finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      (eigenvalue := fun _ : Fin n => (1 : ℝ))
      (x := mid) (V := V) hskew
      (by intro i j h; exact (h rfl).elim)
    simpa using h
  have hdiff :
      (∑ i : Fin n, xNext i ^ 2) - ∑ i : Fin n, x i ^ 2 = 0 := by
    calc
      (∑ i : Fin n, xNext i ^ 2) - ∑ i : Fin n, x i ^ 2 =
          ∑ i : Fin n, (xNext i - x i) * (xNext i + x i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i : Fin n, (τ * finiteModeCoupling V mid i) * (2 * mid i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
            dsimp [mid]
            ring
      _ = 2 * τ * ∑ i : Fin n, mid i * finiteModeCoupling V mid i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hzero]; ring
  exact sub_eq_zero.mp hdiff



/--
An implicit-midpoint update preserves every diagonal weighted
quadratic energy whose weights make the coupling skew-adjoint in that
weighted pairing. The weights may have either sign and need not be
constant on spectral sectors; no block-diagonality or step-size
restriction is required.

**Assumptions:** a finite coordinate type, arbitrary real weights,
a real coupling matrix satisfying
w_i V_ij = -w_j V_ji, and the stated implicit-midpoint update.
-/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_eq
    {n : ℕ} (w : Fin n → ℝ) (x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hweightedSkew : ∀ i j, w i * V i j = -(w j * V j i))
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    (∑ i : Fin n, w i * xNext i ^ 2) =
      ∑ i : Fin n, w i * x i ^ 2 := by
  classical
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hdouble :
      (∑ i : Fin n, ∑ j : Fin n,
        (w i * mid i * V i j * mid j +
          w j * mid j * V j i * mid i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    calc
      w i * mid i * V i j * mid j +
          w j * mid j * V j i * mid i =
        (w i * V i j + w j * V j i) * (mid i * mid j) := by ring
      _ = 0 := by rw [hweightedSkew i j]; ring
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        w j * mid j * V j i * mid i) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * mid i * V i j * mid j := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          w j * mid j * V j i * mid i) =
        ∑ j : Fin n, ∑ i : Fin n,
          w j * mid j * V j i * mid i := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n,
          w i * mid i * V i j * mid j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
  have hzero :
      (∑ i : Fin n, mid i * w i *
        finiteModeCoupling V mid i) = 0 := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n,
          (w i * mid i * V i j * mid j +
            w j * mid j * V j i * mid i)) =
        (∑ i : Fin n, ∑ j : Fin n,
          w i * mid i * V i j * mid j) +
        (∑ i : Fin n, ∑ j : Fin n,
          w j * mid j * V j i * mid i) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hswap] at hdouble
    have hS :
        (∑ i : Fin n, ∑ j : Fin n,
          w i * mid i * V i j * mid j) = 0 := by
      linarith
    have hconv :
        (∑ i : Fin n, mid i * w i *
          finiteModeCoupling V mid i) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * mid i * V i j * mid j := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [finiteModeCoupling]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hconv]
    exact hS
  have hdiff :
      (∑ i : Fin n, w i * xNext i ^ 2) -
        ∑ i : Fin n, w i * x i ^ 2 = 0 := by
    calc
      (∑ i : Fin n, w i * xNext i ^ 2) -
          ∑ i : Fin n, w i * x i ^ 2 =
        ∑ i : Fin n, w i * (xNext i - x i) *
          (xNext i + x i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i : Fin n, w i *
          (τ * finiteModeCoupling V mid i) * (2 * mid i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
            dsimp [mid]
            ring
      _ = 2 * τ *
          (∑ i : Fin n, mid i * w i *
            finiteModeCoupling V mid i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hzero]; ring
  exact sub_eq_zero.mp hdiff


/--
Two implicit-midpoint updates driven by the same skew-symmetric
finite mode-coupling matrix preserve the Euclidean inner product
between their states. Consequently, the update preserves angles and
orthogonality as well as individual norms.
-/
theorem finiteModeCoupling_implicitMidpoint_inner_eq
    {n : ℕ} (x xNext y yNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hx : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hy : ∀ i,
      yNext i - y i =
        τ * finiteModeCoupling V (fun j => (yNext j + y j) / 2) i) :
    (∑ i : Fin n, xNext i * yNext i) =
      ∑ i : Fin n, x i * y i := by
  classical
  let midX : Fin n → ℝ := fun i => (xNext i + x i) / 2
  let midY : Fin n → ℝ := fun i => (yNext i + y i) / 2
  have hcouple_add (u v : Fin n → ℝ) :
      ∀ i, finiteModeCoupling V (fun j => u j + v j) i =
        finiteModeCoupling V u i + finiteModeCoupling V v i := by
    intro i
    simp [finiteModeCoupling, Finset.sum_add_distrib, mul_add]
  have hsumstep (i : Fin n) :
      (xNext i + yNext i) - (x i + y i) =
        τ * finiteModeCoupling V
          (fun j => (xNext j + yNext j + (x j + y j)) / 2) i := by
    calc
      (xNext i + yNext i) - (x i + y i) =
          (xNext i - x i) + (yNext i - y i) := by ring
      _ = τ * (finiteModeCoupling V midX i +
          finiteModeCoupling V midY i) := by
            rw [hx i, hy i]
            ring
      _ = τ * finiteModeCoupling V
          (fun j => midX j + midY j) i := by
            rw [hcouple_add]
      _ = τ * finiteModeCoupling V
          (fun j => (xNext j + yNext j + (x j + y j)) / 2) i := by
            congr 1
            congr 1
            funext j
            dsimp [midX, midY]
            ring
  have hnormX :=
    finiteModeCoupling_implicitMidpoint_normSq_eq
      x xNext V τ hskew hx
  have hnormY :=
    finiteModeCoupling_implicitMidpoint_normSq_eq
      y yNext V τ hskew hy
  have hnormSum :=
    finiteModeCoupling_implicitMidpoint_normSq_eq
      (fun i => x i + y i) (fun i => xNext i + yNext i)
      V τ hskew hsumstep
  have hexpandNext :
      (∑ i : Fin n, (xNext i + yNext i) ^ 2) =
        (∑ i, xNext i ^ 2) +
          2 * (∑ i, xNext i * yNext i) +
          (∑ i, yNext i ^ 2) := by
    calc
      (∑ i : Fin n, (xNext i + yNext i) ^ 2) =
          ∑ i, (xNext i ^ 2 + 2 * (xNext i * yNext i) +
            yNext i ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
  have hexpand :
      (∑ i : Fin n, (x i + y i) ^ 2) =
        (∑ i, x i ^ 2) + 2 * (∑ i, x i * y i) +
          (∑ i, y i ^ 2) := by
    calc
      (∑ i : Fin n, (x i + y i) ^ 2) =
          ∑ i, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
  rw [hexpandNext, hexpand] at hnormSum
  rw [hnormX, hnormY] at hnormSum
  linarith



/--
Two implicit-midpoint updates driven by the same skew-symmetric
spectrally block-diagonal coupling preserve the weighted spectral
inner product. This extends weighted energy conservation to pairings
of distinct states; the update equations are explicit hypotheses and
no solvability claim is made.
-/
theorem finiteModeCoupling_implicitMidpoint_spectralInner_eq
    {n : ℕ} (eigenvalue x xNext y yNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hx : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hy : ∀ i,
      yNext i - y i =
        τ * finiteModeCoupling V (fun j => (yNext j + y j) / 2) i) :
    (∑ i : Fin n, eigenvalue i * xNext i * yNext i) =
      ∑ i : Fin n, eigenvalue i * x i * y i := by
  classical
  let midX : Fin n → ℝ := fun i => (xNext i + x i) / 2
  let midY : Fin n → ℝ := fun i => (yNext i + y i) / 2
  have hcouple_add (u v : Fin n → ℝ) :
      ∀ i, finiteModeCoupling V (fun j => u j + v j) i =
        finiteModeCoupling V u i + finiteModeCoupling V v i := by
    intro i
    simp [finiteModeCoupling, Finset.sum_add_distrib, mul_add]
  have hsumstep (i : Fin n) :
      (xNext i + yNext i) - (x i + y i) =
        τ * finiteModeCoupling V
          (fun j => (xNext j + yNext j + (x j + y j)) / 2) i := by
    calc
      (xNext i + yNext i) - (x i + y i) =
          (xNext i - x i) + (yNext i - y i) := by ring
      _ = τ * (finiteModeCoupling V midX i +
          finiteModeCoupling V midY i) := by
            rw [hx i, hy i]
            ring
      _ = τ * finiteModeCoupling V
          (fun j => midX j + midY j) i := by
            rw [hcouple_add]
      _ = τ * finiteModeCoupling V
          (fun j => (xNext j + yNext j + (x j + y j)) / 2) i := by
            congr 1
            congr 1
            funext j
            dsimp [midX, midY]
            ring
  have henergyX :=
    finiteModeCoupling_implicitMidpoint_spectralEnergy_eq
      eigenvalue x xNext V τ hskew hblock hx
  have henergyY :=
    finiteModeCoupling_implicitMidpoint_spectralEnergy_eq
      eigenvalue y yNext V τ hskew hblock hy
  have henergySum :=
    finiteModeCoupling_implicitMidpoint_spectralEnergy_eq
      eigenvalue (fun i => x i + y i)
      (fun i => xNext i + yNext i) V τ hskew hblock hsumstep
  have hexpandNext :
      finiteModeDirichletEnergy eigenvalue
          (fun i => xNext i + yNext i) =
        finiteModeDirichletEnergy eigenvalue xNext +
          2 * (∑ i, eigenvalue i * xNext i * yNext i) +
          finiteModeDirichletEnergy eigenvalue yNext := by
    unfold finiteModeDirichletEnergy
    calc
      (∑ i : Fin n, eigenvalue i * (xNext i + yNext i) ^ 2) =
          ∑ i, (eigenvalue i * xNext i ^ 2 +
            2 * (eigenvalue i * xNext i * yNext i) +
            eigenvalue i * yNext i ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
  have hexpand :
      finiteModeDirichletEnergy eigenvalue
          (fun i => x i + y i) =
        finiteModeDirichletEnergy eigenvalue x +
          2 * (∑ i, eigenvalue i * x i * y i) +
          finiteModeDirichletEnergy eigenvalue y := by
    unfold finiteModeDirichletEnergy
    calc
      (∑ i : Fin n, eigenvalue i * (x i + y i) ^ 2) =
          ∑ i, (eigenvalue i * x i ^ 2 +
            2 * (eigenvalue i * x i * y i) +
            eigenvalue i * y i ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
  rw [hexpandNext, hexpand] at henergySum
  rw [henergyX, henergyY] at henergySum
  linarith


/--
An implicit-midpoint update preserves every linear charge whose
coefficient vector lies in the left kernel of the coupling matrix.
No skew-symmetry assumption is needed: the explicit left-kernel
condition is sufficient for this conserved quantity.
-/
theorem finiteModeCoupling_implicitMidpoint_linear_invariant
    {n : ℕ} (x xNext c : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hleft : ∀ j, ∑ i : Fin n, c i * V i j = 0)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    (∑ i : Fin n, c i * xNext i) =
      ∑ i : Fin n, c i * x i := by
  classical
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hzero :
      ∑ i : Fin n, c i * finiteModeCoupling V mid i = 0 := by
    unfold finiteModeCoupling
    calc
      (∑ i : Fin n, c i * (∑ j : Fin n, V i j * mid j)) =
          ∑ i : Fin n, ∑ j : Fin n, (c i * V i j) * mid j := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = ∑ j : Fin n, (∑ i : Fin n, c i * V i j) * mid j := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = 0 := by simp [hleft]
  have hdiff :
      (∑ i : Fin n, c i * xNext i) -
        ∑ i : Fin n, c i * x i = 0 := by
    calc
      (∑ i : Fin n, c i * xNext i) -
          ∑ i : Fin n, c i * x i =
        ∑ i : Fin n, c i * (xNext i - x i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = τ * ∑ i : Fin n, c i * finiteModeCoupling V mid i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hstep i]
          ring
      _ = 0 := by rw [hzero]; ring
  exact sub_eq_zero.mp hdiff


/--
For a fixed initial state, an implicit-midpoint update driven by a
skew-symmetric finite mode-coupling matrix has at most one solution.
No spectral block assumption is needed for uniqueness. This is an
algebraic uniqueness result only; it does not assert existence.
-/
theorem finiteModeCoupling_implicitMidpoint_unique
    {n : ℕ} (x xNext yNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hx : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hy : ∀ i,
      yNext i - x i =
        τ * finiteModeCoupling V (fun j => (yNext j + x j) / 2) i) :
    xNext = yNext := by
  classical
  let d : Fin n → ℝ := fun i => xNext i - yNext i
  have hstep (i : Fin n) :
      d i = τ * finiteModeCoupling V (fun j => d j / 2) i := by
    have hsub : xNext i - yNext i =
        τ * (finiteModeCoupling V (fun j => (xNext j + x j) / 2) i -
          finiteModeCoupling V (fun j => (yNext j + x j) / 2) i) := by
      linarith [hx i, hy i]
    dsimp [d]
    rw [hsub]
    unfold finiteModeCoupling
    rw [← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzero :
      ∑ i : Fin n, d i * (∑ j : Fin n, V i j * d j) = 0 := by
    have h := finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      (eigenvalue := fun _ : Fin n => (1 : ℝ))
      (x := d) (V := V) hskew
      (by intro i j h; exact (h rfl).elim)
    simpa using h
  have hquad :
      ∑ i : Fin n, d i *
        finiteModeCoupling V (fun j => d j / 2) i = 0 := by
    unfold finiteModeCoupling
    have hrow (i : Fin n) :
        (∑ j : Fin n, V i j * (d j / 2)) =
          (1 / 2 : ℝ) * ∑ j : Fin n, V i j * d j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hrow]
    calc
      (∑ i : Fin n, d i *
          ((1 / 2 : ℝ) * ∑ j : Fin n, V i j * d j)) =
        (1 / 2 : ℝ) *
          ∑ i : Fin n, d i * (∑ j : Fin n, V i j * d j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hzero]; ring
  have hsum : ∑ i : Fin n, d i ^ 2 = 0 := by
    calc
      (∑ i : Fin n, d i ^ 2) =
          ∑ i : Fin n, d i *
            (τ * finiteModeCoupling V (fun j => d j / 2) i) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hstep i]
              ring
      _ = τ * ∑ i : Fin n, d i *
          finiteModeCoupling V (fun j => d j / 2) i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hquad]; ring
  apply funext
  intro i
  have hle := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin n => d j ^ 2)
    (fun j hj => sq_nonneg (d j))
    (Finset.mem_univ i)
  have hdi : d i ^ 2 = 0 := by
    simp only [] at hle
    nlinarith [hsum, hle, sq_nonneg (d i)]
  have hdi' : d i = 0 := by nlinarith [hdi]
  dsimp [d] at hdi'
  linarith [hdi']


/-- A finite implicit-midpoint step generated by a skew-symmetric
mode-coupling matrix preserves the Euclidean squared norm exactly.
The identity holds for every real step size, including zero and
negative steps; no spectral block or stability-step restriction is
needed. -/
theorem finiteModeCoupling_implicitMidpoint_preserves_norm_sq
    {n : ℕ} (x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i)
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i) :
    (∑ i : Fin n, (xNext i) ^ 2) =
      ∑ i : Fin n, (x i) ^ 2 := by
  let mid : Fin n → ℝ := fun i => (xNext i + x i) / 2
  have hzero :
      ∑ i : Fin n, mid i * finiteModeCoupling V mid i = 0 := by
    have h := finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      (eigenvalue := fun _ : Fin n => (1 : ℝ))
      (x := mid) (V := V) hskew
      (by intro i j h; exact (h rfl).elim)
    simpa [finiteModeCoupling] using h
  have hdiff :
      (∑ i : Fin n, ((xNext i) ^ 2 - (x i) ^ 2)) = 0 := by
    calc
      (∑ i : Fin n, ((xNext i) ^ 2 - (x i) ^ 2)) =
          ∑ i : Fin n, (xNext i - x i) * (xNext i + x i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i : Fin n,
          (τ * finiteModeCoupling V mid i) * (2 * mid i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstep i]
            simp only [mid]
            ring
      _ = τ * (2 * ∑ i : Fin n,
          mid i * finiteModeCoupling V mid i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hzero]; ring
  have hsum :
      (∑ i : Fin n, (xNext i) ^ 2) -
        ∑ i : Fin n, (x i) ^ 2 = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hdiff
  exact sub_eq_zero.mp hsum


/--
The implicit-midpoint resolvent of a skew-symmetric finite coupling
does not decrease the Euclidean squared norm. More precisely, for
every real step size and every input z, the squared norm after applying
I - (τ/2)V is the input squared norm plus (τ²/4) times the squared
norm of Vz. This is a finite-dimensional algebraic stability identity;
it does not require spectral block diagonality.
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_energy_eq
    {n : ℕ} (z : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = - V j i) :
    (∑ i : Fin n,
      (z i - τ * finiteModeCoupling V (fun j => z j / 2) i) ^ 2) =
      (∑ i : Fin n, z i ^ 2) +
        (τ ^ 2 / 4) *
          (∑ i : Fin n, (finiteModeCoupling V z i) ^ 2) := by
  have hzero :
      ∑ i : Fin n, z i * finiteModeCoupling V z i = 0 := by
    have h := finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      (eigenvalue := fun _ : Fin n => (1 : ℝ))
      (x := z) (V := V) hskew
      (by intro i j h; exact (h rfl).elim)
    simpa [finiteModeCoupling] using h
  have hhalf (i : Fin n) :
      finiteModeCoupling V (fun j => z j / 2) i =
        (1 / 2 : ℝ) * finiteModeCoupling V z i := by
    unfold finiteModeCoupling
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∑ i : Fin n,
        (z i - τ * finiteModeCoupling V (fun j => z j / 2) i) ^ 2) =
      ∑ i : Fin n,
        (z i ^ 2 - τ * (z i * finiteModeCoupling V z i) +
          (τ ^ 2 / 4) * (finiteModeCoupling V z i) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hhalf i]
            ring
    _ = (∑ i : Fin n, z i ^ 2) -
          τ * (∑ i : Fin n, z i * finiteModeCoupling V z i) +
          (τ ^ 2 / 4) *
            (∑ i : Fin n, (finiteModeCoupling V z i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, Finset.mul_sum]
    _ = (∑ i : Fin n, z i ^ 2) +
          (τ ^ 2 / 4) *
            (∑ i : Fin n, (finiteModeCoupling V z i) ^ 2) := by
          rw [hzero]
          ring


/--
The skew-symmetric implicit-midpoint resolvent has an exact
two-input inner-product defect identity. The forcing inner product
equals the solution inner product plus the pairing of the two
coupling responses, weighted by tau squared over four. The scalar
norm identity is recovered by taking the two inputs equal.

**Assumptions:** a finite coordinate type, an arbitrary real
skew-symmetric coupling matrix, two arbitrary real input vectors,
and an arbitrary real step size. No spectral block, positivity,
or step-size restriction is imposed.
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_inner_product_eq
    {n : ℕ} (z₁ z₂ b₁ b₂ : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i)
    (hsolve₁ : ∀ i, z₁ i - (τ / 2) * finiteModeCoupling V z₁ i = b₁ i)
    (hsolve₂ : ∀ i, z₂ i - (τ / 2) * finiteModeCoupling V z₂ i = b₂ i) :
    (∑ i : Fin n, b₁ i * b₂ i) =
      (∑ i : Fin n, z₁ i * z₂ i) +
        (τ ^ 2 / 4) *
          (∑ i : Fin n,
            finiteModeCoupling V z₁ i * finiteModeCoupling V z₂ i) := by
  have hzero (x : Fin n → ℝ) :
      (∑ i : Fin n, x i * finiteModeCoupling V x i) = 0 := by
    have h := finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero
      (eigenvalue := fun _ : Fin n => (1 : ℝ))
      (x := x) (V := V) hskew
      (by intro i j h; exact (h rfl).elim)
    simpa [finiteModeCoupling] using h
  have hlin (i : Fin n) :
      finiteModeCoupling V (fun j => z₁ j + z₂ j) i =
        finiteModeCoupling V z₁ i + finiteModeCoupling V z₂ i := by
    simp [finiteModeCoupling, Finset.sum_add_distrib, mul_add]
  have hcross :
      (∑ i : Fin n,
        (z₁ i * finiteModeCoupling V z₂ i +
          z₂ i * finiteModeCoupling V z₁ i)) = 0 := by
    have h := hzero (fun i => z₁ i + z₂ i)
    simp only [hlin, add_mul, mul_add, Finset.sum_add_distrib] at h
    have h₁ := hzero z₁
    have h₂ := hzero z₂
    rw [Finset.sum_add_distrib]
    linarith
  have hpoint (i : Fin n) :
      b₁ i * b₂ i =
        z₁ i * z₂ i +
          (τ ^ 2 / 4) *
            (finiteModeCoupling V z₁ i *
              finiteModeCoupling V z₂ i) -
          (τ / 2) *
            (z₁ i * finiteModeCoupling V z₂ i +
              z₂ i * finiteModeCoupling V z₁ i) := by
    rw [← hsolve₁ i, ← hsolve₂ i]
    ring
  calc
    (∑ i : Fin n, b₁ i * b₂ i) =
        ∑ i : Fin n,
          (z₁ i * z₂ i +
            (τ ^ 2 / 4) *
              (finiteModeCoupling V z₁ i *
                finiteModeCoupling V z₂ i) -
            (τ / 2) *
              (z₁ i * finiteModeCoupling V z₂ i +
                z₂ i * finiteModeCoupling V z₁ i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hpoint i
    _ = (∑ i : Fin n, z₁ i * z₂ i) +
          (τ ^ 2 / 4) *
            (∑ i : Fin n,
              finiteModeCoupling V z₁ i *
                finiteModeCoupling V z₂ i) -
          (τ / 2) *
            (∑ i : Fin n,
              (z₁ i * finiteModeCoupling V z₂ i +
                z₂ i * finiteModeCoupling V z₁ i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (∑ i : Fin n, z₁ i * z₂ i) +
          (τ ^ 2 / 4) *
            (∑ i : Fin n,
              finiteModeCoupling V z₁ i *
                finiteModeCoupling V z₂ i) := by
          rw [hcross]
          ring


/-- The finite coupling operator is linear in its mode vector. -/
def finiteModeCouplingLinearMap
    {n : ℕ} (V : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := finiteModeCoupling V
  map_add' x y := by
    funext i
    simp [finiteModeCoupling, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    funext i
    simp [finiteModeCoupling, Finset.mul_sum, mul_assoc,
      mul_left_comm, mul_comm]

/-- The linear resolvent map for one implicit-midpoint step:
(I - (τ/2)V). -/
noncomputable def finiteModeCouplingImplicitMidpointResolventMap
    {n : ℕ} (V : Fin n → Fin n → ℝ) (τ : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.id - (τ / 2 : ℝ) • finiteModeCouplingLinearMap V

/--
For a finite real mode space and a skew-symmetric coupling matrix,
the implicit-midpoint resolvent map is bijective for every real step
size. Thus every forcing vector has exactly one solution of
z - (τ/2)Vz = b. Skew-symmetry is the only condition on V; no
spectral block assumption or step-size restriction is required.
This is a finite-dimensional solvability result, not a continuum
well-posedness theorem.
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_bijective
    {n : ℕ} (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i) :
    Function.Bijective
      (finiteModeCouplingImplicitMidpointResolventMap V τ) := by
  let L := finiteModeCouplingImplicitMidpointResolventMap V τ
  have hinj : Function.Injective L := by
    intro x y hxy
    have hzero : L (x - y) = 0 := by
      rw [map_sub, sub_eq_zero.mpr hxy]
    let d : Fin n → ℝ := x - y
    have hcoord (i : Fin n) :
        d i - τ * finiteModeCoupling V (fun j => d j / 2) i = 0 := by
      have h := congrFun hzero i
      have hhalf (u : Fin n → ℝ) (i : Fin n) :
          finiteModeCoupling V (fun j => u j / 2) i =
            (1 / 2 : ℝ) * finiteModeCoupling V u i := by
        unfold finiteModeCoupling
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      change (x i - y i) -
          (τ / 2) * finiteModeCoupling V (x - y) i = 0 at h
      rw [hhalf]
      dsimp [d]
      nlinarith
    have henergy :=
      finiteModeCoupling_implicitMidpoint_resolvent_energy_eq
        d V τ hskew
    have hleft :
        (∑ i : Fin n,
          (d i - τ * finiteModeCoupling V
            (fun j => d j / 2) i) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hcoord i]
    rw [hleft] at henergy
    have hsum : (∑ i : Fin n, d i ^ 2) = 0 := by
      have hnonneg :
          0 ≤ (τ ^ 2 / 4) *
            (∑ i : Fin n, (finiteModeCoupling V d i) ^ 2) := by
        positivity
      nlinarith [henergy, hnonneg, (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (d i)))]
    have hpoint (i : Fin n) : d i = 0 := by
      have hle := Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin n => d j ^ 2)
        (fun j hj => sq_nonneg (d j))
        (Finset.mem_univ i)
      have hsq : d i ^ 2 = 0 := by
        simp only [] at hle
        nlinarith [hsum, hle, sq_nonneg (d i)]
      nlinarith [hsq]
    apply funext
    intro i
    have := hpoint i
    dsimp [d] at this
    linarith
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective hinj
  exact ⟨hinj, hsurj⟩

/-- Every finite forcing vector has a unique implicit-midpoint
resolvent state for a skew-symmetric coupling and arbitrary real
step size. -/
theorem finiteModeCoupling_implicitMidpoint_resolvent_existsUnique
    {n : ℕ} (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (b : Fin n → ℝ)
    (hskew : ∀ i j, V i j = -V j i) :
    ∃! z : Fin n → ℝ,
      ∀ i, z i - (τ / 2) * finiteModeCoupling V z i = b i := by
  have hbij :=
    finiteModeCoupling_implicitMidpoint_resolvent_bijective V τ hskew
  obtain ⟨z, hz⟩ := hbij.2 b
  refine ⟨z, ?_, ?_⟩
  · intro i
    have h := congrFun hz i
    simpa [finiteModeCouplingImplicitMidpointResolventMap,
      finiteModeCouplingLinearMap] using h
  · intro y hy
    apply hbij.1
    apply funext
    intro i
    have hz' := hz
    have hzi := congrFun hz' i
    have hyi := hy i
    simp [finiteModeCouplingImplicitMidpointResolventMap,
      finiteModeCouplingLinearMap] at hzi ⊢
    linarith [hzi, hyi]


/--
The inverse of the finite skew-coupling implicit-midpoint resolvent is
nonexpansive in the Euclidean norm. If z solves
z - (τ/2)Vz = b, then ‖z‖₂ ≤ ‖b‖₂.
The only operator hypothesis is skew-symmetry; the result is finite
dimensional and has no restriction on the real step size.
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_norm_le
    {n : ℕ} (z b : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i)
    (hsolve : ∀ i, z i - (τ / 2) * finiteModeCoupling V z i = b i) :
    (∑ i : Fin n, z i ^ 2) ≤ ∑ i : Fin n, b i ^ 2 := by
  have henergy :=
    finiteModeCoupling_implicitMidpoint_resolvent_energy_eq z V τ hskew
  have hhalf (i : Fin n) :
      finiteModeCoupling V (fun j => z j / 2) i =
        (1 / 2 : ℝ) * finiteModeCoupling V z i := by
    unfold finiteModeCoupling
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hleft :
      (∑ i : Fin n,
        (z i - τ * finiteModeCoupling V (fun j => z j / 2) i) ^ 2) =
      ∑ i : Fin n, b i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hhalf i, ← hsolve i]
    congr 1
    ring
  rw [hleft] at henergy
  have hnonneg :
      0 ≤ (τ ^ 2 / 4) *
        (∑ i : Fin n, (finiteModeCoupling V z i) ^ 2) := by
    positivity
  nlinarith [henergy, hnonneg]


/--
The finite skew-coupling implicit-midpoint resolvent depends
nonexpansively on its forcing: any two solutions corresponding to
forcing vectors b₁ and b₂ differ in Euclidean norm by at most
‖b₁-b₂‖₂. This is a finite-dimensional input-stability estimate.
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_forcing_stability
    {n : ℕ} (z₁ z₂ b₁ b₂ : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i)
    (hsolve₁ : ∀ i, z₁ i - (τ / 2) * finiteModeCoupling V z₁ i = b₁ i)
    (hsolve₂ : ∀ i, z₂ i - (τ / 2) * finiteModeCoupling V z₂ i = b₂ i) :
    (∑ i : Fin n, (z₁ i - z₂ i) ^ 2) ≤
      ∑ i : Fin n, (b₁ i - b₂ i) ^ 2 := by
  have hsolve : ∀ i,
      (z₁ i - z₂ i) -
        (τ / 2) * finiteModeCoupling V (z₁ - z₂) i =
          b₁ i - b₂ i := by
    intro i
    have hlin := congrFun
      (map_sub (finiteModeCouplingLinearMap V) z₁ z₂) i
    simp [finiteModeCouplingLinearMap] at hlin
    rw [hlin]
    linarith [hsolve₁ i, hsolve₂ i]
  exact finiteModeCoupling_implicitMidpoint_resolvent_norm_le
    (z₁ - z₂) (b₁ - b₂) V τ hskew hsolve


/--
The forcing-stability estimate has an exact defect identity: the
squared forcing difference equals the squared solution difference
plus the squared coupling residual weighted by τ²/4. In particular,
the nonexpansive estimate is sharp precisely when the difference
state is annihilated by the coupling (or τ = 0).
-/
theorem finiteModeCoupling_implicitMidpoint_resolvent_forcing_energy_eq
    {n : ℕ} (z₁ z₂ b₁ b₂ : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i)
    (hsolve₁ : ∀ i, z₁ i - (τ / 2) * finiteModeCoupling V z₁ i = b₁ i)
    (hsolve₂ : ∀ i, z₂ i - (τ / 2) * finiteModeCoupling V z₂ i = b₂ i) :
    (∑ i : Fin n, (b₁ i - b₂ i) ^ 2) =
      (∑ i : Fin n, (z₁ i - z₂ i) ^ 2) +
        (τ ^ 2 / 4) *
          (∑ i : Fin n,
            (finiteModeCoupling V (z₁ - z₂) i) ^ 2) := by
  have hsolve : ∀ i,
      (z₁ i - z₂ i) -
        (τ / 2) * finiteModeCoupling V (z₁ - z₂) i =
          b₁ i - b₂ i := by
    intro i
    have hlin := congrFun
      (map_sub (finiteModeCouplingLinearMap V) z₁ z₂) i
    simp [finiteModeCouplingLinearMap] at hlin
    rw [hlin]
    linarith [hsolve₁ i, hsolve₂ i]
  have henergy :=
    finiteModeCoupling_implicitMidpoint_resolvent_energy_eq
      (z₁ - z₂) V τ hskew
  have hhalf (i : Fin n) :
      finiteModeCoupling V (fun j => (z₁ j - z₂ j) / 2) i =
        (1 / 2 : ℝ) * finiteModeCoupling V (z₁ - z₂) i := by
    unfold finiteModeCoupling
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.sub_apply]
    ring
  have hleft :
      (∑ i : Fin n,
        ((z₁ i - z₂ i) -
          τ * finiteModeCoupling V
            (fun j => (z₁ j - z₂ j) / 2) i) ^ 2) =
        ∑ i : Fin n, (b₁ i - b₂ i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hhalf i, ← hsolve i]
    congr 1
    ring
  simp only [Pi.sub_apply] at henergy
  rw [hleft] at henergy
  exact henergy

/-- Equality in finite heat-energy decay is characterized exactly by
the absence of an initially active mode with positive spectral value.
Zero-eigenvalue modes and zero-amplitude modes are precisely the
modes that can carry no Dirichlet energy at any time. -/
theorem finiteModeDirichletEnergy_heat_eq_iff_no_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) =
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) ↔
      ∀ i, eigenvalue i = 0 ∨ f i = 0 := by
  constructor
  · intro heq
    by_contra hnot
    push_neg at hnot
    obtain ⟨i, hneig, hnf⟩ := hnot
    have heig : 0 < eigenvalue i :=
      lt_of_le_of_ne (heigenvalue i) (Ne.symm hneig)
    have hactive : ∃ j, 0 < eigenvalue j ∧ f j ≠ 0 :=
      ⟨i, heig, hnf⟩
    have hstrict :=
      finiteModeDirichletEnergy_heat_strict
        κ t₁ t₂ eigenvalue f hκ ht heigenvalue hactive
    rw [heq] at hstrict
    exact (lt_irrefl _ hstrict)
  · intro hzero
    unfold finiteModeDirichletEnergy
    apply Finset.sum_congr rfl
    intro i hi
    rcases hzero i with heig0 | hf
    · simp [finiteModeHeatEvolution, heig0]
    · simp [finiteModeHeatEvolution, hf]


/-- Strict decay of the total finite spectral heat energy between
two strictly ordered times is equivalent to the presence of at least
one initially active mode with positive spectral value.

**Assumptions:** a finite coordinate type, strictly positive damping,
strictly ordered times, and nonnegative spectral values on every mode.
No cutoff or spectral-gap assumption is needed. -/
theorem finiteModeDirichletEnergy_heat_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) <
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) ↔
      ∃ i, 0 < eigenvalue i ∧ f i ≠ 0 := by
  constructor
  · intro hstrict
    by_contra hactive
    have hzero : ∀ i, eigenvalue i = 0 ∨ f i = 0 := by
      intro i
      by_cases he : eigenvalue i = 0
      · exact Or.inl he
      · right
        have hpos : 0 < eigenvalue i :=
          lt_of_le_of_ne (heigenvalue i) (Ne.symm he)
        by_contra hf
        exact hactive ⟨i, hpos, hf⟩
    have heq :=
      (finiteModeDirichletEnergy_heat_eq_iff_no_active_positive_mode
        κ t₁ t₂ eigenvalue f hκ ht heigenvalue).mpr hzero
    linarith
  · rintro ⟨i, hpos, hf⟩
    exact finiteModeDirichletEnergy_heat_strict
      κ t₁ t₂ eigenvalue f hκ ht heigenvalue
      ⟨i, hpos, hf⟩


/-- Equality in the retained finite spectral heat energy between
two strictly ordered times is characterized by the absence of any
initially active positive-eigenvalue mode inside the selected cutoff.
Modes outside the cutoff are irrelevant, even if they carry positive
spectral energy.

**Assumptions:** a finite coordinate type, a decidable selected-mode
predicate, strictly positive damping, strictly ordered times, and
nonnegative spectral values. No condition is imposed on discarded
modes or on amplitudes in the retained zero-eigenvalue sector.
-/
theorem finiteModeRetainedEnergy_heat_eq_iff_no_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) P =
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) P ↔
      ∀ i, P i → eigenvalue i = 0 ∨ f i = 0 := by
  have hretained (g : Fin n → ℝ) :
      finiteModeRetainedEnergy eigenvalue g P =
        finiteModeDirichletEnergy eigenvalue
          (finiteModeCutoff P g) := by
    classical
    simp [finiteModeRetainedEnergy, finiteModeDirichletEnergy,
      finiteModeCutoff]
  have hbase :=
    finiteModeDirichletEnergy_heat_eq_iff_no_active_positive_mode
      κ t₁ t₂ eigenvalue (finiteModeCutoff P f) hκ ht heigenvalue
  constructor
  · intro heq
    have heq' :
        finiteModeDirichletEnergy eigenvalue
            (finiteModeHeatEvolution κ t₂ eigenvalue
              (finiteModeCutoff P f)) =
          finiteModeDirichletEnergy eigenvalue
            (finiteModeHeatEvolution κ t₁ eigenvalue
              (finiteModeCutoff P f)) := by
      rw [← finiteModeHeatEvolution_commutes_cutoff
        κ t₂ eigenvalue f P,
        ← finiteModeHeatEvolution_commutes_cutoff
        κ t₁ eigenvalue f P]
      exact (hretained _).symm.trans
        (heq.trans (hretained _))
    have hzero := hbase.mp heq'
    intro i hi
    have h := hzero i
    simpa [finiteModeCutoff, hi] using h
  · intro hzero
    rw [hretained, hretained,
      finiteModeHeatEvolution_commutes_cutoff κ t₂ eigenvalue f P,
      finiteModeHeatEvolution_commutes_cutoff κ t₁ eigenvalue f P]
    apply hbase.mpr
    intro i
    by_cases hi : P i
    · simpa [finiteModeCutoff, hi] using hzero i hi
    · simp [finiteModeCutoff, hi]

/-- Strict decay of the retained finite spectral heat energy is
equivalent to the presence of at least one initially active
positive-eigenvalue mode inside the selected cutoff.

**Assumptions:** a finite coordinate type, a decidable cutoff,
strictly positive damping, strictly ordered times, and nonnegative
spectral values. No condition is imposed on discarded modes. -/
theorem finiteModeRetainedEnergy_heat_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) P <
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) P ↔
      ∃ i, P i ∧ 0 < eigenvalue i ∧ f i ≠ 0 := by
  have hle :=
    finiteModeRetainedEnergy_heat_antitone
      κ t₁ t₂ eigenvalue f P (le_of_lt hκ) heigenvalue (le_of_lt ht)
  have heq :=
    finiteModeRetainedEnergy_heat_eq_iff_no_active_positive_mode
      κ t₁ t₂ eigenvalue f P hκ ht heigenvalue
  constructor
  · intro hstrict
    by_contra hnot
    have hzero : ∀ i, P i → eigenvalue i = 0 ∨ f i = 0 := by
      intro i hi
      by_cases he : eigenvalue i = 0
      · exact Or.inl he
      · right
        have hpos : 0 < eigenvalue i :=
          lt_of_le_of_ne (heigenvalue i) (Ne.symm he)
        by_contra hf
        exact hnot ⟨i, hi, hpos, hf⟩
    have hequal := heq.mpr hzero
    linarith
  · intro hactive
    apply lt_of_le_of_ne hle
    intro hequal
    have hzero := heq.mp hequal
    obtain ⟨i, hi, hpos, hf⟩ := hactive
    rcases hzero i hi with hz | hfzero
    · linarith
    · exact hf hfzero


/-- A two-sided exponential estimate for finite heat energy when the
spectral values lie in a prescribed interval. The lower spectral bound
controls the slowest possible decay from above, while the upper
spectral bound controls the fastest possible decay from below. -/
theorem finiteModeDirichletEnergy_heat_spectral_band_bound
    {n : ℕ} (κ t μ Λ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hlower : ∀ i, μ ≤ eigenvalue i)
    (hupper : ∀ i, eigenvalue i ≤ Λ) :
    Real.exp (-2 * κ * t * Λ) *
        finiteModeDirichletEnergy eigenvalue f ≤
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) ∧
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) ≤
      Real.exp (-2 * κ * t * μ) *
        finiteModeDirichletEnergy eigenvalue f := by
  classical
  constructor
  · have hfactor :
        Real.exp (-κ * t * Λ) ^ 2 =
          Real.exp (-2 * κ * t * Λ) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    unfold finiteModeDirichletEnergy
    calc
      Real.exp (-2 * κ * t * Λ) *
          (∑ i, eigenvalue i * (f i) ^ 2) =
        ∑ i, Real.exp (-2 * κ * t * Λ) *
          (eigenvalue i * (f i) ^ 2) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i, eigenvalue i *
          (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have harg : -κ * t * Λ ≤ -κ * t * eigenvalue i := by
          have hmul := mul_le_mul_of_nonneg_left
            (hupper i) (mul_nonneg hκ ht)
          nlinarith [hmul]
        have hexp :
            Real.exp (-κ * t * Λ) ≤
              Real.exp (-κ * t * eigenvalue i) :=
          Real.exp_le_exp.mpr harg
        have hnonneg₁ : 0 ≤ Real.exp (-κ * t * Λ) := by positivity
        have hnonneg₂ :
            0 ≤ Real.exp (-κ * t * eigenvalue i) := by positivity
        have hsquare :
            (Real.exp (-κ * t * Λ)) ^ 2 ≤
              (Real.exp (-κ * t * eigenvalue i)) ^ 2 := by
          nlinarith [mul_nonneg
            (sub_nonneg.mpr hexp)
            (add_nonneg hnonneg₁ hnonneg₂)]
        have hweighted := mul_le_mul_of_nonneg_left
          hsquare (heigenvalue i)
        have hfield := mul_le_mul_of_nonneg_right
          hweighted (sq_nonneg (f i))
        calc
          Real.exp (-2 * κ * t * Λ) *
              (eigenvalue i * (f i) ^ 2) =
            (eigenvalue i *
              (Real.exp (-κ * t * Λ)) ^ 2) * (f i) ^ 2 := by
                rw [← hfactor]
                ring
          _ ≤ (eigenvalue i *
              (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
              (f i) ^ 2 := hfield
          _ = eigenvalue i *
              (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 := by
                ring
  · have hupperBound :=
      finiteModeDiscardedTailEnergy_heat_gap_bound
        κ t μ eigenvalue f (P := fun _ => False)
        hκ ht heigenvalue
        (by intro i hi; exact hlower i)
    simpa [finiteModeDiscardedTailEnergy, finiteModeDirichletEnergy]
      using hupperBound


/-- A two-sided exponential estimate for the heat energy retained
by an arbitrary selected finite set of spectral modes. Only the
eigenvalues inside the selected set need to lie in the prescribed
spectral interval; discarded modes may have arbitrary spectral values.

**Assumptions:** a finite coordinate type, a decidable selected-mode
predicate, nonnegative damping and time, nonnegative eigenvalues on
all modes, and lower and upper spectral bounds on selected modes.
No restriction is imposed on discarded-mode eigenvalues beyond
nonnegativity. -/
theorem finiteModeRetainedEnergy_heat_spectral_band_bound
    {n : ℕ} (κ t μ Λ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hlower : ∀ i, P i → μ ≤ eigenvalue i)
    (hupper : ∀ i, P i → eigenvalue i ≤ Λ) :
    Real.exp (-2 * κ * t * Λ) *
        finiteModeRetainedEnergy eigenvalue f P ≤
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) P ∧
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) P ≤
      Real.exp (-2 * κ * t * μ) *
        finiteModeRetainedEnergy eigenvalue f P := by
  classical
  constructor
  · have hfactor :
        Real.exp (-κ * t * Λ) ^ 2 =
          Real.exp (-2 * κ * t * Λ) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    unfold finiteModeRetainedEnergy
    calc
      Real.exp (-2 * κ * t * Λ) *
          (∑ i, if P i then eigenvalue i * (f i) ^ 2 else 0) =
        ∑ i, Real.exp (-2 * κ * t * Λ) *
          (if P i then eigenvalue i * (f i) ^ 2 else 0) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i, if P i then
          eigenvalue i *
            (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2
          else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hP : P i
        · simp only [if_pos hP]
          have harg : -κ * t * Λ ≤ -κ * t * eigenvalue i := by
            have hmul := mul_le_mul_of_nonneg_left
              (hupper i hP) (mul_nonneg hκ ht)
            nlinarith [hmul]
          have hexp :
              Real.exp (-κ * t * Λ) ≤
                Real.exp (-κ * t * eigenvalue i) :=
            Real.exp_le_exp.mpr harg
          have hnonneg₁ :
              0 ≤ Real.exp (-κ * t * Λ) := by positivity
          have hnonneg₂ :
              0 ≤ Real.exp (-κ * t * eigenvalue i) := by positivity
          have hsquare :
              (Real.exp (-κ * t * Λ)) ^ 2 ≤
                (Real.exp (-κ * t * eigenvalue i)) ^ 2 := by
            nlinarith [mul_nonneg
              (sub_nonneg.mpr hexp)
              (add_nonneg hnonneg₁ hnonneg₂)]
          have hweighted := mul_le_mul_of_nonneg_left
            hsquare (heigenvalue i)
          have hfield := mul_le_mul_of_nonneg_right
            hweighted (sq_nonneg (f i))
          calc
            Real.exp (-2 * κ * t * Λ) *
                (eigenvalue i * (f i) ^ 2) =
              (eigenvalue i *
                (Real.exp (-κ * t * Λ)) ^ 2) * (f i) ^ 2 := by
                  rw [← hfactor]
                  ring
            _ ≤ (eigenvalue i *
                (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
                (f i) ^ 2 := hfield
            _ = eigenvalue i *
                (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 := by
                  ring
        · simp [hP]
  · have hfactor :
        Real.exp (-κ * t * μ) ^ 2 =
          Real.exp (-2 * κ * t * μ) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    unfold finiteModeRetainedEnergy
    calc
      (∑ i, if P i then
          eigenvalue i *
            (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2
          else 0) ≤
        ∑ i, Real.exp (-2 * κ * t * μ) *
          (if P i then eigenvalue i * (f i) ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hP : P i
        · simp only [if_pos hP]
          have harg : -κ * t * eigenvalue i ≤ -κ * t * μ := by
            have hmul := mul_le_mul_of_nonneg_left
              (hlower i hP) (mul_nonneg hκ ht)
            nlinarith [hmul]
          have hexp :
              Real.exp (-κ * t * eigenvalue i) ≤
                Real.exp (-κ * t * μ) :=
            Real.exp_le_exp.mpr harg
          have hsquare :
              (Real.exp (-κ * t * eigenvalue i)) ^ 2 ≤
                (Real.exp (-κ * t * μ)) ^ 2 := by
            have hnonneg₁ :
                0 ≤ Real.exp (-κ * t * eigenvalue i) := by positivity
            have hnonneg₂ :
                0 ≤ Real.exp (-κ * t * μ) := by positivity
            nlinarith [mul_nonneg
              (sub_nonneg.mpr hexp)
              (add_nonneg hnonneg₁ hnonneg₂)]
          have hweighted := mul_le_mul_of_nonneg_left
            hsquare (heigenvalue i)
          have hfield := mul_le_mul_of_nonneg_right
            hweighted (sq_nonneg (f i))
          calc
            eigenvalue i *
                (Real.exp (-κ * t * eigenvalue i) * f i) ^ 2 =
              (eigenvalue i *
                (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
                (f i) ^ 2 := by ring
            _ ≤ (eigenvalue i *
                (Real.exp (-κ * t * μ)) ^ 2) *
                (f i) ^ 2 := hfield
            _ = Real.exp (-2 * κ * t * μ) *
                (eigenvalue i * (f i) ^ 2) := by
                  rw [← hfactor]
                  ring
        · simp [hP]
      _ = Real.exp (-2 * κ * t * μ) *
          (∑ i, if P i then eigenvalue i * (f i) ^ 2 else 0) := by
            rw [Finset.mul_sum]


/-- The forcing-stability estimate for the finite skew-coupling
implicit-midpoint resolvent is an equality exactly when the step is
zero or the coupling annihilates the difference of the two solution
states. This identifies precisely when the nonexpansive estimate is
sharp. -/
theorem finiteModeCoupling_implicitMidpoint_resolvent_forcing_stability_eq_iff
    {n : ℕ} (z₁ z₂ b₁ b₂ : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i)
    (hsolve₁ : ∀ i, z₁ i - (τ / 2) * finiteModeCoupling V z₁ i = b₁ i)
    (hsolve₂ : ∀ i, z₂ i - (τ / 2) * finiteModeCoupling V z₂ i = b₂ i) :
    (∑ i : Fin n, (z₁ i - z₂ i) ^ 2) =
      ∑ i : Fin n, (b₁ i - b₂ i) ^ 2 ↔
      τ = 0 ∨ ∀ i, finiteModeCoupling V (z₁ - z₂) i = 0 := by
  have henergy :=
    finiteModeCoupling_implicitMidpoint_resolvent_forcing_energy_eq
      z₁ z₂ b₁ b₂ V τ hskew hsolve₁ hsolve₂
  constructor
  · intro heq
    by_cases hτ : τ = 0
    · exact Or.inl hτ
    · right
      have hdefect :
          (τ ^ 2 / 4) *
            (∑ i : Fin n,
              (finiteModeCoupling V (z₁ - z₂) i) ^ 2) = 0 := by
        linarith [henergy, heq]
      have hτpos : 0 < τ ^ 2 / 4 := by
        positivity
      have hsum :
          (∑ i : Fin n,
            (finiteModeCoupling V (z₁ - z₂) i) ^ 2) = 0 :=
        (mul_eq_zero.mp hdefect).resolve_left (ne_of_gt hτpos)
      intro i
      have hle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun j : Fin n =>
          (finiteModeCoupling V (z₁ - z₂) j) ^ 2)
        (fun j hj => sq_nonneg _)
        (Finset.mem_univ i)
      have hsq :
          (finiteModeCoupling V (z₁ - z₂) i) ^ 2 = 0 := by
        exact le_antisymm (by simpa [hsum] using hle) (sq_nonneg _)
      exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
  · intro hsharp
    rw [henergy]
    rcases hsharp with hτ | hV
    · simp [hτ]
    · have hsum :
          (∑ i : Fin n,
            (finiteModeCoupling V (z₁ - z₂) i) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [hV i]
      rw [hsum]
      ring


/--
The finite diagonal heat evolution satisfies its coordinatewise
infinitesimal generator equation. Each spectral coordinate evolves
with instantaneous rate equal to minus the damping coefficient times
its spectral value and current amplitude.

**Assumptions:** a finite coordinate type, arbitrary real damping and
time, arbitrary real spectral values, and arbitrary initial data.
No positivity, spectral-gap, or time-sign restriction is required.
-/
theorem finiteModeHeatEvolution_hasDerivAt
    {n : ℕ} (κ t : ℝ) (eigenvalue f : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun u : ℝ => finiteModeHeatEvolution κ u eigenvalue f i)
      (-κ * eigenvalue i *
        finiteModeHeatEvolution κ t eigenvalue f i) t := by
  have harg :
      HasDerivAt (fun u : ℝ => -κ * u * eigenvalue i)
        (-κ * eigenvalue i) t := by
    have h := (hasDerivAt_id t).const_mul (-κ * eigenvalue i)
    convert h using 1
    · ext u; simp; ring
    · ring
  have hexp := (Real.hasDerivAt_exp _).comp t harg
  have hmul := hexp.mul_const (f i)
  convert hmul using 1 <;> simp [finiteModeHeatEvolution] <;> ring


/-- Finite diagonal Schrödinger evolution generated by a real
self-adjoint spectral operator. The time parameter is complex here so
the coordinate generator equation is stated as a direct holomorphic
identity; restricting the parameter to real time gives the usual
unitary Schrödinger orbit.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, and arbitrary complex initial amplitudes. The generator is
diagonal with real entries, hence self-adjoint. No spectral positivity,
nonzero eigenvalue, or initial-state normalization is required.
-/
noncomputable def finiteDiagonalSchrodingerEvolution {n : ℕ}
    (z : ℂ) (eigenvalue : Fin n → ℝ) (f : Fin n → ℂ) :
    Fin n → ℂ :=
  fun i => Complex.exp (z * (-Complex.I * (eigenvalue i : ℂ))) * f i

/-- Each coordinate of the finite diagonal Schrödinger evolution
satisfies its generator equation exactly: the derivative is the
generator coefficient times the current coordinate amplitude. -/
theorem finiteDiagonalSchrodingerEvolution_hasDerivAt
    {n : ℕ} (z : ℂ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) (i : Fin n) :
    HasDerivAt
      (fun u : ℂ => finiteDiagonalSchrodingerEvolution u eigenvalue f i)
      ((-Complex.I * (eigenvalue i : ℂ)) *
        finiteDiagonalSchrodingerEvolution z eigenvalue f i) z := by
  have harg :
      HasDerivAt
        (fun u : ℂ => u * (-Complex.I * (eigenvalue i : ℂ)))
        (-Complex.I * (eigenvalue i : ℂ)) z := by
    have h := (hasDerivAt_id z).const_mul
      (-Complex.I * (eigenvalue i : ℂ))
    convert h using 1
    · ext u; simp; ring
    · simp
  have hexp :=
    (Complex.hasDerivAt_exp
      (z * (-Complex.I * (eigenvalue i : ℂ)))).comp z harg
  have hmul := hexp.mul_const (f i)
  convert hmul using 1 <;>
    simp [finiteDiagonalSchrodingerEvolution] <;> ring


/-- Additive-time composition law for the finite diagonal
Schrödinger evolution. Evolving an arbitrary amplitude family by
complex time w and then by complex time z is exactly one evolution
by z + w. Thus the diagonal evolution is a representation of the
additive complex-time parameter, coordinate by coordinate.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, arbitrary complex initial amplitudes, and arbitrary complex
times z and w. No spectral positivity, nonzero-mode, or
normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_add
    {n : ℕ} (z w : ℂ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) :
    finiteDiagonalSchrodingerEvolution z eigenvalue
        (finiteDiagonalSchrodingerEvolution w eigenvalue f) =
      finiteDiagonalSchrodingerEvolution (z + w) eigenvalue f := by
  funext i
  simp only [finiteDiagonalSchrodingerEvolution]
  calc
    Complex.exp (z * (-Complex.I * (eigenvalue i : ℂ))) *
        (Complex.exp (w * (-Complex.I * (eigenvalue i : ℂ))) * f i) =
      (Complex.exp (z * (-Complex.I * (eigenvalue i : ℂ))) *
        Complex.exp (w * (-Complex.I * (eigenvalue i : ℂ)))) * f i := by
          ring
    _ = Complex.exp
        (z * (-Complex.I * (eigenvalue i : ℂ)) +
          w * (-Complex.I * (eigenvalue i : ℂ))) * f i := by
          rw [← Complex.exp_add]
    _ = Complex.exp
        ((z + w) * (-Complex.I * (eigenvalue i : ℂ))) * f i := by
          congr 1
          ring





/-- The finite diagonal Schrödinger evolution is bijective for every
complex time. Its inverse is the evolution at the opposite time,
by the additive-time composition law.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, and an arbitrary complex time. No spectral
nondegeneracy, positivity, or normalization condition is required. -/
theorem finiteDiagonalSchrodingerEvolution_bijective
    {n : ℕ} (z : ℂ) (eigenvalue : Fin n → ℝ) :
    Function.Bijective
      (fun f : Fin n → ℂ =>
        finiteDiagonalSchrodingerEvolution z eigenvalue f) := by
  have hzero : ∀ u : Fin n → ℂ,
      finiteDiagonalSchrodingerEvolution 0 eigenvalue u = u := by
    intro u
    funext i
    simp [finiteDiagonalSchrodingerEvolution]
  constructor
  · intro f g hfg
    have hcancel :=
      congrArg
        (fun u : Fin n → ℂ =>
          finiteDiagonalSchrodingerEvolution (-z) eigenvalue u) hfg
    simp only [] at hcancel
    rw [finiteDiagonalSchrodingerEvolution_add,
      finiteDiagonalSchrodingerEvolution_add] at hcancel
    simpa [hzero] using hcancel
  · intro g
    refine ⟨finiteDiagonalSchrodingerEvolution (-z) eigenvalue g, ?_⟩
    show finiteDiagonalSchrodingerEvolution z eigenvalue
        (finiteDiagonalSchrodingerEvolution (-z) eigenvalue g) = g
    rw [finiteDiagonalSchrodingerEvolution_add]
    simpa [hzero]
@[simp]
theorem finiteModeCouplingImplicitMidpointResolventMap_apply
    {n : ℕ} (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    finiteModeCouplingImplicitMidpointResolventMap V τ y i =
      y i - (τ / 2) * finiteModeCoupling V y i := by
  simp [finiteModeCouplingImplicitMidpointResolventMap,
    finiteModeCouplingLinearMap]

/-- Skew-symmetry makes the finite implicit-midpoint resolvent
injective for every real step size. The proof reduces a vector in its
kernel to a zero-initial-state midpoint update and applies the
previously established uniqueness theorem. -/
theorem finiteModeCouplingImplicitMidpointResolventMap_injective
    {n : ℕ} (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i) :
    Function.Injective
      (finiteModeCouplingImplicitMidpointResolventMap V τ) := by
  intro y z hyz
  have hzero :
      finiteModeCouplingImplicitMidpointResolventMap V τ (y - z) = 0 := by
    rw [map_sub, hyz, sub_self]
  have hcoord (i : Fin n) :
      (y i - z i) - (τ / 2) *
        finiteModeCoupling V (fun j => y j - z j) i = 0 := by
    have hi := congrFun hzero i
    simpa [finiteModeCouplingImplicitMidpointResolventMap,
      finiteModeCouplingLinearMap] using hi
  have hscale (i : Fin n) :
      (τ / 2) * finiteModeCoupling V (fun j => y j - z j) i =
        τ * finiteModeCoupling V (fun j => (y j - z j) / 2) i := by
    unfold finiteModeCoupling
    calc
      (τ / 2) * (∑ j, V i j * (y j - z j)) =
          ∑ j, (τ / 2) * (V i j * (y j - z j)) := by
            rw [Finset.mul_sum]
      _ = ∑ j, τ * (V i j * ((y j - z j) / 2)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = τ * (∑ j, V i j * ((y j - z j) / 2)) := by
            rw [Finset.mul_sum]
  have hstep : ∀ i,
      (y i - z i) - (0 : ℝ) =
        τ * finiteModeCoupling V
          (fun j => ((y j - z j) + 0) / 2) i := by
    intro i
    rw [sub_zero]
    simp only [add_zero]
    rw [← hscale i]
    linarith [hcoord i]
  have hzeroStep : ∀ i,
      (0 : ℝ) - 0 =
        τ * finiteModeCoupling V (fun _ => ((0 : ℝ) + 0) / 2) i := by
    intro i
    simp [finiteModeCoupling]
  have hEq := finiteModeCoupling_implicitMidpoint_unique
    (x := fun _ : Fin n => (0 : ℝ))
    (xNext := y - z) (yNext := fun _ : Fin n => (0 : ℝ))
    V τ hskew hstep hzeroStep
  have hdiff : y - z = 0 := by
    simpa using hEq
  funext i
  have hi := congrFun hdiff i
  exact sub_eq_zero.mp hi

/-- Every finite implicit-midpoint equation generated by a
skew-symmetric real mode-coupling matrix has a solution, for every
initial state and every real step size. No spectral block assumption,
positivity condition, or step-size restriction is needed. -/
theorem finiteModeCoupling_implicitMidpoint_exists
    {n : ℕ} (x : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i) :
    ∃ xNext : Fin n → ℝ, ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i := by
  have hsurj : Function.Surjective
      (finiteModeCouplingImplicitMidpointResolventMap V τ) :=
    LinearMap.injective_iff_surjective.mp
      (finiteModeCouplingImplicitMidpointResolventMap_injective
        V τ hskew)
  let rhs : Fin n → ℝ :=
    fun i => x i + (τ / 2) * finiteModeCoupling V x i
  obtain ⟨xNext, hxNext⟩ := hsurj rhs
  refine ⟨xNext, ?_⟩
  intro i
  have hcoord :
      xNext i - (τ / 2) * finiteModeCoupling V xNext i =
        x i + (τ / 2) * finiteModeCoupling V x i := by
    have hi := congrFun hxNext i
    simpa [rhs] using hi
  have hmid :
      finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i =
        (finiteModeCoupling V xNext i +
          finiteModeCoupling V x i) / 2 := by
    unfold finiteModeCoupling
    calc
      (∑ j, V i j * ((xNext j + x j) / 2)) =
          ∑ j, (V i j * xNext j + V i j * x j) / 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j, (V i j * xNext j + V i j * x j)) / 2 := by
            rw [Finset.sum_div]
      _ = ((∑ j, V i j * xNext j) +
          (∑ j, V i j * x j)) / 2 := by
            rw [Finset.sum_add_distrib]
  calc
    xNext i - x i =
        (τ / 2) *
          (finiteModeCoupling V xNext i +
            finiteModeCoupling V x i) := by
              linarith [hcoord]
    _ = τ * finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i := by
            rw [hmid]
            ring

/-- The finite skew-coupled implicit-midpoint update is well-posed:
for every initial state and every real step size there exists exactly
one next state satisfying the midpoint equation. This is a
finite-dimensional discrete-time existence-and-uniqueness result;
it makes no continuum evolution claim. -/
theorem finiteModeCoupling_implicitMidpoint_existsUnique
    {n : ℕ} (x : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hskew : ∀ i j, V i j = -V j i) :
    ∃! xNext : Fin n → ℝ, ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V
          (fun j => (xNext j + x j) / 2) i := by
  obtain ⟨xNext, hxNext⟩ :=
    finiteModeCoupling_implicitMidpoint_exists x V τ hskew
  refine ⟨xNext, hxNext, ?_⟩
  intro y hy
  exact (finiteModeCoupling_implicitMidpoint_unique
    x xNext y V τ hskew hxNext hy).symm


/--
A finite mode coupling commutes with the diagonal heat evolution
for every damping coefficient and time if and only if it has no
matrix entries between modes with distinct spectral values. Coupling
inside a degenerate eigenspace is unrestricted.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, and an arbitrary real coupling matrix. No symmetry,
positivity, or nondegeneracy assumption is required.
-/
theorem finiteModeCoupling_commutes_heatEvolution_iff_block_diagonal
    {n : ℕ} (eigenvalue : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) :
    (∀ κ t (x : Fin n → ℝ),
      finiteModeHeatEvolution κ t eigenvalue
          (finiteModeCoupling V x) =
        finiteModeCoupling V
          (finiteModeHeatEvolution κ t eigenvalue x)) ↔
    (∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0) := by
  constructor
  · intro hcomm i j hij
    let e : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hcoord := congrFun (hcomm 1 1 e) i
    simp [finiteModeHeatEvolution, finiteModeCoupling, e] at hcoord
    have hexp : Real.exp (-eigenvalue i) ≠
        Real.exp (-eigenvalue j) := by
      intro he
      apply hij
      have harg := Real.exp_injective he
      linarith
    have hmul :
        (Real.exp (-eigenvalue i) -
          Real.exp (-eigenvalue j)) * V i j = 0 := by
      nlinarith [hcoord]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr hexp)
  · intro hblock κ t x
    funext i
    simp only [finiteModeHeatEvolution, finiteModeCoupling]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases heq : eigenvalue i = eigenvalue j
    · rw [heq]
      ring
    · simp [hblock i j heq]


/--
For any fixed heat-evolution parameter with nonzero product of
-damping and time, commutation with that single diagonal heat map
already characterizes block diagonality of a finite mode coupling.
Thus the all-parameter commutation criterion can be tested at one
nontrivial evolution step.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values and coupling matrix, and a fixed pair of real parameters whose
product is nonzero. No symmetry, positivity, or spectral
nondegeneracy assumption is required.
-/
theorem finiteModeCoupling_commutes_heatEvolution_at_nonzero_time_iff_block_diagonal
    {n : ℕ} (κ t : ℝ) (eigenvalue : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (hκt : κ * t ≠ 0) :
    (∀ x : Fin n → ℝ,
      finiteModeHeatEvolution κ t eigenvalue
          (finiteModeCoupling V x) =
        finiteModeCoupling V
          (finiteModeHeatEvolution κ t eigenvalue x)) ↔
    (∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0) := by
  constructor
  · intro hcomm i j hij
    let e : Fin n → ℝ := fun k => if k = j then 1 else 0
    have hcoord := congrFun (hcomm e) i
    simp [finiteModeHeatEvolution, finiteModeCoupling, e] at hcoord
    have hexp :
        Real.exp (-(κ * t * eigenvalue i)) ≠
          Real.exp (-(κ * t * eigenvalue j)) := by
      intro he
      have hargs := Real.exp_injective he
      have hscalar :
          κ * t * (eigenvalue i - eigenvalue j) = 0 := by
        nlinarith [hargs]
      have heq : eigenvalue i = eigenvalue j := by
        have hdiff := (mul_eq_zero.mp hscalar).resolve_left hκt
        linarith
      exact hij heq
    have hmul :
        (Real.exp (-(κ * t * eigenvalue i)) -
          Real.exp (-(κ * t * eigenvalue j))) * V i j = 0 := by
      nlinarith [hcoord]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr hexp)
  · intro hblock x
    funext i
    simp only [finiteModeHeatEvolution, finiteModeCoupling]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases heq : eigenvalue i = eigenvalue j
    · rw [heq]
      ring
    · simp [hblock i j heq]



/-- An implicit-midpoint coupling that is skew and block diagonal
across distinct spectral values conserves the energy of any cutoff
that is a union of complete spectral eigenspaces. The cutoff need not
be a single eigenspace, and no positivity or step-size restriction is
required.

**Assumptions:** finite coordinates, a skew-symmetric coupling matrix,
vanishing coupling entries between unequal spectral values, a cutoff
predicate constant on equal-eigenvalue classes, and the stated
implicit-midpoint update equation. -/
theorem finiteModeCoupling_implicitMidpoint_retained_energy_eq
    {n : ℕ} (eigenvalue x xNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hskew : ∀ i j, V i j = -V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hsaturated : ∀ i j, eigenvalue i = eigenvalue j → (P i ↔ P j))
    (hstep : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i) :
    finiteModeRetainedEnergy eigenvalue xNext P =
      finiteModeRetainedEnergy eigenvalue x P := by
  classical
  have hflux : ∀ i, P i →
      finiteModeCoupling V
        (fun j => if P j then 0 else (xNext j + x j) / 2) i = 0 := by
    intro i hi
    unfold finiteModeCoupling
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hpj : P j
    · simp [hpj]
    · have hne : eigenvalue i ≠ eigenvalue j := by
        intro heq
        exact hpj ((hsaturated i j heq).mp hi)
      simp [hpj, hblock i j hne]
  obtain ⟨hretained, _⟩ :=
    finiteModeCoupling_implicitMidpoint_cutoff_energy_exchange
      eigenvalue x xNext V τ P hskew hblock hstep
  have hfluxsum :
      (∑ i, if P i then
        eigenvalue i * ((xNext i + x i) / 2) *
          finiteModeCoupling V
            (fun j => if P j then 0 else (xNext j + x j) / 2) i
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hpi : P i
    · simp [hpi, hflux i hpi]
    · simp [hpi]
  rw [hfluxsum] at hretained
  linarith


/-- The decrease of finite spectral energy over any heat-evolution
interval splits exactly into the decrease of the retained sector and
the decrease of the discarded tail. This is an interval form of the
spectral energy ledger, so it applies after an arbitrary earlier
evolution time, not only from the initial state.

**Assumptions:** a finite coordinate set, arbitrary real spectral
values and amplitudes, arbitrary real damping and interval endpoints,
and a decidable mode-selection predicate. No positivity or time-order
assumption is required for the exact identity. -/
theorem finiteModeHeatEnergy_interval_loss_eq_retained_add_discarded
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) -
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ (s + t) eigenvalue f) =
      (finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) P -
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ (s + t) eigenvalue f) P) +
      (finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) P -
        finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ (s + t) eigenvalue f) P) := by
  rw [finiteModeDirichletEnergy_eq_retained_add_tail
        eigenvalue (finiteModeHeatEvolution κ s eigenvalue f) P,
      finiteModeDirichletEnergy_eq_retained_add_tail
        eigenvalue (finiteModeHeatEvolution κ (s + t) eigenvalue f) P]
  ring


/-- Over a strictly positive heat interval, the total finite spectral
energy loss is strict exactly when at least one initially nonzero
mode has positive spectral value. This interval formulation identifies
the precise modes responsible for dissipation after any starting time.

**Assumptions:** a finite coordinate type, strictly positive damping
and interval length, and nonnegative spectral values. No spectral-gap
or cutoff assumption is required. -/
theorem finiteModeHeatEnergy_interval_loss_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : 0 < t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    0 <
      finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) -
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ (s + t) eigenvalue f) ↔
      ∃ i, 0 < eigenvalue i ∧ f i ≠ 0 := by
  have hstrict :=
    finiteModeDirichletEnergy_heat_strict_iff_exists_active_positive_mode
      κ s (s + t) eigenvalue f hκ (by linarith) heigenvalue
  simpa only [sub_pos] using hstrict


/-- The retained spectral energy loses a strictly positive amount over
an arbitrary positive heat interval exactly when the retained sector
contains an initially active mode with positive spectral value. This
interval criterion is independent of the starting time.

**Assumptions:** finite coordinates, a decidable mode-selection
predicate, positive damping and interval length, and nonnegative
spectral values. No condition is imposed on discarded modes. -/
theorem finiteModeRetainedEnergy_heat_interval_loss_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : 0 < t)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    0 <
      finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) P -
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ (s + t) eigenvalue f) P ↔
      ∃ i, P i ∧ 0 < eigenvalue i ∧ f i ≠ 0 := by
  have hstrict :=
    finiteModeRetainedEnergy_heat_strict_iff_exists_active_positive_mode
      κ 0 t eigenvalue (finiteModeHeatEvolution κ s eigenvalue f) P
      hκ (by linarith) heigenvalue
  have hcomp :
      finiteModeHeatEvolution κ t eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) =
        finiteModeHeatEvolution κ (s + t) eigenvalue f := by
    rw [finiteModeHeatEvolution_semigroup, add_comm t s]
  have hzero_time :
      finiteModeHeatEvolution κ 0 eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) =
        finiteModeHeatEvolution κ s eigenvalue f := by
    funext i
    simp [finiteModeHeatEvolution]
  simpa [sub_pos, hcomp, hzero_time, finiteModeHeatEvolution] using hstrict



/-- A finite sequence of skew, spectrally block-diagonal
implicit-midpoint updates preserves the energy of every cutoff that
is a union of complete eigenspaces. This extends the one-step
conservation law to an arbitrary finite horizon, without requiring
the intermediate states to be defined by a particular solver.

**Assumptions:** a finite coordinate set, a skew-symmetric coupling
matrix, vanishing coupling between unequal spectral values, a cutoff
predicate constant on equal-eigenvalue classes, and the midpoint
equation at every step of the finite trajectory. -/
theorem finiteModeCoupling_implicitMidpoint_retained_energy_iterate_eq
    {n : ℕ} (N : ℕ) (eigenvalue : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hskew : ∀ i j, V i j = -V j i)
    (hblock : ∀ i j, eigenvalue i ≠ eigenvalue j → V i j = 0)
    (hsaturated : ∀ i j, eigenvalue i = eigenvalue j → (P i ↔ P j))
    (hstep : ∀ k, k < N → ∀ i,
      x (k + 1) i - x k i =
        τ * finiteModeCoupling V
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    finiteModeRetainedEnergy eigenvalue (x N) P =
      finiteModeRetainedEnergy eigenvalue (x 0) P := by
  induction N with
  | zero =>
      rfl
  | succ N ih =>
      have hlast :
          finiteModeRetainedEnergy eigenvalue (x (N + 1)) P =
            finiteModeRetainedEnergy eigenvalue (x N) P :=
        finiteModeCoupling_implicitMidpoint_retained_energy_eq
          eigenvalue (x N) (x (N + 1)) V τ P
          hskew hblock hsaturated (hstep N (Nat.lt_succ_self N))
      have hprev :
          finiteModeRetainedEnergy eigenvalue (x N) P =
            finiteModeRetainedEnergy eigenvalue (x 0) P :=
        ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self N)))
      exact hlast.trans hprev


/-- A finite sequence of skew, spectrally block-diagonal implicit-midpoint
updates preserves every saturated retained energy even when the coupling
matrix and step size vary from one update to the next.

**Assumptions:** a finite coordinate set, a fixed real spectral-value map,
a finite trajectory, and at every step a skew-symmetric coupling matrix
with no entries between distinct spectral values; the retained predicate
is constant on each equal-eigenvalue class. Each step satisfies its own
implicit-midpoint equation. -/
theorem finiteModeCoupling_implicitMidpoint_retained_energy_varying_iterate_eq
    {n : ℕ} (N : ℕ) (eigenvalue : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ) (τ : ℕ → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hskew : ∀ k i j, V k i j = -V k j i)
    (hblock : ∀ k i j, eigenvalue i ≠ eigenvalue j → V k i j = 0)
    (hsaturated : ∀ i j, eigenvalue i = eigenvalue j → (P i ↔ P j))
    (hstep : ∀ k, k < N → ∀ i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    finiteModeRetainedEnergy eigenvalue (x N) P =
      finiteModeRetainedEnergy eigenvalue (x 0) P := by
  induction N with
  | zero =>
      rfl
  | succ N ih =>
      have hlast :
          finiteModeRetainedEnergy eigenvalue (x (N + 1)) P =
            finiteModeRetainedEnergy eigenvalue (x N) P :=
        finiteModeCoupling_implicitMidpoint_retained_energy_eq
          eigenvalue (x N) (x (N + 1)) (V N) (τ N) P
          (hskew N) (hblock N) hsaturated
          (hstep N (Nat.lt_succ_self N))
      have hprev :
          finiteModeRetainedEnergy eigenvalue (x N) P =
            finiteModeRetainedEnergy eigenvalue (x 0) P :=
        ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self N)))
      exact hlast.trans hprev


/-- Exact modal decomposition of the finite heat-energy loss.
The energy dissipated between two arbitrary times is the sum of the
individual spectral-mode losses, with each term written explicitly
using the squared exponential multiplier.

**Assumptions:** a finite coordinate type and arbitrary real damping,
times, spectral values, and initial amplitudes. The identity is
algebraic and requires no positivity or time-order assumptions. -/
theorem finiteModeDirichletEnergy_heat_loss_eq_modal_sum
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) -
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) =
      ∑ i, eigenvalue i *
        ((Real.exp (-κ * s * eigenvalue i)) ^ 2 -
          (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
        (f i) ^ 2 := by
  unfold finiteModeDirichletEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteModeHeatEvolution, mul_pow]
  ring


/-- Additive cocycle law for finite spectral heat-energy dissipation.
For any three times, the energy lost between the first and last time
is exactly the sum of the losses on the two adjacent intervals. The
identity does not require the times to be ordered or the damping and
spectral values to have a particular sign.

**Assumptions:** a finite coordinate type and arbitrary real damping,
three real times, spectral values, and initial amplitudes. -/
theorem finiteModeDirichletEnergy_heat_loss_cocycle
    {n : ℕ} (κ s t u : ℝ) (eigenvalue f : Fin n → ℝ) :
    (finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) -
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ u eigenvalue f)) =
      (finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) -
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f)) +
      (finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f) -
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f)) := by
  ring


/-- Exact interval factorization of finite spectral heat-energy loss.
Each mode's contribution separates into its energy at the initial time
and the relative dissipation over the elapsed interval. No sign
restriction on the spectral values, damping, or times is required.

**Assumptions:** a finite coordinate type and arbitrary real damping,
initial time, interval length, spectral values, and amplitudes. -/
theorem finiteModeDirichletEnergy_heat_interval_loss_factorization
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) -
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ (s + t) eigenvalue f) =
      ∑ i, eigenvalue i *
        (Real.exp (-κ * s * eigenvalue i)) ^ 2 *
        (1 - (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
        (f i) ^ 2 := by
  rw [finiteModeDirichletEnergy_heat_loss_eq_modal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hexp :
      Real.exp (-κ * (s + t) * eigenvalue i) =
        Real.exp (-κ * s * eigenvalue i) *
          Real.exp (-κ * t * eigenvalue i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring


/-- Characterizes when the signed finite spectral energy is nonincreasing
for every initial profile and every forward time interval. Either the
damping is nonnegative, or the entire spectrum is zero (the latter makes
the energy identically zero). No sign restriction on individual spectral
values is needed.

**Assumptions:** a finite coordinate type and an arbitrary real damping
coefficient and real spectral-value map. -/
theorem finiteModeDirichletEnergy_heat_monotone_all_profiles_iff
    {n : ℕ} (κ : ℝ) (eigenvalue : Fin n → ℝ) :
    (∀ (f : Fin n → ℝ) (s t : ℝ), s ≤ t →
      finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f) ≤
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f)) ↔
      0 ≤ κ ∨ ∀ i, eigenvalue i = 0 := by
  constructor
  · intro hmono
    by_cases hκ : 0 ≤ κ
    · exact Or.inl hκ
    · right
      intro i
      by_contra hne
      have hκneg : κ < 0 := lt_of_not_ge hκ
      let g : Fin n → ℝ := fun j => if j = i then 1 else 0
      have hzero :
          finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ 0 eigenvalue g) =
            eigenvalue i := by
        simp [finiteModeDirichletEnergy, finiteModeHeatEvolution, g]
      have hone :
          finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ 1 eigenvalue g) =
            eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
        simp [finiteModeDirichletEnergy, finiteModeHeatEvolution, g]
      have hbad := hmono g 0 1 (by norm_num)
      rw [hzero, hone] at hbad
      by_cases heigpos : 0 < eigenvalue i
      · have harg : 0 < -κ * eigenvalue i :=
          mul_pos (neg_pos.mpr hκneg) heigpos
        have hexp : 1 < Real.exp (-κ * eigenvalue i) := by
          simpa using (Real.exp_lt_exp.mpr harg)
        have hsquare : 1 < (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          have hpos : 0 < Real.exp (-κ * eigenvalue i) :=
            Real.exp_pos _
          nlinarith
        have hgain :
            eigenvalue i <
              eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          simpa using (mul_lt_mul_of_pos_left hsquare heigpos)
        linarith
      · have heigle : eigenvalue i ≤ 0 := le_of_not_gt heigpos
        have heigneg : eigenvalue i < 0 :=
          lt_of_le_of_ne heigle hne
        have harg : -κ * eigenvalue i < 0 :=
          mul_neg_of_pos_of_neg (neg_pos.mpr hκneg) heigneg
        have hexp : Real.exp (-κ * eigenvalue i) < 1 := by
          simpa using (Real.exp_lt_exp.mpr harg)
        have hsquare :
            (Real.exp (-κ * eigenvalue i)) ^ 2 < 1 := by
          have hpos : 0 < Real.exp (-κ * eigenvalue i) :=
            Real.exp_pos _
          nlinarith
        have hgain :
            eigenvalue i <
              eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          nlinarith [mul_lt_mul_of_neg_left hsquare heigneg]
        linarith
  · rintro (hκ | hzero) f s t hst
    · exact finiteModeDirichletEnergy_heat_antitone_all_spectral_values
        κ s t eigenvalue f hκ hst
    · have hleft :
          finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ t eigenvalue f) = 0 := by
        simp [finiteModeDirichletEnergy, hzero]
      have hright :
          finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ s eigenvalue f) = 0 := by
        simp [finiteModeDirichletEnergy, hzero]
      rw [hleft, hright]



/-- Strict decay of the signed finite spectral heat energy is
equivalent to the presence of an initially active mode with any
nonzero spectral value. Positive and negative spectral values both
contribute strictly positive energy loss, although their signed
energies evolve in opposite directions.

**Assumptions:** a finite coordinate type, strictly positive damping,
strictly ordered times, arbitrary real spectral values with no sign
restriction, and arbitrary initial amplitudes. -/
theorem finiteModeDirichletEnergy_heat_strict_iff_exists_active_nonzero_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (hκ : 0 < κ) (ht : t₁ < t₂) :
    finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) <
      finiteModeDirichletEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) ↔
      ∃ i, eigenvalue i ≠ 0 ∧ f i ≠ 0 := by
  constructor
  · intro hdec
    by_contra hactive
    push_neg at hactive
    have hzero : ∀ i, eigenvalue i = 0 ∨ f i = 0 := by
      intro i
      by_cases heigi : eigenvalue i = 0
      · exact Or.inl heigi
      · exact Or.inr (hactive i heigi)
    have hleft :
        finiteModeDirichletEnergy eigenvalue
            (finiteModeHeatEvolution κ t₂ eigenvalue f) = 0 := by
      unfold finiteModeDirichletEnergy
      apply Finset.sum_eq_zero
      intro i hi
      rcases hzero i with heig | hf
      · simp [finiteModeHeatEvolution, heig]
      · simp [finiteModeHeatEvolution, hf]
    have hright :
        finiteModeDirichletEnergy eigenvalue
            (finiteModeHeatEvolution κ t₁ eigenvalue f) = 0 := by
      unfold finiteModeDirichletEnergy
      apply Finset.sum_eq_zero
      intro i hi
      rcases hzero i with heig | hf
      · simp [finiteModeHeatEvolution, heig]
      · simp [finiteModeHeatEvolution, hf]
    exact (ne_of_lt hdec) (hleft.trans hright.symm)
  · rintro ⟨i, heig, hf⟩
    have hfactor_pos (j : Fin n) (heigj : eigenvalue j ≠ 0) :
        0 < eigenvalue j *
          ((Real.exp (-κ * t₁ * eigenvalue j)) ^ 2 -
            (Real.exp (-κ * t₂ * eigenvalue j)) ^ 2) := by
      have ha : 0 < Real.exp (-κ * t₁ * eigenvalue j) :=
        Real.exp_pos _
      have hb : 0 < Real.exp (-κ * t₂ * eigenvalue j) :=
        Real.exp_pos _
      by_cases hpos : 0 < eigenvalue j
      · have hcoeff : 0 < κ * eigenvalue j :=
          mul_pos hκ hpos
        have hprod :
            κ * eigenvalue j * t₁ <
              κ * eigenvalue j * t₂ :=
          mul_lt_mul_of_pos_left ht hcoeff
        have hexp :
            Real.exp (-κ * t₂ * eigenvalue j) <
              Real.exp (-κ * t₁ * eigenvalue j) := by
          apply Real.exp_lt_exp.mpr
          nlinarith [hprod]
        have hsquare :
            (Real.exp (-κ * t₂ * eigenvalue j)) ^ 2 <
              (Real.exp (-κ * t₁ * eigenvalue j)) ^ 2 := by
          have hprod' :=
            mul_pos (sub_pos.mpr hexp) (add_pos hb ha)
          nlinarith [hprod']
        exact mul_pos hpos (sub_pos.mpr hsquare)
      · have hneg : eigenvalue j < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) heigj
        have hcoeff : κ * eigenvalue j < 0 :=
          mul_neg_of_pos_of_neg hκ hneg
        have hprod :
            κ * eigenvalue j * t₂ <
              κ * eigenvalue j * t₁ :=
          mul_lt_mul_of_neg_left ht hcoeff
        have hexp :
            Real.exp (-κ * t₁ * eigenvalue j) <
              Real.exp (-κ * t₂ * eigenvalue j) := by
          apply Real.exp_lt_exp.mpr
          nlinarith [hprod]
        have hsquare :
            (Real.exp (-κ * t₁ * eigenvalue j)) ^ 2 <
              (Real.exp (-κ * t₂ * eigenvalue j)) ^ 2 := by
          have hprod' :=
            mul_pos (sub_pos.mpr hexp) (add_pos ha hb)
          nlinarith [hprod']
        have hnegdiff :
            Real.exp (-κ * t₁ * eigenvalue j) ^ 2 -
              Real.exp (-κ * t₂ * eigenvalue j) ^ 2 < 0 :=
          sub_neg.mpr hsquare
        have hposprod :=
          mul_pos (neg_pos.mpr hneg) (neg_pos.mpr hnegdiff)
        nlinarith [hposprod]
    have hterm_nonneg (j : Fin n) :
        0 ≤ eigenvalue j *
          ((Real.exp (-κ * t₁ * eigenvalue j)) ^ 2 -
            (Real.exp (-κ * t₂ * eigenvalue j)) ^ 2) *
          (f j) ^ 2 := by
      by_cases heigj : eigenvalue j = 0
      · simp [heigj]
      · by_cases hfj : f j = 0
        · simp [hfj]
        · exact le_of_lt
            (mul_pos (hfactor_pos j heigj) (sq_pos_of_ne_zero hfj))
    have hsum :
        0 < ∑ j : Fin n,
          eigenvalue j *
            ((Real.exp (-κ * t₁ * eigenvalue j)) ^ 2 -
              (Real.exp (-κ * t₂ * eigenvalue j)) ^ 2) *
            (f j) ^ 2 := by
      apply Finset.sum_pos'
      · intro j hj
        exact hterm_nonneg j
      · exact ⟨i, Finset.mem_univ i,
          mul_pos (hfactor_pos i heig) (sq_pos_of_ne_zero hf)⟩
    have hloss :
        0 <
          finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ t₁ eigenvalue f) -
            finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ t₂ eigenvalue f) := by
      rw [finiteModeDirichletEnergy_heat_loss_eq_modal_sum]
      exact hsum
    exact sub_pos.mp hloss





/-- The finite heat Dirichlet energy strictly decreases for every
nonzero initial profile over every strictly positive time interval
exactly when every spectral value is nonzero. Negative spectral
values also give strict decrease, since their (negative) modal
energy becomes more negative under heat evolution.

**Assumptions:** a finite coordinate type, positive damping, and
strictly ordered times. No sign or spectral bound is required. -/
theorem finiteModeDirichletEnergy_heat_strict_all_nonzero_profiles_iff_positive_spectrum
    {n : ℕ} (κ s t : ℝ) (eigenvalue : Fin n → ℝ)
    (hκ : 0 < κ) (hst : s < t) :
    (∀ f : Fin n → ℝ, (∃ i, f i ≠ 0) →
      finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f) <
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f)) ↔
      ∀ i, eigenvalue i ≠ 0 := by
  constructor
  · intro hall i
    let f : Fin n → ℝ := fun j => if j = i then 1 else 0
    have hnonzero : ∃ j, f j ≠ 0 := by
      exact ⟨i, by simp [f]⟩
    have hstrict := hall f hnonzero
    have hactive :=
      (finiteModeDirichletEnergy_heat_strict_iff_exists_active_nonzero_mode
        κ s t eigenvalue f hκ hst).mp hstrict
    obtain ⟨j, hjne, hjf⟩ := hactive
    have hji : j = i := by
      by_contra hne
      exact hjf (by simp [f, hne])
    subst hji
    exact hjne
  · intro hall f hnonzero
    obtain ⟨i, hfi⟩ := hnonzero
    exact
      (finiteModeDirichletEnergy_heat_strict_iff_exists_active_nonzero_mode
        κ s t eigenvalue f hκ hst).mpr
        ⟨i, hall i, hfi⟩


/-- Characterizes monotonicity of the retained signed spectral heat
energy for every initial profile and every forward time interval.
Either the damping coefficient is nonnegative, or every retained
spectral value is zero (so the retained energy vanishes identically).
No sign restriction is imposed on discarded modes or on retained
spectral values in the nonnegative-damping case.

**Assumptions:** a finite coordinate type, a decidable retained-mode
predicate, and arbitrary real damping and spectral values. -/
theorem finiteModeRetainedEnergy_heat_monotone_all_profiles_iff
    {n : ℕ} (κ : ℝ) (eigenvalue : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    (∀ (f : Fin n → ℝ) (s t : ℝ), s ≤ t →
      finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f) P ≤
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) P) ↔
      0 ≤ κ ∨ ∀ i, P i → eigenvalue i = 0 := by
  classical
  constructor
  · intro hmono
    by_cases hκ : 0 ≤ κ
    · exact Or.inl hκ
    · right
      intro i hPi
      by_contra hne
      have hκneg : κ < 0 := lt_of_not_ge hκ
      let g : Fin n → ℝ := fun j => if j = i then 1 else 0
      have hzero :
          finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ 0 eigenvalue g) P =
            eigenvalue i := by
        simp only [finiteModeRetainedEnergy, finiteModeHeatEvolution, g]
        rw [Finset.sum_eq_single i]
        · simp [hPi]
        · intro b _ hb
          simp [hb]
        · simp
      have hone :
          finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ 1 eigenvalue g) P =
            eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
        simp only [finiteModeRetainedEnergy, finiteModeHeatEvolution, g]
        rw [Finset.sum_eq_single i]
        · simp [hPi]
        · intro b _ hb
          simp [hb]
        · simp
      have hbad := hmono g 0 1 (by norm_num)
      rw [hzero, hone] at hbad
      by_cases heigpos : 0 < eigenvalue i
      · have harg : 0 < -κ * eigenvalue i :=
          mul_pos (neg_pos.mpr hκneg) heigpos
        have hexp : 1 < Real.exp (-κ * eigenvalue i) := by
          simpa using (Real.exp_lt_exp.mpr harg)
        have hsquare : 1 < (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          have hpos : 0 < Real.exp (-κ * eigenvalue i) := Real.exp_pos _
          nlinarith
        have hgain :
            eigenvalue i <
              eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          simpa using (mul_lt_mul_of_pos_left hsquare heigpos)
        linarith
      · have heigle : eigenvalue i ≤ 0 := le_of_not_gt heigpos
        have heigneg : eigenvalue i < 0 :=
          lt_of_le_of_ne heigle hne
        have harg : -κ * eigenvalue i < 0 :=
          mul_neg_of_pos_of_neg (neg_pos.mpr hκneg) heigneg
        have hexp : Real.exp (-κ * eigenvalue i) < 1 := by
          simpa using (Real.exp_lt_exp.mpr harg)
        have hsquare :
            (Real.exp (-κ * eigenvalue i)) ^ 2 < 1 := by
          have hpos : 0 < Real.exp (-κ * eigenvalue i) := Real.exp_pos _
          nlinarith
        have hgain :
            eigenvalue i <
              eigenvalue i * (Real.exp (-κ * eigenvalue i)) ^ 2 := by
          nlinarith [mul_lt_mul_of_neg_left hsquare heigneg]
        linarith
  · rintro (hκ | hzero) f s t hst
    · let g : Fin n → ℝ := fun i => if P i then f i else 0
      have hret (u : ℝ) :
          finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ u eigenvalue f) P =
            finiteModeDirichletEnergy eigenvalue
              (finiteModeHeatEvolution κ u eigenvalue g) := by
        unfold finiteModeRetainedEnergy finiteModeDirichletEnergy
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hPi : P i <;> simp [finiteModeHeatEvolution, g, hPi]
      rw [hret t, hret s]
      exact finiteModeDirichletEnergy_heat_antitone_all_spectral_values
        κ s t eigenvalue g hκ hst
    · have hzero_at (u : ℝ) :
          finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ u eigenvalue f) P = 0 := by
        unfold finiteModeRetainedEnergy
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hPi : P i
        · simp [hPi, hzero i hPi]
        · simp [hPi]
      rw [hzero_at t, hzero_at s]



/-- Characterizes monotonicity of the discarded spectral-tail heat
energy for every initial profile and every forward time interval.
Either the damping coefficient is nonnegative, or every discarded
spectral value is zero (so the tail energy vanishes identically).
Retained spectral values are unrestricted.

**Assumptions:** a finite coordinate type, a decidable retained-mode
predicate, and arbitrary real damping and spectral values. -/
theorem finiteModeDiscardedTailEnergy_heat_monotone_all_profiles_iff
    {n : ℕ} (κ : ℝ) (eigenvalue : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    (∀ (f : Fin n → ℝ) (s t : ℝ), s ≤ t →
      finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t eigenvalue f) P ≤
        finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ s eigenvalue f) P) ↔
      0 ≤ κ ∨ ∀ i, ¬ P i → eigenvalue i = 0 := by
  have htail (f : Fin n → ℝ) (u : ℝ) :
      finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) P =
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) (fun i => ¬ P i) := by
    unfold finiteModeDiscardedTailEnergy finiteModeRetainedEnergy
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hP : P i <;> simp [hP]
  constructor
  · intro hmono
    have hret :
        ∀ (f : Fin n → ℝ) (s t : ℝ), s ≤ t →
          finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ t eigenvalue f) (fun i => ¬ P i) ≤
            finiteModeRetainedEnergy eigenvalue
              (finiteModeHeatEvolution κ s eigenvalue f) (fun i => ¬ P i) := by
      intro f s t hst
      rw [← htail f t, ← htail f s]
      exact hmono f s t hst
    exact
      (finiteModeRetainedEnergy_heat_monotone_all_profiles_iff
        κ eigenvalue (fun i => ¬ P i)).mp hret
  · rintro (hκ | hzero) f s t hst
    · have hret :=
        (finiteModeRetainedEnergy_heat_monotone_all_profiles_iff
          κ eigenvalue (fun i => ¬ P i)).mpr (Or.inl hκ)
      rw [htail f t, htail f s]
      exact hret f s t hst
    · have hret :=
        (finiteModeRetainedEnergy_heat_monotone_all_profiles_iff
          κ eigenvalue (fun i => ¬ P i)).mpr (Or.inr hzero)
      rw [htail f t, htail f s]
      exact hret f s t hst


/-- Exact modal decomposition of heat-energy loss restricted to an
arbitrary selected spectral sector. Each retained mode contributes
its signed eigenvalue times the squared exponential multiplier
difference and its initial amplitude square; discarded modes
contribute zero.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, and arbitrary real damping, times, eigenvalues, and
initial amplitudes. No spectral-sign or time-order condition is
required. -/
theorem finiteModeRetainedEnergy_heat_loss_eq_modal_sum
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) P -
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ t eigenvalue f) P =
      ∑ i, if P i then
        eigenvalue i *
          ((Real.exp (-κ * s * eigenvalue i)) ^ 2 -
            (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
          (f i) ^ 2
        else 0 := by
  classical
  unfold finiteModeRetainedEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hP : P i
  · simp [hP, finiteModeHeatEvolution]
    ring
  · simp [hP]


/-- Exact interval factorization of heat-energy loss restricted to an
arbitrary retained spectral sector. Each retained mode contributes its
energy at the interval's initial time multiplied by the relative
dissipation over the interval; discarded modes contribute zero.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, and arbitrary real damping, initial time, interval length,
spectral values, and initial amplitudes. No sign or time-order
condition is required. -/
theorem finiteModeRetainedEnergy_heat_interval_loss_factorization
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) P -
      finiteModeRetainedEnergy eigenvalue
        (finiteModeHeatEvolution κ (s + t) eigenvalue f) P =
      ∑ i, if P i then
        eigenvalue i *
          (Real.exp (-κ * s * eigenvalue i)) ^ 2 *
          (1 - (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
          (f i) ^ 2
        else 0 := by
  rw [finiteModeRetainedEnergy_heat_loss_eq_modal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hP : P i
  · simp [hP]
    have hexp :
        Real.exp (-(κ * (s + t) * eigenvalue i)) =
          Real.exp (-(κ * s * eigenvalue i)) *
            Real.exp (-(κ * t * eigenvalue i)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    left
    ring
  · simp [hP]


/-- Exact interval factorization of the heat-energy loss in the
discarded spectral tail. Each discarded mode contributes its energy
at the interval's initial time multiplied by the relative
dissipation over the interval; retained modes contribute zero. This
complements the corresponding retained-sector factorization.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, and arbitrary real damping, initial time, interval length,
spectral values, and initial amplitudes. No sign or time-order
condition is required. -/
theorem finiteModeDiscardedTailEnergy_heat_interval_loss_factorization
    {n : ℕ} (κ s t : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ s eigenvalue f) P -
      finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ (s + t) eigenvalue f) P =
      ∑ i, if P i then 0 else
        eigenvalue i *
          (Real.exp (-κ * s * eigenvalue i)) ^ 2 *
          (1 - (Real.exp (-κ * t * eigenvalue i)) ^ 2) *
          (f i) ^ 2 := by
  have htail (u : ℝ) :
      finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) P =
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) (fun i => ¬ P i) := by
    unfold finiteModeDiscardedTailEnergy finiteModeRetainedEnergy
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hP : P i <;> simp [hP]
  rw [htail s, htail (s + t),
    finiteModeRetainedEnergy_heat_interval_loss_factorization]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hP : P i <;> simp [hP]



/-- Strict decay of the discarded finite spectral-tail heat energy is
equivalent to the presence of at least one initially active
positive-eigenvalue mode outside the selected cutoff. Retained modes
are irrelevant, even if they carry positive spectral energy.

**Assumptions:** a finite coordinate type, a decidable selected-mode
predicate, strictly positive damping, strictly ordered times, and
nonnegative spectral values. No condition is imposed on retained modes. -/
theorem finiteModeDiscardedTailEnergy_heat_strict_iff_exists_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) P <
      finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) P ↔
      ∃ i, ¬ P i ∧ 0 < eigenvalue i ∧ f i ≠ 0 := by
  classical
  have htail (u : ℝ) :
      finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) P =
        finiteModeRetainedEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) (fun i => ¬ P i) := by
    unfold finiteModeDiscardedTailEnergy finiteModeRetainedEnergy
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hP : P i <;> simp [hP]
  rw [htail t₂, htail t₁]
  exact finiteModeRetainedEnergy_heat_strict_iff_exists_active_positive_mode
    κ t₁ t₂ eigenvalue f (fun i => ¬ P i) hκ ht heigenvalue


/--
The discarded finite spectral tail is unchanged between two strictly
ordered heat times exactly when every discarded mode with nonzero
initial amplitude has zero spectral value. Retained modes impose no
condition, and nonnegative spectral values prevent cancellation.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, strictly positive damping, strictly ordered times, and
nonnegative spectral values.
-/
theorem finiteModeDiscardedTailEnergy_heat_equal_iff_no_active_positive_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : t₁ < t₂)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) :
    finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) P =
      finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) P ↔
      ∀ i, ¬ P i → f i = 0 ∨ eigenvalue i = 0 := by
  have hstrict :=
    finiteModeDiscardedTailEnergy_heat_strict_iff_exists_active_positive_mode
      κ t₁ t₂ eigenvalue f P hκ ht heigenvalue
  have hmono :=
    finiteModeDiscardedTailEnergy_heat_antitone
      κ t₁ t₂ eigenvalue f P hκ.le heigenvalue ht.le
  constructor
  · intro heq i hdiscard
    by_cases hfi : f i = 0
    · exact Or.inl hfi
    · right
      by_contra he
      have hpos : 0 < eigenvalue i :=
        lt_of_le_of_ne (heigenvalue i) (Ne.symm he)
      have hexists : ∃ j, ¬ P j ∧ 0 < eigenvalue j ∧ f j ≠ 0 :=
        ⟨i, hdiscard, hpos, hfi⟩
      have hdec := hstrict.mpr hexists
      linarith
  · intro hzero
    have hnot : ¬ (∃ i, ¬ P i ∧ 0 < eigenvalue i ∧ f i ≠ 0) := by
      rintro ⟨i, hdiscard, hepos, hfi⟩
      rcases hzero i hdiscard with hf | he
      · exact hfi hf
      · linarith
    have hnotlt :
        ¬ (finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue f) P <
          finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue f) P) := by
      intro hlt
      exact hnot (hstrict.mp hlt)
    linarith


/--
The discarded tail energy measured by the combined nonnegative
spectrum strictly decreases under two successive heat exposures with
different spectral profiles exactly when some discarded mode has
nonzero initial amplitude and a positive spectral value in at least
one exposure. The criterion therefore detects activity in the union
of the two discarded positive spectral supports.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, strictly positive damping coefficients and exposure
times, nonnegative values of both spectral profiles, and arbitrary
real initial amplitudes.
-/
theorem finiteModeDiscardedTailEnergy_two_exposure_distinct_spectra_strict_iff_exists_active_discarded_mode
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heigenvalue₁ : ∀ i, 0 ≤ eigenvalue₁ i)
    (heigenvalue₂ : ∀ i, 0 ≤ eigenvalue₂ i) :
    finiteModeDiscardedTailEnergy
        (fun i => κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i)
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f)) P <
      finiteModeDiscardedTailEnergy
        (fun i => κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i) f P ↔
      ∃ i, ¬ P i ∧ f i ≠ 0 ∧
        (0 < eigenvalue₁ i ∨ 0 < eigenvalue₂ i) := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    rw [finiteModeHeatEvolution_compose_distinct_spectra]
    funext i
    simp [finiteModeHeatEvolution, combined]
  have hcombined : ∀ i, 0 ≤ combined i := by
    intro i
    dsimp [combined]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hκ₁.le ht₁.le) (heigenvalue₁ i))
      (mul_nonneg (mul_nonneg hκ₂.le ht₂.le) (heigenvalue₂ i))
  have hstrict :=
    finiteModeDiscardedTailEnergy_heat_strict_iff_exists_active_positive_mode
      1 0 1 combined f P (by norm_num) (by norm_num) hcombined
  rw [hprofile]
  have hcriterion :
      (∃ i, ¬ P i ∧ 0 < combined i ∧ f i ≠ 0) ↔
      (∃ i, ¬ P i ∧ f i ≠ 0 ∧
        (0 < eigenvalue₁ i ∨ 0 < eigenvalue₂ i)) := by
    constructor
    · rintro ⟨i, hPi, hci, hfi⟩
      have hpositive :
          0 < eigenvalue₁ i ∨ 0 < eigenvalue₂ i := by
        by_contra hnone
        push_neg at hnone
        have hz₁ : eigenvalue₁ i = 0 :=
          le_antisymm hnone.1 (heigenvalue₁ i)
        have hz₂ : eigenvalue₂ i = 0 :=
          le_antisymm hnone.2 (heigenvalue₂ i)
        simp [combined, hz₁, hz₂] at hci
      exact ⟨i, hPi, hfi, hpositive⟩
    · rintro ⟨i, hPi, hfi, hpositive⟩
      have hprod₁ : 0 < κ₁ * t₁ := mul_pos hκ₁ ht₁
      have hprod₂ : 0 < κ₂ * t₂ := mul_pos hκ₂ ht₂
      have hci : 0 < combined i := by
        dsimp [combined]
        rcases hpositive with hpositive | hpositive
        · exact add_pos_of_pos_of_nonneg
            (mul_pos hprod₁ hpositive)
            (mul_nonneg (le_of_lt hprod₂) (heigenvalue₂ i))
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (le_of_lt hprod₁) (heigenvalue₁ i))
            (mul_pos hprod₂ hpositive)
      exact ⟨i, hPi, hci, hfi⟩
  have hzero : finiteModeHeatEvolution 1 0 combined f = f := by
    funext i
    simp [finiteModeHeatEvolution]
  simpa [combined, hzero] using hstrict.trans hcriterion


/-- Strict decay of the discarded finite spectral tail is equivalent
to an initially active discarded mode with a nonzero spectral value.
Unlike the nonnegative-spectrum criterion, this allows arbitrary
signed spectral values: negative modes also contribute strictly
positive signed-energy loss under positive damping.

**Assumptions:** a finite coordinate type, a decidable mode-selection
predicate, strictly positive damping, strictly ordered times, and
arbitrary real spectral values and initial amplitudes. -/
theorem finiteModeDiscardedTailEnergy_heat_strict_iff_exists_active_nonzero_mode
    {n : ℕ} (κ t₁ t₂ : ℝ) (eigenvalue f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 < κ) (ht : t₁ < t₂) :
    finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₂ eigenvalue f) P <
      finiteModeDiscardedTailEnergy eigenvalue
        (finiteModeHeatEvolution κ t₁ eigenvalue f) P ↔
      ∃ i, ¬ P i ∧ eigenvalue i ≠ 0 ∧ f i ≠ 0 := by
  classical
  let g : Fin n → ℝ := fun i => if P i then 0 else f i
  have htail (u : ℝ) :
      finiteModeDiscardedTailEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue f) P =
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ u eigenvalue g) := by
    unfold finiteModeDiscardedTailEnergy finiteModeDirichletEnergy
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hP : P i <;> simp [finiteModeHeatEvolution, g, hP]
  rw [htail t₂, htail t₁]
  have h :
      finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t₂ eigenvalue g) <
        finiteModeDirichletEnergy eigenvalue
          (finiteModeHeatEvolution κ t₁ eigenvalue g) ↔
        ∃ i, eigenvalue i ≠ 0 ∧ ¬ P i ∧ f i ≠ 0 := by
    simpa [g] using
      (finiteModeDirichletEnergy_heat_strict_iff_exists_active_nonzero_mode
        κ t₁ t₂ eigenvalue g hκ ht)
  refine h.trans ?_
  constructor <;> rintro ⟨i, h1, h2, h3⟩ <;> exact ⟨i, h2, h1, h3⟩



/--
Two successive finite diagonal heat evolutions with possibly distinct
spectral profiles agree, for every initial profile, with a third
diagonal heat evolution exactly when their coordinatewise accumulated
damping-time exposures agree.

**Assumptions:** a finite coordinate type, three arbitrary real
damping-time pairs, and three arbitrary real spectral profiles. No
sign, ordering, nonzero, or normalization assumptions are imposed.
-/
theorem finiteModeHeatEvolution_compose_distinct_spectra_iff_exposure_eq
    {n : ℕ} (κ₁ t₁ κ₂ t₂ κ₃ t₃ : ℝ)
    (eigenvalue₁ eigenvalue₂ eigenvalue₃ : Fin n → ℝ) :
    (∀ f : Fin n → ℝ,
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
        finiteModeHeatEvolution κ₃ t₃ eigenvalue₃ f) ↔
      ∀ i, κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i =
          κ₃ * t₃ * eigenvalue₃ i := by
  constructor
  · intro h i
    let f : Fin n → ℝ := fun j => if j = i then 1 else 0
    have hcoord := congrFun (h f) i
    have hcoeff :
        Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i) =
        Real.exp (-κ₃ * t₃ * eigenvalue₃ i) := by
      simpa [finiteModeHeatEvolution, f] using hcoord
    have hexp :
        Real.exp ((-κ₁ * t₁ * eigenvalue₁ i) +
          (-κ₂ * t₂ * eigenvalue₂ i)) =
        Real.exp (-κ₃ * t₃ * eigenvalue₃ i) := by
      rw [Real.exp_add]
      exact hcoeff
    have harg := Real.exp_injective hexp
    nlinarith
  · intro hexposure f
    funext i
    have harg :
        (-κ₁ * t₁ * eigenvalue₁ i) +
          (-κ₂ * t₂ * eigenvalue₂ i) =
        -κ₃ * t₃ * eigenvalue₃ i := by
      have h := hexposure i
      nlinarith
    simp only [finiteModeHeatEvolution]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp ((-κ₁ * t₁ * eigenvalue₁ i) +
          (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by
        rw [← Real.exp_add]
      _ = Real.exp (-κ₃ * t₃ * eigenvalue₃ i) * f i := by rw [harg]


/-- Real-time finite diagonal Schrödinger evolution preserves the total
squared amplitude norm. This is a finite-dimensional probability-norm
conservation law, obtained without requiring distinct eigenvalues,
positive spectrum, or normalization of the initial amplitude.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, arbitrary complex initial amplitudes, and arbitrary
real time. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_total_norm
    {n : ℕ} (t : ℝ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) :
    (∑ i : Fin n,
      ‖finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i‖ ^ 2) =
    ∑ i : Fin n, ‖f i‖ ^ 2 := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteDiagonalSchrodingerEvolution, norm_mul,
    Complex.norm_exp]
  have hreal :
      (((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))).re) = 0 := by
    simp
  rw [hreal]
  simp


/-- Every real diagonal observable is conserved by the finite
real-time diagonal Schrödinger evolution. In particular, this records
coordinate populations with arbitrary real weights, not only their
unweighted total. The result is a finite discrete spectral conservation
law and does not require positivity of the weights or spectrum.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, arbitrary real observable weights, arbitrary complex initial
amplitudes, and arbitrary real time. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_diagonal_observable
    {n : ℕ} (t : ℝ) (eigenvalue weight : Fin n → ℝ)
    (f : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i‖ ^ 2) =
    ∑ i : Fin n, weight i * ‖f i‖ ^ 2 := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  have hnorm :
      ‖finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i‖ ^ 2 =
        ‖f i‖ ^ 2 := by
    simp only [finiteDiagonalSchrodingerEvolution, norm_mul,
      Complex.norm_exp]
    have hreal :
        (((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))).re) = 0 := by
      simp
    rw [hreal]
    simp
  rw [hnorm]



/-- Real-time diagonal Schrödinger evolution preserves the exact
coordinate support of every finite complex amplitude profile. Thus
no coordinate can be created or annihilated by the diagonal phase
evolution, even when spectral values are degenerate or zero.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, arbitrary complex initial amplitudes, and arbitrary real time.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_support_iff
    {n : ℕ} (t : ℝ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) (i : Fin n) :
    finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i = 0 ↔
      f i = 0 := by
  simp [finiteDiagonalSchrodingerEvolution]



/-- Every finite weighted moment of coordinate magnitudes is invariant
under real-time diagonal Schrödinger evolution. This extends norm and
population conservation to arbitrary natural moment orders and allows
arbitrary signed coordinate weights.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, arbitrary complex initial amplitudes, arbitrary real
time, an arbitrary natural moment order, and arbitrary real coordinate
weights. No positivity, spectral nondegeneracy, or normalization
assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_amplitude_magnitude_moment
    {n : ℕ} (t : ℝ) (p : ℕ) (eigenvalue weight : Fin n → ℝ)
    (f : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i‖ ^ p) =
    ∑ i : Fin n, weight i * ‖f i‖ ^ p := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  have hnorm :
      ‖finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i‖ =
        ‖f i‖ := by
    simp only [finiteDiagonalSchrodingerEvolution, norm_mul,
      Complex.norm_exp]
    have hreal :
        (((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))).re) = 0 := by
      simp
    rw [hreal]
    simp
  rw [hnorm]




/-- Real-time finite diagonal Schrödinger evolution has the exact
additive-time composition law: evolving first for time t and then
for time s is identical to one evolution for time s + t. This is the
finite group-action law for the diagonal unitary dynamics.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, arbitrary complex initial amplitudes, and arbitrary
real times. No spectral-sign, nonzero, or normalization condition
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_compose
    {n : ℕ} (s t : ℝ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) :
    finiteDiagonalSchrodingerEvolution ((s + t : ℝ) : ℂ)
        eigenvalue f =
      finiteDiagonalSchrodingerEvolution (s : ℂ) eigenvalue
        (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f) := by
  funext i
  simp only [finiteDiagonalSchrodingerEvolution]
  conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- Real-time finite diagonal Schrödinger evolution preserves the
coordinatewise sesquilinear transition pairing of any two amplitude
families. Thus it preserves not only each state's norm and diagonal
populations, but also the complex relative coherence between arbitrary
pairs of states.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, two arbitrary complex amplitude families, and
arbitrary real time. No positivity, spectral nondegeneracy, or
normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_pairing
    {n : ℕ} (t : ℝ) (eigenvalue : Fin n → ℝ)
    (f g : Fin n → ℂ) :
    (∑ i : Fin n,
      star (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue g i) =
    ∑ i : Fin n, star (f i) * g i := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  have hexp : star (Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) =
      Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) := by
    simp only [Complex.star_def]
    exact (Complex.exp_conj _).symm
  show star (Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) * f i) *
        (Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) * g i) =
      star (f i) * g i
  rw [star_mul, hexp]
  have harg :
      star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) +
        (t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)) = 0 := by
    simp
  have hprod :
      Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) *
        Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) = 1 := by
    rw [← Complex.exp_add, harg]
    simp
  linear_combination (star (f i) * g i) * hprod



/-- Real-time finite diagonal Schrödinger evolution preserves every
real-weighted sesquilinear pairing between two amplitude profiles.
This extends unweighted transition-pairing conservation to arbitrary
coordinate-dependent real observables, including signed weights.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, arbitrary real coordinate weights, two arbitrary
complex amplitude profiles, and arbitrary real time. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_pairing
    {n : ℕ} (t : ℝ) (eigenvalue weight : Fin n → ℝ)
    (f g : Fin n → ℂ) :
    (∑ i : Fin n, (weight i : ℂ) *
      (star (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue g i)) =
    ∑ i : Fin n, (weight i : ℂ) * (star (f i) * g i) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  have hentry :
      star (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue g i =
      star (f i) * g i := by
    simp only [finiteDiagonalSchrodingerEvolution]
    have hexp : star (Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) =
        Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) := by
      simp only [Complex.star_def]
      exact (Complex.exp_conj _).symm
    rw [star_mul, hexp]
    have harg :
        star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) +
          (t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)) = 0 := by
      simp
    have hprod :
        Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) *
          Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) = 1 := by
      rw [← Complex.exp_add, harg]
      simp
    linear_combination (star (f i) * g i) * hprod
  rw [hentry]

/-- A real-time weighted cross-pairing is preserved even when its two
states evolve under different diagonal spectral generators, provided
the weight is supported only on coordinates where the two spectral
profiles agree. Thus the weighted readout cannot detect spectral
differences outside its active coordinate support.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, an arbitrary real coordinate weight,
arbitrary complex initial amplitudes, and the support condition that
every coordinate with nonzero weight has equal spectral values in
the two generators. No positivity or normalization assumption is
required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_cross_spectral_weighted_pairing
    {n : ℕ} (t : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g : Fin n → ℂ)
    (hsupport : ∀ i, weight i ≠ 0 →
      eigenvalueLeft i = eigenvalueRight i) :
    (∑ i : Fin n, (weight i : ℂ) *
      (star (finiteDiagonalSchrodingerEvolution (t : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ)
          eigenvalueRight g i)) =
    ∑ i : Fin n, (weight i : ℂ) *
      (star (f i) * g i) := by
  have hrewrite :
      (∑ i : Fin n, (weight i : ℂ) *
        (star (finiteDiagonalSchrodingerEvolution (t : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (t : ℂ)
            eigenvalueRight g i)) =
      ∑ i : Fin n, (weight i : ℂ) *
        (star (finiteDiagonalSchrodingerEvolution (t : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (t : ℂ)
            eigenvalueLeft g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hw : weight i = 0
    · simp [hw]
    · have heq := hsupport i hw
      simp only [finiteDiagonalSchrodingerEvolution]
      rw [heq]
  rw [hrewrite]
  exact finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_pairing
    t eigenvalueLeft weight f g



/-- A weighted cross-pairing is conserved when two states evolve for
independent real durations under different diagonal spectral
generators, provided their accumulated spectral phases agree on the
support of the weight. The condition is local to the measured
coordinates; the generators may differ arbitrarily elsewhere.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times, an
arbitrary real coordinate weight, arbitrary complex initial
amplitudes, and equality of the time-weighted spectral values wherever
the coordinate weight is nonzero. No positivity or normalization
assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_cross_spectral_weighted_pairing_independent_times
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g : Fin n → ℂ)
    (hsupport : ∀ i, weight i ≠ 0 →
      tLeft * eigenvalueLeft i = tRight * eigenvalueRight i) :
    (∑ i : Fin n, (weight i : ℂ) *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i)) =
    ∑ i : Fin n, (weight i : ℂ) *
      (star (f i) * g i) := by
  have hrewrite :
      (∑ i : Fin n, (weight i : ℂ) *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) =
      ∑ i : Fin n, (weight i : ℂ) *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hw : weight i = 0
    · simp [hw]
    · have heq := hsupport i hw
      have harg :
          (tRight : ℂ) * (-Complex.I * (eigenvalueRight i : ℂ)) =
            (tLeft : ℂ) * (-Complex.I * (eigenvalueLeft i : ℂ)) := by
        have heqC : ((tLeft * eigenvalueLeft i : ℝ) : ℂ) =
            ((tRight * eigenvalueRight i : ℝ) : ℂ) := by
          exact_mod_cast heq
        push_cast at heqC
        linear_combination (-Complex.I) * heqC.symm
      simp only [finiteDiagonalSchrodingerEvolution]
      rw [harg]
  rw [hrewrite]
  exact finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_pairing
    tLeft eigenvalueLeft weight f g


/-- Real-time diagonal Schrödinger evolution preserves each
coordinate's complex cross-coherence, not merely its sum over the
finite spectrum.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral values, two arbitrary complex amplitude families, an
arbitrary real time, and one selected coordinate. No positivity,
spectral nondegeneracy, or normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_pointwise_coherence
    {n : ℕ} (t : ℝ) (eigenvalue : Fin n → ℝ)
    (f g : Fin n → ℂ) (i : Fin n) :
    star (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue g i =
      star (f i) * g i := by
  simp only [finiteDiagonalSchrodingerEvolution]
  have hexp :
      star (Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) =
        Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) := by
    simp only [Complex.star_def]
    exact (Complex.exp_conj _).symm
  rw [star_mul, hexp]
  have harg :
      star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) +
        (t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)) = 0 := by
    simp
  have hprod :
      Complex.exp (star ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ)))) *
        Complex.exp ((t : ℂ) * (-Complex.I * (eigenvalue i : ℂ))) = 1 := by
    rw [← Complex.exp_add, harg]
    simp
  linear_combination (star (f i) * g i) * hprod



/-- A complex-diagonal weighted cross-pairing is conserved when two
states evolve for independent real durations under different diagonal
spectral generators, provided their accumulated spectral phases agree
on the support of the complex weight. This extends the real-weight
selection rule to arbitrary complex coordinate observables.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times, an
arbitrary complex coordinate weight, arbitrary complex initial
amplitudes, and equality of the time-weighted spectral values wherever
the complex weight is nonzero. No positivity, Hermiticity, or
normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_cross_spectral_complex_weighted_pairing_independent_times
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight : Fin n → ℂ) (f g : Fin n → ℂ)
    (hsupport : ∀ i, weight i ≠ 0 →
      tLeft * eigenvalueLeft i = tRight * eigenvalueRight i) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i)) =
    ∑ i : Fin n, weight i * (star (f i) * g i) := by
  have hrewrite :
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) =
      ∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hw : weight i = 0
    · simp [hw]
    · have heq := hsupport i hw
      have harg :
          (tRight : ℂ) * (-Complex.I * (eigenvalueRight i : ℂ)) =
            (tLeft : ℂ) * (-Complex.I * (eigenvalueLeft i : ℂ)) := by
        have heqC : ((tLeft * eigenvalueLeft i : ℝ) : ℂ) =
            ((tRight * eigenvalueRight i : ℝ) : ℂ) := by
          exact_mod_cast heq
        push_cast at heqC
        linear_combination (-Complex.I) * heqC.symm
      simp only [finiteDiagonalSchrodingerEvolution]
      rw [harg]
  rw [hrewrite]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℂ => weight i * z)
    (finiteDiagonalSchrodingerEvolution_real_time_preserves_pointwise_coherence
      tLeft eigenvalueLeft f g i)



/-- Two implicit-midpoint trajectories driven by the same coupling
preserve their diagonal weighted bilinear pairing whenever the
coupling is skew-adjoint in that weighted pairing. This is stronger
than separate conservation of their weighted quadratic energies:
it preserves the cross-correlation between distinct solutions.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, two state transitions satisfying the same implicit-midpoint
coupling equation, and weighted skew-symmetry
w_i V_ij = -w_j V_ji. No positivity or nondegeneracy of the weights,
or restriction on the step size, is required. -/
theorem finiteModeCoupling_implicitMidpoint_weightedPairing_eq
    {n : ℕ} (w : Fin n → ℝ)
    (x xNext y yNext : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (τ : ℝ)
    (hweightedSkew : ∀ i j, w i * V i j = -(w j * V j i))
    (hstepX : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling V (fun j => (xNext j + x j) / 2) i)
    (hstepY : ∀ i,
      yNext i - y i =
        τ * finiteModeCoupling V (fun j => (yNext j + y j) / 2) i) :
    (∑ i : Fin n, w i * xNext i * yNext i) =
      ∑ i : Fin n, w i * x i * y i := by
  have hstepSum : ∀ i,
      (xNext i + yNext i) - (x i + y i) =
        τ * finiteModeCoupling V
          (fun j => ((xNext j + yNext j) + (x j + y j)) / 2) i := by
    intro i
    have hmid :
        (fun j => ((xNext j + yNext j) + (x j + y j)) / 2) =
          (fun j => (xNext j + x j) / 2 + (yNext j + y j) / 2) := by
      funext j
      ring
    rw [hmid]
    simp only [finiteModeCoupling, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    have hx := hstepX i
    have hy := hstepY i
    simp only [finiteModeCoupling, Finset.mul_sum] at hx hy
    linarith
  have hsum :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_eq
      w (fun i => x i + y i) (fun i => xNext i + yNext i)
      V τ hweightedSkew hstepSum
  have hx :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_eq
      w x xNext V τ hweightedSkew hstepX
  have hy :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_eq
      w y yNext V τ hweightedSkew hstepY
  have hpolar :
      (∑ i : Fin n, w i * (xNext i + yNext i) ^ 2) -
        (∑ i : Fin n, w i * xNext i ^ 2) -
        (∑ i : Fin n, w i * yNext i ^ 2) =
      (∑ i : Fin n, w i * (x i + y i) ^ 2) -
        (∑ i : Fin n, w i * x i ^ 2) -
        (∑ i : Fin n, w i * y i ^ 2) := by
    rw [hsum, hx, hy]
  have hcross :
      2 * (∑ i : Fin n, w i * xNext i * yNext i) =
        2 * (∑ i : Fin n, w i * x i * y i) := by
    calc
      2 * (∑ i : Fin n, w i * xNext i * yNext i) =
          (∑ i : Fin n, w i * (xNext i + yNext i) ^ 2) -
            (∑ i : Fin n, w i * xNext i ^ 2) -
            (∑ i : Fin n, w i * yNext i ^ 2) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i : Fin n, w i * (x i + y i) ^ 2) -
            (∑ i : Fin n, w i * x i ^ 2) -
            (∑ i : Fin n, w i * y i ^ 2) := hpolar
      _ = 2 * (∑ i : Fin n, w i * x i * y i) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
                ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
  linarith


/-- Two implicit-midpoint states may evolve under different coupling
matrices while preserving their weighted bilinear pairing, provided
the two matrices are negative adjoints of one another in the
diagonal weighted pairing. This is a mixed-generator conservation
law: neither coupling needs to be skew-adjoint by itself.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, two arbitrary real coupling matrices, two state transitions
satisfying their respective implicit-midpoint equations with the same
step size, and the cross-adjoint condition
w_i VLeft_ij = -w_j VRight_ji. No positivity or nondegeneracy of the
weights, nor restriction on the step size, is required. -/
theorem finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_eq
    {n : ℕ} (w : Fin n → ℝ)
    (x xNext y yNext : Fin n → ℝ)
    (VLeft VRight : Fin n → Fin n → ℝ) (τ : ℝ)
    (hcrossAdjoint : ∀ i j,
      w i * VLeft i j = -(w j * VRight j i))
    (hstepX : ∀ i,
      xNext i - x i =
        τ * finiteModeCoupling VLeft (fun j => (xNext j + x j) / 2) i)
    (hstepY : ∀ i,
      yNext i - y i =
        τ * finiteModeCoupling VRight (fun j => (yNext j + y j) / 2) i) :
    (∑ i : Fin n, w i * xNext i * yNext i) =
      ∑ i : Fin n, w i * x i * y i := by
  classical
  let midX : Fin n → ℝ := fun i => (xNext i + x i) / 2
  let midY : Fin n → ℝ := fun i => (yNext i + y i) / 2
  have hdouble :
      (∑ i : Fin n, ∑ j : Fin n,
        (w i * midY i * VLeft i j * midX j +
          w j * midX j * VRight j i * midY i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    calc
      w i * midY i * VLeft i j * midX j +
          w j * midX j * VRight j i * midY i =
        (w i * VLeft i j + w j * VRight j i) *
          (midY i * midX j) := by ring
      _ = 0 := by rw [hcrossAdjoint i j]; ring
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        w j * midX j * VRight j i * midY i) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * midX i * VRight i j * midY j := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          w j * midX j * VRight j i * midY i) =
        ∑ j : Fin n, ∑ i : Fin n,
          w j * midX j * VRight j i * midY i := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n,
          w i * midX i * VRight i j * midY j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n,
        (w i * midY i * VLeft i j * midX j +
          w j * midX j * VRight j i * midY i)) =
      (∑ i : Fin n, ∑ j : Fin n,
        w i * midY i * VLeft i j * midX j) +
      (∑ i : Fin n, ∑ j : Fin n,
        w j * midX j * VRight j i * midY i) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit, hswap] at hdouble
  have hleft :
      (∑ i : Fin n, w i * midY i *
        finiteModeCoupling VLeft midX i) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * midY i * VLeft i j * midX j := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [finiteModeCoupling]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hright :
      (∑ i : Fin n, w i * midX i *
        finiteModeCoupling VRight midY i) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * midX i * VRight i j * midY j := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [finiteModeCoupling]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hpower :
      (∑ i : Fin n, w i * midY i *
        finiteModeCoupling VLeft midX i) +
      (∑ i : Fin n, w i * midX i *
        finiteModeCoupling VRight midY i) = 0 := by
    rw [hleft, hright]
    exact hdouble
  have hbalance :
      (∑ i : Fin n, w i * xNext i * yNext i) -
        (∑ i : Fin n, w i * x i * y i) =
      τ *
        ((∑ i : Fin n, w i * midY i *
          finiteModeCoupling VLeft midX i) +
         (∑ i : Fin n, w i * midX i *
          finiteModeCoupling VRight midY i)) := by
    calc
      (∑ i : Fin n, w i * xNext i * yNext i) -
          (∑ i : Fin n, w i * x i * y i) =
        ∑ i : Fin n,
          w i * ((xNext i - x i) * midY i +
            midX i * (yNext i - y i)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [midX, midY]
              ring
      _ = ∑ i : Fin n,
          τ * (w i *
            (midY i * finiteModeCoupling VLeft midX i +
             midX i * finiteModeCoupling VRight midY i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hstepX i, hstepY i]
              ring
      _ = τ *
          ((∑ i : Fin n, w i * midY i *
            finiteModeCoupling VLeft midX i) +
           (∑ i : Fin n, w i * midX i *
            finiteModeCoupling VRight midY i)) := by
              rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              ring
  have hdiff :
      (∑ i : Fin n, w i * xNext i * yNext i) -
        (∑ i : Fin n, w i * x i * y i) = 0 := by
    rw [hbalance, hpower]
    ring
  exact sub_eq_zero.mp hdiff


/-- Two implicit-midpoint trajectories may use different step sizes
and different coupling matrices while preserving their weighted
bilinear pairing. The required cancellation is imposed on the
step-size-scaled generators, so neither unscaled coupling needs to
be skew-adjoint and the two step sizes need not agree.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, two real step sizes, two real coupling matrices, two
implicit-midpoint transitions using their respective step sizes and
couplings, and the scaled cross-adjoint condition
w_i * (τLeft * VLeft_ij) = -w_j * (τRight * VRight_ji).
No positivity or nondegeneracy of the weights, nor restriction on
either step size, is required. -/
theorem finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_independent_steps_eq
    {n : ℕ} (w : Fin n → ℝ)
    (x xNext y yNext : Fin n → ℝ)
    (VLeft VRight : Fin n → Fin n → ℝ)
    (τLeft τRight : ℝ)
    (hscaledCrossAdjoint : ∀ i j,
      w i * (τLeft * VLeft i j) =
        -(w j * (τRight * VRight j i)))
    (hstepX : ∀ i,
      xNext i - x i =
        τLeft * finiteModeCoupling VLeft
          (fun j => (xNext j + x j) / 2) i)
    (hstepY : ∀ i,
      yNext i - y i =
        τRight * finiteModeCoupling VRight
          (fun j => (yNext j + y j) / 2) i) :
    (∑ i : Fin n, w i * xNext i * yNext i) =
      ∑ i : Fin n, w i * x i * y i := by
  let WLeft : Fin n → Fin n → ℝ :=
    fun i j => τLeft * VLeft i j
  let WRight : Fin n → Fin n → ℝ :=
    fun i j => τRight * VRight i j
  have hskew : ∀ i j, w i * WLeft i j = -(w j * WRight j i) := by
    intro i j
    exact hscaledCrossAdjoint i j
  have hleft : ∀ i,
      xNext i - x i =
        1 * finiteModeCoupling WLeft
          (fun j => (xNext j + x j) / 2) i := by
    intro i
    simpa [WLeft, finiteModeCoupling, Finset.mul_sum, mul_assoc] using
      hstepX i
  have hright : ∀ i,
      yNext i - y i =
        1 * finiteModeCoupling WRight
          (fun j => (yNext j + y j) / 2) i := by
    intro i
    simpa [WRight, finiteModeCoupling, Finset.mul_sum, mul_assoc] using
      hstepY i
  exact finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_eq
    w x xNext y yNext WLeft WRight 1 hskew hleft hright


/-- Under two possibly different real diagonal Schrödinger generators
and independent real evolution times, the coordinate cross-coherence
is multiplied by the exact relative spectral phase. This identifies
the local phase mismatch even when the initial cross-coherence is
nonzero; conservation is recovered precisely when this phase factor
acts trivially on that coherence.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times, two
arbitrary complex amplitude profiles, and one selected coordinate.
No positivity, spectral nondegeneracy, or normalization assumption
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (f g : Fin n → ℂ) (i : Fin n) :
    star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
        eigenvalueLeft f i) *
      finiteDiagonalSchrodingerEvolution (tRight : ℂ)
        eigenvalueRight g i =
    Complex.exp
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))) *
      (star (f i) * g i) := by
  simp only [finiteDiagonalSchrodingerEvolution]
  have hexp :
      star (Complex.exp ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ)))) =
        Complex.exp (star ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ)))) := by
    simp only [Complex.star_def]
    exact (Complex.exp_conj _).symm
  rw [star_mul, hexp]
  calc
    star (f i) *
        Complex.exp (star ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ)))) *
        (Complex.exp ((tRight : ℂ) *
          (-Complex.I * (eigenvalueRight i : ℂ))) * g i) =
      (Complex.exp (star ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ)))) *
        Complex.exp ((tRight : ℂ) *
          (-Complex.I * (eigenvalueRight i : ℂ)))) *
        (star (f i) * g i) := by
          ring
    _ = Complex.exp
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))) *
        (star (f i) * g i) := by
          rw [← Complex.exp_add]



/-- Independent real-time diagonal Schrödinger evolutions preserve
the magnitude of each coordinate's cross-coherence, even when the
two states use different spectral profiles and different durations.
The relative phase may rotate the complex coherence, but cannot
change its magnitude.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
arbitrary complex initial amplitudes, and one selected coordinate.
No positivity, spectral nondegeneracy, or normalization assumption
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_pointwise_coherence_magnitude
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (f g : Fin n → ℂ) (i : Fin n) :
    ‖star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
        eigenvalueLeft f i) *
      finiteDiagonalSchrodingerEvolution (tRight : ℂ)
        eigenvalueRight g i‖ =
    ‖star (f i) * g i‖ := by
  have hleft :
      ‖finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i‖ = ‖f i‖ := by
    simp only [finiteDiagonalSchrodingerEvolution, norm_mul,
      Complex.norm_exp]
    have hreal :
        (((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ))).re) = 0 := by
      simp
    rw [hreal]
    simp
  have hright :
      ‖finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i‖ = ‖g i‖ := by
    simp only [finiteDiagonalSchrodingerEvolution, norm_mul,
      Complex.norm_exp]
    have hreal :
        (((tRight : ℂ) *
          (-Complex.I * (eigenvalueRight i : ℂ))).re) = 0 := by
      simp
    rw [hreal]
    simp
  calc
    ‖star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
        eigenvalueLeft f i) *
      finiteDiagonalSchrodingerEvolution (tRight : ℂ)
        eigenvalueRight g i‖ =
      ‖finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i‖ *
        ‖finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i‖ := by
            rw [norm_mul, norm_star]
    _ = ‖f i‖ * ‖g i‖ := by rw [hleft, hright]
    _ = ‖star (f i) * g i‖ := by simp [norm_mul]


/-- Exact criterion for preservation of a local cross-coherence under
two independent real-time diagonal Schrödinger evolutions: it is
preserved precisely when the initial coherence vanishes or the
relative spectral phase is the identity.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
arbitrary complex initial amplitudes, and one selected coordinate.
No positivity, spectral nondegeneracy, or normalization assumption
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_pointwise_coherence_preserved_iff_phase_or_zero
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (f g : Fin n → ℂ) (i : Fin n) :
    (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
        eigenvalueLeft f i) *
      finiteDiagonalSchrodingerEvolution (tRight : ℂ)
        eigenvalueRight g i =
      star (f i) * g i) ↔
    (star (f i) * g i = 0 ∨
      Complex.exp
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))) = 1) := by
  let coherence : ℂ := star (f i) * g i
  let phase : ℂ :=
    Complex.exp
      (star ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ))) +
        (tRight : ℂ) *
          (-Complex.I * (eigenvalueRight i : ℂ)))
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  change (phase * coherence = coherence) ↔
    (coherence = 0 ∨ phase = 1)
  constructor
  · intro h
    by_cases hc : coherence = 0
    · exact Or.inl hc
    · right
      have hzero : (phase - 1) * coherence = 0 := by
        calc
          (phase - 1) * coherence =
              phase * coherence - coherence := by ring
          _ = 0 := by rw [h]; ring
      rcases mul_eq_zero.mp hzero with hp | hc'
      · exact sub_eq_zero.mp hp
      · exact (hc hc').elim
  · intro h
    rcases h with hc | hp
    · simp [hc]
    · simp [hp]



/-- Exact finite balance criterion for a complex weighted cross-pairing
under two independent real-time diagonal Schrödinger evolutions.
Unlike the supportwise phase-matching sufficient condition, this
criterion permits nontrivial cancellations between coordinates:
the total pairing is conserved exactly when the weighted sum of
local phase defects vanishes.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
arbitrary complex coordinate weights and initial amplitudes. No
positivity, supportwise phase matching, or normalization assumption
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_iff_zero
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i)) =
      ∑ i : Fin n, weight i * (star (f i) * g i) ↔
    (∑ i : Fin n, weight i *
      ((Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))-1) *
        (star (f i) * g i))) = 0 := by
  let phase : Fin n → ℂ := fun i =>
    Complex.exp
      (star ((tLeft : ℂ) *
          (-Complex.I * (eigenvalueLeft i : ℂ))) +
        (tRight : ℂ) *
          (-Complex.I * (eigenvalueRight i : ℂ)))
  have htransport : ∀ i : Fin n,
      star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i =
      phase i * (star (f i) * g i) := by
    intro i
    exact finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport
      tLeft tRight eigenvalueLeft eigenvalueRight f g i
  have hleft :
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) =
      ∑ i : Fin n, weight i *
        (phase i * (star (f i) * g i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [htransport i]
  have hdefect :
      (∑ i : Fin n, weight i *
        ((phase i - 1) * (star (f i) * g i))) =
      (∑ i : Fin n, weight i *
        (phase i * (star (f i) * g i))) -
      (∑ i : Fin n, weight i * (star (f i) * g i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hleft]
  constructor
  · intro h
    rw [hdefect, h]
    ring
  · intro h
    have hzero :
        (∑ i : Fin n, weight i *
          (phase i * (star (f i) * g i))) -
        (∑ i : Fin n, weight i * (star (f i) * g i)) = 0 := by
      rw [← hdefect]
      exact h
    exact sub_eq_zero.mp hzero


/-- Sequential real-time diagonal Schrödinger evolutions with
different spectral profiles combine into a single diagonal evolution
whose coordinatewise spectral phase is the sum of the two
time-weighted spectral contributions. This is the finite composition
law for piecewise-constant, mutually commuting diagonal generators.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times, and
an arbitrary complex initial amplitude profile. No spectral
nondegeneracy, sign, or normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_compose_different_spectra
    {n : ℕ} (s t : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (f : Fin n → ℂ) :
    finiteDiagonalSchrodingerEvolution (s : ℂ) eigenvalueLeft
      (finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalueRight f) =
    finiteDiagonalSchrodingerEvolution (1 : ℂ)
      (fun i => s * eigenvalueLeft i + t * eigenvalueRight i) f := by
  funext i
  simp only [finiteDiagonalSchrodingerEvolution]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- Exact finite phase-defect balance for a complex weighted cross-pairing
under two independent real-time diagonal Schrödinger evolutions.
The change in the total pairing is exactly the sum of the coordinatewise
relative-phase defects weighted by the initial local coherences. This
identity allows cancellations between coordinates and does not require
phase matching on the support.

**Assumptions:** a finite coordinate type, two arbitrary real diagonal
spectral profiles, two arbitrary real evolution times, arbitrary complex
coordinate weights, and arbitrary complex initial amplitudes. No
positivity, supportwise phase matching, or normalization assumption
is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_exact_phase_defect_balance
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i)) =
    ∑ i : Fin n, weight i *
      ((Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) - 1) *
        (star (f i) * g i)) := by
  have htransport : ∀ i : Fin n,
      star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i =
      Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
        (star (f i) * g i) := by
    intro i
    exact finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport
      tLeft tRight eigenvalueLeft eigenvalueRight f g i
  rw [show
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) =
      ∑ i : Fin n, weight i *
        (Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (f i) * g i)) by
    apply Finset.sum_congr rfl
    intro i hi
    rw [htransport i]]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring


/-- The weighted cross-pairing phase defect obeys an exact two-interval
cocycle law. The defect accumulated over two successive independent
real-time evolutions equals the first-interval defect plus the
second-interval defect transported by the first interval's relative
spectral phase. This retains interference information and does not
require the two spectra or the two interval durations to agree.

**Assumptions:** a finite complex amplitude space, arbitrary real
diagonal spectra, arbitrary real interval durations, and arbitrary
complex coordinate weights. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_cocycle
    {n : ℕ} (tLeft sLeft tRight sRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    let phase (a b : ℝ) (i : Fin n) :=
      Complex.exp
        (star ((a : ℂ) * (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (b : ℂ) * (-Complex.I * (eigenvalueRight i : ℂ)))
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution
          ((tLeft + sLeft : ℝ) : ℂ) eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution
          ((tRight + sRight : ℝ) : ℂ) eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i)) =
    ((∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i))) +
    ∑ i : Fin n, weight i *
      (phase tLeft tRight i) *
      (phase sLeft sRight i - 1) *
      (star (f i) * g i) := by
  intro phase
  dsimp only [phase]
  have hcombined :=
    finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_exact_phase_defect_balance
      (tLeft + sLeft) (tRight + sRight)
      eigenvalueLeft eigenvalueRight weight f g
  have hfirst :=
    finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_exact_phase_defect_balance
      tLeft tRight eigenvalueLeft eigenvalueRight weight f g
  have hphase (i : Fin n) :
      Complex.exp
          (star (((tLeft + sLeft : ℝ) : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            ((tRight + sRight : ℝ) : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) =
        Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          Complex.exp
            (star ((sLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (sRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, star_add]
    ring
  rw [hcombined, hfirst]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hphase i]
  ring

/-- Quantitative stability bound for the finite complex weighted
cross-pairing under two independent real-time diagonal Schrödinger
evolutions. The absolute change is bounded by the sum of the absolute
coordinatewise phase defects weighted by the initial coherence
magnitudes. In particular, cancellations can only improve this bound.

**Assumptions:** a finite coordinate type, two arbitrary real diagonal
spectral profiles, two arbitrary real evolution times, arbitrary complex
coordinate weights, and arbitrary complex initial amplitudes. No
positivity, phase matching, or normalization assumption is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_norm_bound
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    ‖(∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i))‖ ≤
    ∑ i : Fin n,
      ‖weight i‖ *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) - 1‖ *
        ‖f i‖ * ‖g i‖ := by
  rw [finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_exact_phase_defect_balance]
  calc
    ‖∑ i : Fin n, weight i *
        ((Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) - 1) *
          (star (f i) * g i))‖ ≤
        ∑ i : Fin n,
          ‖weight i *
            ((Complex.exp
                (star ((tLeft : ℂ) *
                    (-Complex.I * (eigenvalueLeft i : ℂ))) +
                  (tRight : ℂ) *
                    (-Complex.I * (eigenvalueRight i : ℂ))) - 1) *
              (star (f i) * g i))‖ := by
      exact norm_sum_le (Finset.univ) _
    _ = ∑ i : Fin n,
          ‖weight i‖ *
            ‖Complex.exp
                (star ((tLeft : ℂ) *
                    (-Complex.I * (eigenvalueLeft i : ℂ))) +
                  (tRight : ℂ) *
                    (-Complex.I * (eigenvalueRight i : ℂ))) - 1‖ *
            ‖f i‖ * ‖g i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [norm_mul, norm_star]
      ring


/-- A uniform bound on every coordinate's relative phase defect gives
a dimension-independent weighted cross-pairing stability estimate.
The total change is controlled by the common phase-defect bound times
the initial weighted coherence mass. Unlike the coordinatewise sum
bound, this separates spectral-phase control from the amplitudes and
weights, allowing one phase estimate to be reused across all finite
coordinates.

**Assumptions:** a finite coordinate type, two arbitrary real diagonal
spectral profiles, two arbitrary real evolution times, arbitrary
complex coordinate weights and initial amplitudes, and a real uniform bound on the coordinatewise
phase defects. No positivity
or normalization of the weights or amplitudes is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_uniform_phase_defect_bound
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) (δ : ℝ)
    (hphase : ∀ i : Fin n,
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) - 1‖ ≤ δ) :
    ‖(∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i))‖ ≤
      δ * (∑ i : Fin n, ‖weight i‖ * ‖f i‖ * ‖g i‖) := by
  have hterm : ∀ i : Fin n,
      ‖weight i‖ *
          ‖Complex.exp
              (star ((tLeft : ℂ) *
                  (-Complex.I * (eigenvalueLeft i : ℂ))) +
                (tRight : ℂ) *
                  (-Complex.I * (eigenvalueRight i : ℂ))) - 1‖ *
          ‖f i‖ * ‖g i‖ ≤
        δ * (‖weight i‖ * ‖f i‖ * ‖g i‖) := by
    intro i
    have hc : 0 ≤ ‖weight i‖ * ‖f i‖ * ‖g i‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hphase i) hc
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  calc
    ‖(∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) -
        (∑ i : Fin n, weight i * (star (f i) * g i))‖ ≤
      ∑ i : Fin n,
        ‖weight i‖ *
          ‖Complex.exp
              (star ((tLeft : ℂ) *
                  (-Complex.I * (eigenvalueLeft i : ℂ))) +
                (tRight : ℂ) *
                  (-Complex.I * (eigenvalueRight i : ℂ))) - 1‖ *
          ‖f i‖ * ‖g i‖ :=
      finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_norm_bound
        tLeft tRight eigenvalueLeft eigenvalueRight weight f g
    _ ≤ ∑ i : Fin n, δ * (‖weight i‖ * ‖f i‖ * ‖g i‖) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hterm i
    _ = δ * (∑ i : Fin n, ‖weight i‖ * ‖f i‖ * ‖g i‖) := by
      rw [Finset.mul_sum]





/-- Two-interval stability estimate for a finite complex weighted
cross-pairing under independent real-time diagonal Schrödinger
evolutions. The total change over the combined intervals is bounded
by the first interval's coordinatewise phase-defect budget plus the
second interval's budget transported by the first relative phase.
This gives a compositional error estimate without requiring phase
matching, positivity, or normalization.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, four arbitrary real interval durations,
arbitrary complex coordinate weights and initial amplitudes. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_two_interval_stability_bound
    {n : ℕ} (tLeft sLeft tRight sRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    let phase (a b : ℝ) (i : Fin n) :=
      Complex.exp
        (star ((a : ℂ) * (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (b : ℂ) * (-Complex.I * (eigenvalueRight i : ℂ)))
    ‖(∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution
            ((tLeft + sLeft : ℝ) : ℂ) eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution
            ((tRight + sRight : ℝ) : ℂ) eigenvalueRight g i)) -
      (∑ i : Fin n, weight i * (star (f i) * g i))‖ ≤
      (∑ i : Fin n,
        ‖weight i‖ * ‖phase tLeft tRight i - 1‖ *
          ‖f i‖ * ‖g i‖) +
      (∑ i : Fin n,
        ‖weight i‖ * ‖phase tLeft tRight i‖ *
          ‖phase sLeft sRight i - 1‖ *
          ‖f i‖ * ‖g i‖) := by
  intro phase
  have hfirst :
      ‖(∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) -
        (∑ i : Fin n, weight i * (star (f i) * g i))‖ ≤
        ∑ i : Fin n,
          ‖weight i‖ * ‖phase tLeft tRight i - 1‖ *
            ‖f i‖ * ‖g i‖ := by
    simpa [phase] using
      finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_norm_bound
        tLeft tRight eigenvalueLeft eigenvalueRight weight f g
  have hsecond :
      ‖∑ i : Fin n, weight i *
          phase tLeft tRight i *
          (phase sLeft sRight i - 1) *
          (star (f i) * g i)‖ ≤
        ∑ i : Fin n,
          ‖weight i‖ * ‖phase tLeft tRight i‖ *
            ‖phase sLeft sRight i - 1‖ *
            ‖f i‖ * ‖g i‖ := by
    calc
      ‖∑ i : Fin n, weight i *
          phase tLeft tRight i *
          (phase sLeft sRight i - 1) *
          (star (f i) * g i)‖ ≤
        ∑ i : Fin n, ‖weight i *
          phase tLeft tRight i *
          (phase sLeft sRight i - 1) *
          (star (f i) * g i)‖ :=
        norm_sum_le _ _
      _ = ∑ i : Fin n,
          ‖weight i‖ * ‖phase tLeft tRight i‖ *
            ‖phase sLeft sRight i - 1‖ *
            ‖f i‖ * ‖g i‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [norm_mul, norm_star]
        ring
  rw [finiteDiagonalSchrodingerEvolution_real_time_cross_pairing_phase_defect_cocycle]
  calc
    ‖((∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) -
        (∑ i : Fin n, weight i * (star (f i) * g i))) +
        (∑ i : Fin n, weight i *
          phase tLeft tRight i *
          (phase sLeft sRight i - 1) *
          (star (f i) * g i))‖ ≤
      ‖(∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) -
        (∑ i : Fin n, weight i * (star (f i) * g i))‖ +
      ‖∑ i : Fin n, weight i *
          phase tLeft tRight i *
          (phase sLeft sRight i - 1) *
          (star (f i) * g i)‖ := norm_add_le _ _
    _ ≤
      (∑ i : Fin n,
        ‖weight i‖ * ‖phase tLeft tRight i - 1‖ *
          ‖f i‖ * ‖g i‖) +
      (∑ i : Fin n,
        ‖weight i‖ * ‖phase tLeft tRight i‖ *
          ‖phase sLeft sRight i - 1‖ *
          ‖f i‖ * ‖g i‖) :=
      add_le_add hfirst hsecond




/-- A common shift of the two real diagonal spectra leaves their
equal-time complex weighted cross-pairing unchanged. Each state
acquires the same global phase, which cancels in the conjugate-linear
first slot and linear second slot. The spectra themselves need not
coincide, and the weights and amplitudes are arbitrary.

**Assumptions:** a finite coordinate type, arbitrary real diagonal
spectral profiles, one common real evolution time, an arbitrary real
common spectral offset, and arbitrary complex weights and amplitudes.
No support restriction, positivity, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_invariant
    {n : ℕ} (t c : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (t : ℂ)
          (fun j => eigenvalueLeft j + c) f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ)
          (fun j => eigenvalueRight j + c) g i)) =
    ∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (t : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (t : ℂ)
          eigenvalueRight g i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  congr 2
  simp only [Complex.ofReal_add, mul_add, star_add]
  congr 1
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal]
  ring




/-- A common real shift of two diagonal spectra transforms an
independently timed complex weighted cross-pairing by one global
relative phase. The equal-time invariance law is the special case
where this phase is one. This describes precisely how changing the
common spectral origin affects cross-state interference when the
two evolutions run for different durations.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
an arbitrary real common spectral offset, and arbitrary complex
coordinate weights and amplitudes. No support restriction,
positivity, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_phase_covariant
    {n : ℕ} (tLeft tRight c : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          (fun j => eigenvalueLeft j + c) f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          (fun j => eigenvalueRight j + c) g i)) =
    Complex.exp
        (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
          (tRight : ℂ) * (-Complex.I * (c : ℂ))) *
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)) := by
  let shiftPhase : ℂ :=
    Complex.exp
      (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
        (tRight : ℂ) * (-Complex.I * (c : ℂ)))
  have hphase (i : Fin n) :
      Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * ((eigenvalueLeft i + c : ℝ) : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * ((eigenvalueRight i + c : ℝ) : ℂ))) =
        shiftPhase *
          Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_add, mul_add, star_add]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  calc
    (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            (fun j => eigenvalueLeft j + c) f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            (fun j => eigenvalueRight j + c) g i)) =
      ∑ i : Fin n, weight i *
        (shiftPhase *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
          finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
        rw [hphase i]
        ring
    _ = shiftPhase *
        (∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring


/-- Exact sensitivity of the independently timed complex weighted
cross-pairing to a common real shift of both diagonal spectra. The
norm of the change is exactly the modulus of the induced relative
phase defect multiplied by the norm of the unshifted pairing. Thus
the covariance law yields a sharp quantitative identity, not merely
an upper estimate.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
an arbitrary real common spectral offset, and arbitrary complex
coordinate weights and amplitudes. No positivity, support, or
normalization assumption is imposed. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_exact_variation_norm
    {n : ℕ} (tLeft tRight c : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    ‖(∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            (fun j => eigenvalueLeft j + c) f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            (fun j => eigenvalueRight j + c) g i)) -
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i))‖ =
      ‖Complex.exp
          (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
            (tRight : ℂ) * (-Complex.I * (c : ℂ))) - 1‖ *
        ‖∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)‖ := by
  rw [finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_phase_covariant]
  calc
    ‖Complex.exp
          (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
            (tRight : ℂ) * (-Complex.I * (c : ℂ))) *
        (∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)) -
      (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i))‖ =
      ‖(Complex.exp
          (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
            (tRight : ℂ) * (-Complex.I * (c : ℂ))) - 1) *
        (∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i))‖ := by
        congr 1
        ring
    _ = ‖Complex.exp
          (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
            (tRight : ℂ) * (-Complex.I * (c : ℂ))) - 1‖ *
        ‖∑ i : Fin n, weight i *
          (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
              eigenvalueLeft f i) *
            finiteDiagonalSchrodingerEvolution (tRight : ℂ)
              eigenvalueRight g i)‖ := norm_mul _ _


/-- A common real spectral shift leaves an independently timed
complex weighted cross-pairing unchanged exactly in the two
degenerate cases: the induced relative phase is one, or the
unshifted cross-pairing vanishes. This distinguishes genuine
phase cancellation from a zero-interference state.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times,
an arbitrary real common spectral offset, and arbitrary complex
coordinate weights and amplitudes. No positivity, support, or
normalization assumption is imposed. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_preserved_iff_phase_or_zero
    {n : ℕ} (tLeft tRight c : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (let phase := Complex.exp
        (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
          (tRight : ℂ) * (-Complex.I * (c : ℂ)))
     let pairing := ∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i)
     (∑ i : Fin n, weight i *
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            (fun j => eigenvalueLeft j + c) f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            (fun j => eigenvalueRight j + c) g i)) = pairing ↔
       phase = 1 ∨ pairing = 0) := by
  dsimp only
  rw [finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_phase_covariant]
  constructor
  · intro h
    have hmul :
        (Complex.exp
            (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
              (tRight : ℂ) * (-Complex.I * (c : ℂ))) - 1) *
          (∑ i : Fin n, weight i *
            (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
                eigenvalueLeft f i) *
              finiteDiagonalSchrodingerEvolution (tRight : ℂ)
                eigenvalueRight g i)) = 0 := by
      calc
        _ =
          Complex.exp
              (star ((tLeft : ℂ) * (-Complex.I * (c : ℂ))) +
                (tRight : ℂ) * (-Complex.I * (c : ℂ))) *
            (∑ i : Fin n, weight i *
              (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
                  eigenvalueLeft f i) *
                finiteDiagonalSchrodingerEvolution (tRight : ℂ)
                  eigenvalueRight g i)) -
          (∑ i : Fin n, weight i *
            (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
                eigenvalueLeft f i) *
              finiteDiagonalSchrodingerEvolution (tRight : ℂ)
                eigenvalueRight g i)) := by ring
        _ = 0 := by rw [h]; ring
    rcases mul_eq_zero.mp hmul with hphase | hpairing
    · left
      exact sub_eq_zero.mp hphase
    · right
      exact hpairing
  · rintro (hphase | hpairing)
    · rw [hphase]
      simp
    · rw [hpairing]
      simp


/-- Composition law for common spectral-origin shifts of an
independently timed finite complex cross-pairing. Shifting both
diagonal spectra by the sum of two real offsets is equivalent to
multiplying the original pairing by the two relative phase factors
in succession. Thus common spectral shifts act compositionally even
when the two states evolve for different times.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectral profiles, two arbitrary real evolution times, two
arbitrary real common spectral offsets, and arbitrary complex
coordinate weights and initial amplitudes. No positivity, support,
or normalization assumption is imposed. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_compose
    {n : ℕ} (tLeft tRight c₁ c₂ : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          (fun j => eigenvalueLeft j + (c₁ + c₂)) f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          (fun j => eigenvalueRight j + (c₁ + c₂)) g i)) =
      Complex.exp
          (star ((tLeft : ℂ) * (-Complex.I * (c₁ : ℂ))) +
            (tRight : ℂ) * (-Complex.I * (c₁ : ℂ))) *
        (Complex.exp
            (star ((tLeft : ℂ) * (-Complex.I * (c₂ : ℂ))) +
              (tRight : ℂ) * (-Complex.I * (c₂ : ℂ))) *
          (∑ i : Fin n, weight i *
            (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
                eigenvalueLeft f i) *
              finiteDiagonalSchrodingerEvolution (tRight : ℂ)
                eigenvalueRight g i))) := by
  rw [finiteDiagonalSchrodingerEvolution_real_time_common_spectral_shift_cross_pairing_phase_covariant]
  conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_add, mul_add, star_add]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal]
  ring



/-- A finite real-diagonal Schrödinger evolution preserves every
coordinate-weighted aggregate of squared cross-coherence magnitudes,
even when the two states evolve for different real times under
different real spectral profiles. This is a weighted intensity
invariant for the full finite coherence profile, not merely a
coordinatewise statement.

**Assumptions:** a finite coordinate type, arbitrary real weights,
two arbitrary real diagonal spectral profiles, two arbitrary real
evolution times, and arbitrary complex initial amplitudes. No
positivity of the weights, spectral nondegeneracy, or state
normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_cross_coherence_intensity
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
          eigenvalueLeft f i) *
        finiteDiagonalSchrodingerEvolution (tRight : ℂ)
          eigenvalueRight g i‖ ^ 2) =
    ∑ i : Fin n, weight i * ‖star (f i) * g i‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteDiagonalSchrodingerEvolution_real_time_preserves_pointwise_coherence_magnitude]



/-- Two finite cross-coherence profiles transported by the same pair
of real diagonal Schrödinger evolutions retain their weighted
squared-distance. Each coordinate acquires the same unit relative
phase in both profiles, so their difference is rotated without
changing its magnitude. This is a profile-level isometry, stronger
than preservation of each profile's coordinate magnitudes.

**Assumptions:** a finite coordinate type, arbitrary real
coordinate weights, two arbitrary real diagonal spectra, two
arbitrary real evolution times, and four arbitrary complex initial
amplitude profiles. No positivity of weights, spectral
nondegeneracy, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_distance
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ 2) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  calc
    weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (f i) * g i) -
          Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (u i) * v i)‖ ^ 2 =
      weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ ^ 2 := by
          congr 2
          ring
    _ = weight i * ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ 2 := by
          rw [norm_mul, hphase]
          simp


/-- The fourth moment of the separation between two finite
cross-coherence profiles is invariant under a common pair of real
diagonal Schrödinger evolutions. This controls a higher-order
dispersion statistic, not only the weighted quadratic profile
distance: every coordinate separation is rotated by the same
unit-modulus factor before its magnitude is taken.

**Assumptions:** a finite coordinate type, arbitrary real
coordinate weights, two arbitrary real diagonal spectra, two
arbitrary real evolution times, and four arbitrary complex initial
amplitude profiles. No positivity of weights, spectral
nondegeneracy, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_fourth_moment
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ 4) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ 4 := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, hmag]



/-- Every natural-order weighted moment of the separation between
two finite cross-coherence profiles is invariant under a common pair
of real diagonal Schrödinger evolutions. The coordinatewise relative
phase is unitary, so the result extends the quadratic and fourth
moments to an arbitrary natural exponent.

**Assumptions:** a finite coordinate type, an arbitrary natural
moment order, arbitrary real coordinate weights, two arbitrary real
diagonal spectra, two arbitrary real evolution times, and four
arbitrary complex initial amplitude profiles. No positivity of the
weights, spectral nondegeneracy, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_moment
    {n : ℕ} (p : ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ p) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ p := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, hmag]



/-- Coordinate-dependent natural moments of two finite
cross-coherence profiles are jointly invariant under the same pair
of real diagonal Schrödinger evolutions. Unlike a single global
moment order, each coordinate may use its own exponent, so arbitrary
finite mixtures of heterogeneous moment orders are covered.

**Assumptions:** a finite coordinate type, an arbitrary natural
moment-order function, arbitrary real coordinate weights, two
arbitrary real diagonal spectra, two arbitrary real evolution times,
and four arbitrary complex initial amplitude profiles. No positivity
of weights, spectral nondegeneracy, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_coordinatewise_moment
    {n : ℕ} (p : Fin n → ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ (p i)) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, hmag]



/-- Coordinate-dependent natural moments of two finite
cross-coherence profiles remain invariant under a common pair of real
diagonal Schrödinger evolutions even when the coordinate weights are
complex. Thus the conserved finite observable may retain both
amplitude and phase information in its weights, while each coordinate
uses an independent moment order.

**Assumptions:** a finite coordinate type, an arbitrary natural
moment-order function, arbitrary complex coordinate weights, two
arbitrary real diagonal spectra, two arbitrary real evolution times,
and four arbitrary complex initial amplitude profiles. No positivity,
spectral nondegeneracy, or normalization is required. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_complex_weighted_coherence_profile_coordinatewise_moment
    {n : ℕ} (p : Fin n → ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight : Fin n → ℂ) (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ (p i)) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, hmag]


/--
Two finite cross-coherence profiles retain their coordinatewise
squared separation under the same pair of real diagonal Schrödinger
evolutions even when each coordinate is assigned an arbitrary complex
weight. The common unit relative phase cancels from each profile
difference's magnitude, while complex weights preserve phase-sensitive
linear combinations of those squared separations.

**Assumptions:** a finite coordinate type, arbitrary complex
coordinate weights, two arbitrary real diagonal spectra, two
arbitrary real evolution times, and four arbitrary complex initial
amplitude profiles. No positivity, spectral nondegeneracy, or
normalization is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_complex_weighted_coherence_profile_distance
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight : Fin n → ℂ) (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ 2) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, hmag]



/--
A finite complex-weighted mixed moment formed from two independently
chosen cross-coherence profile differences is invariant under the
same pair of real diagonal Schrödinger evolutions. Each difference may
use its own coordinatewise natural exponent, so this couples two
heterogeneous dispersion profiles without requiring equal moment
orders or real weights.

**Assumptions:** a finite coordinate type, two arbitrary natural
moment-order functions, arbitrary complex coordinate weights, two
arbitrary real diagonal spectra, two arbitrary real evolution times,
and eight arbitrary complex initial amplitude profiles. No positivity,
spectral nondegeneracy, or normalization is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_complex_weighted_coherence_profile_mixed_moment
    {n : ℕ} (p q : Fin n → ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (weight : Fin n → ℂ)
    (f g u v a b c d : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ (p i) *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft a i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight b i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft c i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight d i)‖ ^ (q i)) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) *
      ‖(star (a i) * b i) - (star (c i) * d i)‖ ^ (q i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  have hmag₁ :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [norm_mul, hphase]
    simp
  have hmag₂ :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (a i) * b i) - (star (c i) * d i))‖ =
        ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
    rw [norm_mul, hphase]
    simp
  rw [← mul_sub, ← mul_sub, hmag₁, hmag₂]


/--
Two coherence-profile differences may be built from four independently
chosen real diagonal Schrödinger evolutions and still have an invariant
complex-weighted mixed moment, provided the two evolutions forming
each difference have matching relative phase at every coordinate.
This is a finite phase-synchronization selection rule: the spectra and
times need not agree, only their induced coordinatewise phase factors.

**Assumptions:** a finite coordinate type; four arbitrary real
spectral profiles and four arbitrary real evolution times; eight
arbitrary complex amplitude profiles; arbitrary complex coordinate
weights; and coordinatewise equality of the induced phase factors
within each coherence-profile difference. No positivity,
normalization, or spectral nondegeneracy is assumed.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_mixed_moment
    {n : ℕ}
    (tF tG tU tV tA tB tC tD : ℝ)
    (eigF eigG eigU eigV eigA eigB eigC eigD : Fin n → ℝ)
    (w : Fin n → ℂ)
    (f g u v a b c d : Fin n → ℂ)
    (hphase₁ : ∀ i,
      Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ))) =
        Complex.exp
          (star ((tU : ℂ) * (-Complex.I * (eigU i : ℂ))) +
            (tV : ℂ) * (-Complex.I * (eigV i : ℂ))))
    (hphase₂ : ∀ i,
      Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ))) =
        Complex.exp
          (star ((tC : ℂ) * (-Complex.I * (eigC i : ℂ))) +
            (tD : ℂ) * (-Complex.I * (eigD i : ℂ)))) :
    (∑ i : Fin n, w i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ *
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖) =
    ∑ i : Fin n, w i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ *
      ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
  apply Finset.sum_congr rfl
  intro i hi
  have hnorm₁ :
      ‖Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
          (tG : ℂ) * (-Complex.I * (eigG i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hnorm₂ :
      ‖Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
          (tB : ℂ) * (-Complex.I * (eigB i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hmag₁ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ =
      ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₁ i, ← mul_sub, norm_mul, hnorm₁]
    simp
  have hmag₂ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ =
      ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₂ i, ← mul_sub, norm_mul, hnorm₂]
    simp
  rw [hmag₁, hmag₂]



/--
The phase-synchronized complex-weighted mixed-moment invariant remains
valid when each of the two coherence-profile differences is assigned
its own coordinate-dependent natural power. Thus synchronization of
the induced relative phases preserves the full heterogeneous
two-factor moment family, not only the first-power mixed moment.

**Assumptions:** a finite coordinate type; two arbitrary
coordinatewise natural exponent functions; four arbitrary real
spectral profiles and four arbitrary real evolution times; eight
arbitrary complex amplitude profiles; arbitrary complex coordinate
weights; and coordinatewise equality of the induced phase factors
within each coherence-profile difference. No positivity,
normalization, or spectral nondegeneracy is assumed.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_mixed_moment_coordinatewise_powers
    {n : ℕ} (p q : Fin n → ℕ)
    (tF tG tU tV tA tB tC tD : ℝ)
    (eigF eigG eigU eigV eigA eigB eigC eigD : Fin n → ℝ)
    (w : Fin n → ℂ)
    (f g u v a b c d : Fin n → ℂ)
    (hphase₁ : ∀ i,
      Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ))) =
        Complex.exp
          (star ((tU : ℂ) * (-Complex.I * (eigU i : ℂ))) +
            (tV : ℂ) * (-Complex.I * (eigV i : ℂ))))
    (hphase₂ : ∀ i,
      Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ))) =
        Complex.exp
          (star ((tC : ℂ) * (-Complex.I * (eigC i : ℂ))) +
            (tD : ℂ) * (-Complex.I * (eigD i : ℂ)))) :
    (∑ i : Fin n, w i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ ^ (p i) *
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ ^ (q i)) =
    ∑ i : Fin n, w i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) *
      ‖(star (a i) * b i) - (star (c i) * d i)‖ ^ (q i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hnorm₁ :
      ‖Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
          (tG : ℂ) * (-Complex.I * (eigG i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hnorm₂ :
      ‖Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
          (tB : ℂ) * (-Complex.I * (eigB i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hmag₁ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ =
      ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₁ i, ← mul_sub, norm_mul, hnorm₁]
    simp
  have hmag₂ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ =
      ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₂ i, ← mul_sub, norm_mul, hnorm₂]
    simp
  rw [hmag₁, hmag₂]


/--
A finite polynomial superposition of phase-synchronized mixed coherence
moments is invariant under independent real diagonal Schrödinger
evolutions. The polynomial may contain finitely many terms, with each
term carrying its own coordinatewise pair of natural exponents and
its own complex coordinate weights. This extends a single mixed
monomial to an arbitrary finite linear combination without imposing
positivity or normalization on its coefficients or profiles.

**Assumptions:** finite coordinate and polynomial-term types; arbitrary
coordinatewise natural exponent functions for each term; arbitrary
complex coefficients at every term-coordinate pair; eight arbitrary
complex amplitude profiles; eight arbitrary real spectral profiles
and real evolution times; and coordinatewise synchronization of the
two induced relative phases. No positivity, normalization, or
spectral nondegeneracy is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_finite_polynomial_mixed_moment
    {m n : ℕ}
    (p q : Fin m → Fin n → ℕ)
    (tF tG tU tV tA tB tC tD : ℝ)
    (eigF eigG eigU eigV eigA eigB eigC eigD : Fin n → ℝ)
    (weight : Fin m → Fin n → ℂ)
    (f g u v a b c d : Fin n → ℂ)
    (hphase₁ : ∀ i,
      Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ))) =
        Complex.exp
          (star ((tU : ℂ) * (-Complex.I * (eigU i : ℂ))) +
            (tV : ℂ) * (-Complex.I * (eigV i : ℂ))))
    (hphase₂ : ∀ i,
      Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ))) =
        Complex.exp
          (star ((tC : ℂ) * (-Complex.I * (eigC i : ℂ))) +
            (tD : ℂ) * (-Complex.I * (eigD i : ℂ)))) :
    (∑ j : Fin m, ∑ i : Fin n, weight j i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ ^ (p j i) *
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ ^ (q j i)) =
    ∑ j : Fin m, ∑ i : Fin n, weight j i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p j i) *
      ‖(star (a i) * b i) - (star (c i) * d i)‖ ^ (q j i) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hnorm₁ :
      ‖Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
          (tG : ℂ) * (-Complex.I * (eigG i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hnorm₂ :
      ‖Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
          (tB : ℂ) * (-Complex.I * (eigB i : ℂ))).re = 0 := by simp
    rw [hre]
    norm_num
  have hmag₁ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ =
      ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₁ i, ← mul_sub, norm_mul, hnorm₁]
    simp
  have hmag₂ :
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ =
      ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase₂ i, ← mul_sub, norm_mul, hnorm₂]
    simp
  rw [hmag₁, hmag₂]


/--
A finite product of phase-synchronized coherence-profile differences
has an invariant complex-weighted mixed moment under independent
real diagonal Schrödinger evolutions. Every factor may use its own
spectra, four evolution times, and coordinatewise natural exponent.
The synchronization hypothesis is imposed separately for each
factor and coordinate, so the theorem composes any finite number of
the two-profile phase-selection rules into one multiplicative
invariant.

**Assumptions:** finite factor, polynomial-term, and coordinate
types; arbitrary coordinatewise natural exponents; arbitrary complex
weights and amplitude profiles; four arbitrary real spectral profiles
and four real evolution-time profiles for each factor; and equality
of the induced relative phase factors for the two coherence pairs
within each factor-coordinate. No positivity, normalization, or
spectral nondegeneracy is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_finite_product_mixed_moment
    {r m n : ℕ}
    (p : Fin m → Fin r → Fin n → ℕ)
    (tF tG tU tV : Fin r → ℝ)
    (eigF eigG eigU eigV : Fin r → Fin n → ℝ)
    (weight : Fin m → Fin n → ℂ)
    (f g u v : Fin r → Fin n → ℂ)
    (hphase : ∀ l i,
      Complex.exp
          (star ((tF l : ℂ) * (-Complex.I * (eigF l i : ℂ))) +
            (tG l : ℂ) * (-Complex.I * (eigG l i : ℂ))) =
        Complex.exp
          (star ((tU l : ℂ) * (-Complex.I * (eigU l i : ℂ))) +
            (tV l : ℂ) * (-Complex.I * (eigV l i : ℂ)))) :
    (∑ j : Fin m, ∑ i : Fin n, weight j i *
      ∏ l : Fin r,
        ‖(star (finiteDiagonalSchrodingerEvolution
              (tF l : ℂ) (eigF l) (f l) i) *
            finiteDiagonalSchrodingerEvolution
              (tG l : ℂ) (eigG l) (g l) i) -
          (star (finiteDiagonalSchrodingerEvolution
              (tU l : ℂ) (eigU l) (u l) i) *
            finiteDiagonalSchrodingerEvolution
              (tV l : ℂ) (eigV l) (v l) i)‖ ^ (p j l i)) =
    ∑ j : Fin m, ∑ i : Fin n, weight j i *
      ∏ l : Fin r,
        ‖(star (f l i) * g l i) - (star (u l i) * v l i)‖ ^ (p j l i) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  have hnorm :
      ‖Complex.exp
          (star ((tF l : ℂ) *
              (-Complex.I * (eigF l i : ℂ))) +
            (tG l : ℂ) *
              (-Complex.I * (eigG l i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre :
        (star ((tF l : ℂ) *
            (-Complex.I * (eigF l i : ℂ))) +
          (tG l : ℂ) *
            (-Complex.I * (eigG l i : ℂ))).re = 0 := by
      simp
    rw [hre]
    norm_num
  have hmag :
      ‖(star (finiteDiagonalSchrodingerEvolution
            (tF l : ℂ) (eigF l) (f l) i) *
          finiteDiagonalSchrodingerEvolution
            (tG l : ℂ) (eigG l) (g l) i) -
        (star (finiteDiagonalSchrodingerEvolution
            (tU l : ℂ) (eigU l) (u l) i) *
          finiteDiagonalSchrodingerEvolution
            (tV l : ℂ) (eigV l) (v l) i)‖ =
      ‖(star (f l i) * g l i) - (star (u l i) * v l i)‖ := by
    rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
      ← hphase l i, ← mul_sub, norm_mul, hnorm]
    simp
  rw [hmag]


/--
The finite-product mixed-moment invariant requires phase synchronization
only on coordinates that actually carry a nonzero complex weight.
Coordinates annihilated by every polynomial-term weight impose no
spectral phase constraint, while every contributing coordinate retains
the full factorwise synchronization condition.

**Assumptions:** finite factor, polynomial-term, and coordinate types;
arbitrary coordinatewise natural exponents; arbitrary complex weights
and amplitude profiles; four arbitrary real spectral profiles and four
real evolution-time profiles for each factor; and equality of the
induced relative phase factors for each factor-coordinate pair whenever
at least one polynomial term has nonzero weight at that coordinate.
No positivity, normalization, or spectral nondegeneracy is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_finite_product_mixed_moment_on_weight_support
    {r m n : ℕ}
    (p : Fin m → Fin r → Fin n → ℕ)
    (tF tG tU tV : Fin r → ℝ)
    (eigF eigG eigU eigV : Fin r → Fin n → ℝ)
    (weight : Fin m → Fin n → ℂ)
    (f g u v : Fin r → Fin n → ℂ)
    (hphase : ∀ j l i, weight j i ≠ 0 →
      Complex.exp
          (star ((tF l : ℂ) * (-Complex.I * (eigF l i : ℂ))) +
            (tG l : ℂ) * (-Complex.I * (eigG l i : ℂ))) =
        Complex.exp
          (star ((tU l : ℂ) * (-Complex.I * (eigU l i : ℂ))) +
            (tV l : ℂ) * (-Complex.I * (eigV l i : ℂ)))) :
    (∑ j : Fin m, ∑ i : Fin n, weight j i *
      ∏ l : Fin r,
        ‖(star (finiteDiagonalSchrodingerEvolution
              (tF l : ℂ) (eigF l) (f l) i) *
            finiteDiagonalSchrodingerEvolution
              (tG l : ℂ) (eigG l) (g l) i) -
          (star (finiteDiagonalSchrodingerEvolution
              (tU l : ℂ) (eigU l) (u l) i) *
            finiteDiagonalSchrodingerEvolution
              (tV l : ℂ) (eigV l) (v l) i)‖ ^ (p j l i)) =
    ∑ j : Fin m, ∑ i : Fin n, weight j i *
      ∏ l : Fin r,
        ‖(star (f l i) * g l i) - (star (u l i) * v l i)‖ ^ (p j l i) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw : weight j i = 0
  · simp [hw]
  · congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    have hnorm :
        ‖Complex.exp
            (star ((tF l : ℂ) *
                (-Complex.I * (eigF l i : ℂ))) +
              (tG l : ℂ) *
                (-Complex.I * (eigG l i : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre :
          (star ((tF l : ℂ) *
              (-Complex.I * (eigF l i : ℂ))) +
            (tG l : ℂ) *
              (-Complex.I * (eigG l i : ℂ))).re = 0 := by
        simp
      rw [hre]
      norm_num
    have hmag :
        ‖(star (finiteDiagonalSchrodingerEvolution
              (tF l : ℂ) (eigF l) (f l) i) *
            finiteDiagonalSchrodingerEvolution
              (tG l : ℂ) (eigG l) (g l) i) -
          (star (finiteDiagonalSchrodingerEvolution
              (tU l : ℂ) (eigU l) (u l) i) *
            finiteDiagonalSchrodingerEvolution
              (tV l : ℂ) (eigV l) (v l) i)‖ =
        ‖(star (f l i) * g l i) - (star (u l i) * v l i)‖ := by
      rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        ← hphase j l i hw, ← mul_sub, norm_mul, hnorm]
      simp
    rw [hmag]


/--
A finite polynomial superposition of phase-synchronized mixed coherence
moments is invariant when phase synchronization is required only on
the support of each complex coefficient. Thus different polynomial
terms may have different active coordinate supports, and coordinates
annihilated by a term's coefficient impose no phase constraint for
that term.

**Assumptions:** finite polynomial-term and coordinate types; two
coordinatewise natural exponent families; arbitrary complex
coefficients and eight complex amplitude profiles; eight real
spectral profiles and real evolution times; and, for each term and
coordinate with nonzero coefficient, synchronization of the two
induced relative phase factors. No positivity, normalization, or
spectral nondegeneracy is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_phase_synchronized_complex_weighted_finite_polynomial_mixed_moment_on_weight_support
    {m n : ℕ}
    (p q : Fin m → Fin n → ℕ)
    (tF tG tU tV tA tB tC tD : ℝ)
    (eigF eigG eigU eigV eigA eigB eigC eigD : Fin n → ℝ)
    (weight : Fin m → Fin n → ℂ)
    (f g u v a b c d : Fin n → ℂ)
    (hphase₁ : ∀ j i, weight j i ≠ 0 →
      Complex.exp
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ))) =
        Complex.exp
          (star ((tU : ℂ) * (-Complex.I * (eigU i : ℂ))) +
            (tV : ℂ) * (-Complex.I * (eigV i : ℂ))))
    (hphase₂ : ∀ j i, weight j i ≠ 0 →
      Complex.exp
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ))) =
        Complex.exp
          (star ((tC : ℂ) * (-Complex.I * (eigC i : ℂ))) +
            (tD : ℂ) * (-Complex.I * (eigD i : ℂ)))) :
    (∑ j : Fin m, ∑ i : Fin n, weight j i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
          finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
        (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
          finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ ^ (p j i) *
      ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
          finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
        (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
          finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ ^ (q j i)) =
    ∑ j : Fin m, ∑ i : Fin n, weight j i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p j i) *
      ‖(star (a i) * b i) - (star (c i) * d i)‖ ^ (q j i) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw : weight j i = 0
  · simp [hw]
  · have hnorm₁ :
        ‖Complex.exp
            (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
              (tG : ℂ) * (-Complex.I * (eigG i : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre :
          (star ((tF : ℂ) * (-Complex.I * (eigF i : ℂ))) +
            (tG : ℂ) * (-Complex.I * (eigG i : ℂ))).re = 0 := by
        simp
      rw [hre]
      norm_num
    have hnorm₂ :
        ‖Complex.exp
            (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
              (tB : ℂ) * (-Complex.I * (eigB i : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre :
          (star ((tA : ℂ) * (-Complex.I * (eigA i : ℂ))) +
            (tB : ℂ) * (-Complex.I * (eigB i : ℂ))).re = 0 := by
        simp
      rw [hre]
      norm_num
    have hmag₁ :
        ‖(star (finiteDiagonalSchrodingerEvolution (tF : ℂ) eigF f i) *
            finiteDiagonalSchrodingerEvolution (tG : ℂ) eigG g i) -
          (star (finiteDiagonalSchrodingerEvolution (tU : ℂ) eigU u i) *
            finiteDiagonalSchrodingerEvolution (tV : ℂ) eigV v i)‖ =
        ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
      rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        ← hphase₁ j i hw, ← mul_sub, norm_mul, hnorm₁]
      simp
    have hmag₂ :
        ‖(star (finiteDiagonalSchrodingerEvolution (tA : ℂ) eigA a i) *
            finiteDiagonalSchrodingerEvolution (tB : ℂ) eigB b i) -
          (star (finiteDiagonalSchrodingerEvolution (tC : ℂ) eigC c i) *
            finiteDiagonalSchrodingerEvolution (tD : ℂ) eigD d i)‖ =
        ‖(star (a i) * b i) - (star (c i) * d i)‖ := by
      rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
        ← hphase₂ j i hw, ← mul_sub, norm_mul, hnorm₂]
      simp
    rw [hmag₁, hmag₂]


/-- Finite-time composition of mixed implicit-midpoint pairing
conservation with independently varying step sizes and coupling
matrices. At every step, the two scaled generators are negative
adjoints in the same diagonal weighted pairing; consequently the
pairing is conserved from the initial states to every finite horizon.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, two arbitrary sequences of real coupling matrices, two
arbitrary real step-size sequences, two real state histories satisfying
their respective implicit-midpoint update equations at every step,
and the stepwise scaled cross-adjoint condition. No positivity or
nondegeneracy of the weights, symmetry of either generator, or
restriction on the step sizes is required. -/
theorem finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_finite_schedule_eq
    {n : ℕ} (w : Fin n → ℝ)
    (x y : ℕ → Fin n → ℝ)
    (VLeft VRight : ℕ → Fin n → Fin n → ℝ)
    (τLeft τRight : ℕ → ℝ) (N : ℕ)
    (hscaledCrossAdjoint : ∀ k i j,
      w i * (τLeft k * VLeft k i j) =
        -(w j * (τRight k * VRight k j i)))
    (hstepX : ∀ k i,
      x (k + 1) i - x k i =
        τLeft k * finiteModeCoupling (VLeft k)
          (fun j => (x (k + 1) j + x k j) / 2) i)
    (hstepY : ∀ k i,
      y (k + 1) i - y k i =
        τRight k * finiteModeCoupling (VRight k)
          (fun j => (y (k + 1) j + y k j) / 2) i) :
    (∑ i : Fin n, w i * x N i * y N i) =
      ∑ i : Fin n, w i * x 0 i * y 0 i := by
  induction N with
  | zero =>
      rfl
  | succ N ih =>
      calc
        (∑ i : Fin n, w i * x (N + 1) i * y (N + 1) i) =
            ∑ i : Fin n, w i * x N i * y N i := by
              exact finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_independent_steps_eq
                w (x N) (x (N + 1)) (y N) (y (N + 1))
                (VLeft N) (VRight N) (τLeft N) (τRight N)
                (fun i j => hscaledCrossAdjoint N i j)
                (fun i => hstepX N i)
                (fun i => hstepY N i)
        _ = ∑ i : Fin n, w i * x 0 i * y 0 i := ih


/--
Interval form of finite-schedule conservation for mixed weighted
pairings under independently varying implicit-midpoint generators.
The pairing at any later horizon equals its value at any earlier
horizon, provided each intervening step satisfies the weighted
cross-adjoint condition and both midpoint update equations.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, two arbitrary real coupling-matrix histories, two arbitrary
real step-size histories, two real state histories satisfying their
implicit-midpoint updates at every step, a stepwise scaled cross-adjoint
condition, and ordered finite horizons. No positivity, nondegeneracy,
or fixed-step assumption is required.
-/
theorem finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_interval_eq
    {n : ℕ} (w : Fin n → ℝ)
    (x y : ℕ → Fin n → ℝ)
    (VLeft VRight : ℕ → Fin n → Fin n → ℝ)
    (τLeft τRight : ℕ → ℝ) (M N : ℕ)
    (hMN : M ≤ N)
    (hscaledCrossAdjoint : ∀ k i j,
      w i * (τLeft k * VLeft k i j) =
        -(w j * (τRight k * VRight k j i)))
    (hstepX : ∀ k i,
      x (k + 1) i - x k i =
        τLeft k * finiteModeCoupling (VLeft k)
          (fun j => (x (k + 1) j + x k j) / 2) i)
    (hstepY : ∀ k i,
      y (k + 1) i - y k i =
        τRight k * finiteModeCoupling (VRight k)
          (fun j => (y (k + 1) j + y k j) / 2) i) :
    (∑ i : Fin n, w i * x N i * y N i) =
      ∑ i : Fin n, w i * x M i * y M i := by
  let xShift : ℕ → Fin n → ℝ := fun k => x (M + k)
  let yShift : ℕ → Fin n → ℝ := fun k => y (M + k)
  have hshiftX : ∀ k i,
      xShift (k + 1) i - xShift k i =
        τLeft (M + k) * finiteModeCoupling (VLeft (M + k))
          (fun j => (xShift (k + 1) j + xShift k j) / 2) i := by
    intro k i
    have hidx : M + (k + 1) = (M + k) + 1 := by omega
    show x (M + (k + 1)) i - x (M + k) i =
        τLeft (M + k) * finiteModeCoupling (VLeft (M + k))
          (fun j => (x (M + (k + 1)) j + x (M + k) j) / 2) i
    rw [hidx]
    exact hstepX (M + k) i
  have hshiftY : ∀ k i,
      yShift (k + 1) i - yShift k i =
        τRight (M + k) * finiteModeCoupling (VRight (M + k))
          (fun j => (yShift (k + 1) j + yShift k j) / 2) i := by
    intro k i
    have hidx : M + (k + 1) = (M + k) + 1 := by omega
    show y (M + (k + 1)) i - y (M + k) i =
        τRight (M + k) * finiteModeCoupling (VRight (M + k))
          (fun j => (y (M + (k + 1)) j + y (M + k) j) / 2) i
    rw [hidx]
    exact hstepY (M + k) i
  have hshiftAdjoint : ∀ k i j,
      w i * (τLeft (M + k) * VLeft (M + k) i j) =
        -(w j * (τRight (M + k) * VRight (M + k) j i)) := by
    intro k i j
    exact hscaledCrossAdjoint (M + k) i j
  have hconserve :=
    finiteModeCoupling_implicitMidpoint_mixedWeightedPairing_finite_schedule_eq
      w xShift yShift (fun k => VLeft (M + k))
      (fun k => VRight (M + k)) (fun k => τLeft (M + k))
      (fun k => τRight (M + k)) (N - M)
      hshiftAdjoint hshiftX hshiftY
  have hxN : xShift (N - M) = x N := by
    funext i
    show x (M + (N - M)) i = x N i
    rw [Nat.add_sub_of_le hMN]
  have hyN : yShift (N - M) = y N := by
    funext i
    show y (M + (N - M)) i = y N i
    rw [Nat.add_sub_of_le hMN]
  have hx0 : xShift 0 = x M := by
    funext i
    show x (M + 0) i = x M i
    rw [Nat.add_zero]
  have hy0 : yShift 0 = y M := by
    funext i
    show y (M + 0) i = y M i
    rw [Nat.add_zero]
  rw [hxN, hyN, hx0, hy0] at hconserve
  exact hconserve


/-- A finite list of real-time diagonal Schrödinger steps with a common
spectral profile composes exactly into one evolution whose time is the
sum of all step times. The order and length of the schedule are
arbitrary; no spectral-sign, nonzero, or normalization assumption is
needed.

**Assumptions:** a finite coordinate type, an arbitrary list of real
step times, an arbitrary real diagonal spectral profile, and an
arbitrary complex initial amplitude profile. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_finite_schedule_compose
    {n : ℕ} (times : List ℝ) (eigenvalue : Fin n → ℝ)
    (f : Fin n → ℂ) :
    times.foldr
        (fun (t : ℝ) state =>
          finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue state)
        f =
      finiteDiagonalSchrodingerEvolution (times.sum : ℂ) eigenvalue f := by
  induction times with
  | nil =>
      funext i
      simp [finiteDiagonalSchrodingerEvolution]
  | cons t rest ih =>
      simp only [List.foldr_cons, List.sum_cons]
      rw [ih]
      exact (finiteDiagonalSchrodingerEvolution_real_time_compose
        t rest.sum eigenvalue f).symm


/--
A finite list of real-time diagonal Schrödinger steps with a common
spectral profile preserves every real-weighted sesquilinear pairing
between two arbitrary amplitude profiles. This gives conservation for
the actual scheduled evolution, not merely for a single aggregated
time parameter.

**Assumptions:** a finite coordinate type, an arbitrary finite list of
real step times, an arbitrary real diagonal spectral profile, arbitrary
real coordinate weights, and two arbitrary complex initial profiles.
No positivity, normalization, or nonzero assumption is required.
-/
theorem finiteDiagonalSchrodingerEvolution_real_time_finite_schedule_preserves_weighted_pairing
    {n : ℕ} (times : List ℝ) (eigenvalue weight : Fin n → ℝ)
    (f g : Fin n → ℂ) :
    (∑ i : Fin n, (weight i : ℂ) *
      (star ((times.foldr
        (fun (t : ℝ) state =>
          finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue state)
        f) i) *
        ((times.foldr
          (fun (t : ℝ) state =>
            finiteDiagonalSchrodingerEvolution (t : ℂ) eigenvalue state)
          g) i))) =
      ∑ i : Fin n, (weight i : ℂ) * (star (f i) * g i) := by
  rw [finiteDiagonalSchrodingerEvolution_real_time_finite_schedule_compose
    times eigenvalue f,
    finiteDiagonalSchrodingerEvolution_real_time_finite_schedule_compose
    times eigenvalue g]
  exact finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_pairing
    times.sum eigenvalue weight f g


/--
A finite schedule may use a different real diagonal spectrum and a
different duration at every step. Its complete evolution is exactly one
diagonal Schrödinger evolution at unit time, with the effective
coordinate spectrum equal to the sum of the stepwise
duration-weighted spectra. This is a heterogeneous-generator
composition law, not a restriction to repeated use of one generator.

**Assumptions:** a finite coordinate type, a finite list of pairs
consisting of a real duration and an arbitrary real diagonal spectrum,
and an arbitrary complex initial amplitude profile. No commutation
condition beyond diagonal form, nor any sign or nonzero assumption, is
required.
-/
theorem finiteDiagonalSchrodingerEvolution_heterogeneous_finite_schedule_compose
    {n : ℕ} (schedule : List (ℝ × (Fin n → ℝ)))
    (f : Fin n → ℂ) :
    schedule.foldr
        (fun (step : ℝ × (Fin n → ℝ)) state =>
          finiteDiagonalSchrodingerEvolution (step.1 : ℂ) step.2 state)
        f =
      finiteDiagonalSchrodingerEvolution (1 : ℂ)
        (fun i => schedule.foldr
          (fun (step : ℝ × (Fin n → ℝ)) acc =>
            step.1 * step.2 i + acc)
          0) f := by
  induction schedule with
  | nil =>
      funext i
      simp [finiteDiagonalSchrodingerEvolution]
  | cons step rest ih =>
      simp only [List.foldr_cons]
      rw [ih]
      simpa using
        (finiteDiagonalSchrodingerEvolution_real_time_compose_different_spectra
          step.1 1 step.2
          (fun i => rest.foldr
            (fun (entry : ℝ × (Fin n → ℝ)) acc =>
              entry.1 * entry.2 i + acc)
            0) f)


/--
Independent heterogeneous finite schedules preserve the magnitude
of each coordinate's cross-coherence, even when the two states use
different spectra and different durations at every stage. The
relative phase may change, but its modulus remains one.

**Assumptions:** a finite coordinate type, two arbitrary finite lists
of real-duration/real-spectrum pairs, two arbitrary complex initial
amplitude profiles, and one selected coordinate. No positivity,
nonzero, spectral nondegeneracy, or normalization assumption is
required.
-/
theorem finiteDiagonalSchrodingerEvolution_heterogeneous_finite_schedules_preserve_pointwise_coherence_magnitude
    {n : ℕ} (leftSchedule rightSchedule : List (ℝ × (Fin n → ℝ)))
    (f g : Fin n → ℂ) (i : Fin n) :
    ‖star
        (leftSchedule.foldr
          (fun (step : ℝ × (Fin n → ℝ)) state =>
            finiteDiagonalSchrodingerEvolution
              (step.1 : ℂ) step.2 state) f i) *
      rightSchedule.foldr
        (fun (step : ℝ × (Fin n → ℝ)) state =>
          finiteDiagonalSchrodingerEvolution
            (step.1 : ℂ) step.2 state) g i‖ =
    ‖star (f i) * g i‖ := by
  rw [finiteDiagonalSchrodingerEvolution_heterogeneous_finite_schedule_compose
      leftSchedule f,
    finiteDiagonalSchrodingerEvolution_heterogeneous_finite_schedule_compose
      rightSchedule g]
  exact finiteDiagonalSchrodingerEvolution_real_time_preserves_pointwise_coherence_magnitude
    1 1
    (fun j => leftSchedule.foldr
      (fun (step : ℝ × (Fin n → ℝ)) acc =>
        step.1 * step.2 j + acc) 0)
    (fun j => rightSchedule.foldr
      (fun (step : ℝ × (Fin n → ℝ)) acc =>
        step.1 * step.2 j + acc) 0)
    f g i


/-- Exact finite-horizon energy ledger for a fully varying sequence of
implicit-midpoint updates. The total change in arbitrary weighted
quadratic energy is the sum of the stepwise weighted midpoint powers,
with each power scaled by its own step size and coupling matrix.

**Assumptions:** a finite coordinate type, arbitrary real weights,
arbitrary time-indexed real coupling matrices and step sizes, and an
arbitrary real state history satisfying the implicit-midpoint update
equation at every step. No positivity, symmetry, skew-adjointness, or
nonzero-step assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_balance
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ i : Fin n, w i * x N i ^ 2) -
        ∑ i : Fin n, w i * x 0 i ^ 2 =
      ∑ k ∈ Finset.range N,
        2 * τ k *
          (∑ i : Fin n,
            w i * ((x (k + 1) i + x k i) / 2) *
              finiteModeCoupling (V k)
                (fun j => (x (k + 1) j + x k j) / 2) i) := by
  let energy : ℕ → ℝ := fun k =>
    ∑ i : Fin n, w i * x k i ^ 2
  let power : ℕ → ℝ := fun k =>
    2 * τ k *
      (∑ i : Fin n,
        w i * ((x (k + 1) i + x k i) / 2) *
          finiteModeCoupling (V k)
            (fun j => (x (k + 1) j + x k j) / 2) i)
  have hbalance : ∀ k, energy (k + 1) - energy k = power k := by
    intro k
    dsimp [energy, power]
    exact finiteModeCoupling_implicitMidpoint_weightedEnergy_balance
      w (x k) (x (k + 1)) (V k) (τ k) (hstep k)
  have hsum : ∀ N : ℕ, energy N - energy 0 =
      ∑ k ∈ Finset.range N, power k := by
    intro N
    induction N with
    | zero =>
        simp [energy]
    | succ N ih =>
        rw [Finset.sum_range_succ]
        calc
          energy (N + 1) - energy 0 =
              (energy (N + 1) - energy N) +
                (energy N - energy 0) := by ring
          _ = power N +
                ∑ k ∈ Finset.range N, power k := by
                rw [hbalance N, ih]
          _ = ∑ k ∈ Finset.range N, power k + power N := by ring
  exact hsum N


/-- Exact finite-schedule criterion for conservation of an arbitrary
diagonal weighted quadratic energy under time-varying implicit-midpoint
couplings. Endpoint energy is conserved precisely when the accumulated
stepwise weighted midpoint power, including each step size, cancels to
zero. Individual step powers need not vanish.

**Assumptions:** a finite coordinate type, arbitrary real weights,
arbitrary time-dependent real coupling matrices and step sizes, and a
state history satisfying every implicit-midpoint update equation. No
positivity, symmetry, skew-adjointness, or nonzero-step assumption is
imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_conserved_iff_zero_total_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ i : Fin n, w i * x N i ^ 2) =
        ∑ i : Fin n, w i * x 0 i ^ 2 ↔
      (∑ k ∈ Finset.range N,
        2 * τ k *
          (∑ i : Fin n,
            w i * ((x (k + 1) i + x k i) / 2) *
              finiteModeCoupling (V k)
                (fun j => (x (k + 1) j + x k j) / 2) i)) = 0 := by
  have hbalance :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_balance
      w x V τ N hstep
  constructor <;> intro hconserve <;> linarith


/-- Exact finite-schedule monotonicity criterion for an arbitrary
weighted quadratic energy under time-varying implicit-midpoint updates.
The endpoint energy does not exceed its initial value exactly when the
sum of all stepwise weighted midpoint powers, including the individual
step sizes, is nonpositive. Positive and negative step contributions
may cancel across the schedule; no stepwise sign condition is assumed.

**Assumptions:** a finite coordinate type, arbitrary real weights,
arbitrary time-dependent real coupling matrices and step sizes, and a
state history satisfying every implicit-midpoint update equation. No
positivity, symmetry, skew-adjointness, or nonzero-step assumption is
imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_nonincreasing_iff_nonpositive_total_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ i : Fin n, w i * x N i ^ 2) ≤
        ∑ i : Fin n, w i * x 0 i ^ 2 ↔
      (∑ k ∈ Finset.range N,
        2 * τ k *
          (∑ i : Fin n,
            w i * ((x (k + 1) i + x k i) / 2) *
              finiteModeCoupling (V k)
                (fun j => (x (k + 1) j + x k j) / 2) i)) ≤ 0 := by
  have hbalance :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_balance
      w x V τ N hstep
  constructor <;> intro hmono <;> linarith


/-- The absolute endpoint change of an arbitrary weighted
quadratic energy along a finite time-varying implicit-midpoint schedule
is bounded by the sum of the absolute stepwise weighted midpoint-power
contributions. Unlike a monotonicity criterion, this estimate allows
arbitrary cancellation and does not require a sign for any individual
step or for the total power.

**Assumptions:** a finite coordinate type, arbitrary real weights,
arbitrary time-dependent real coupling matrices and step sizes, and a
state history satisfying every implicit-midpoint update equation. No
positivity, symmetry, skew-adjointness, or nonzero-step assumption is
imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_abs_total_change_le_total_absolute_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    |(∑ i : Fin n, w i * x N i ^ 2) -
        ∑ i : Fin n, w i * x 0 i ^ 2| ≤
      ∑ k ∈ Finset.range N,
        |2 * τ k *
          (∑ i : Fin n,
            w i * ((x (k + 1) i + x k i) / 2) *
              finiteModeCoupling (V k)
                (fun j => (x (k + 1) j + x k j) / 2) i)| := by
  rw [finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_balance
    w x V τ N hstep]
  exact Finset.abs_sum_le_sum_abs
    (fun k => 2 * τ k *
      (∑ i : Fin n,
        w i * ((x (k + 1) i + x k i) / 2) *
          finiteModeCoupling (V k)
            (fun j => (x (k + 1) j + x k j) / 2) i))
    (Finset.range N)


/-- Exact energy ledger on any finite subinterval of a
time-dependent implicit-midpoint trajectory. The energy difference
between the selected endpoints is the sum of the weighted midpoint
powers over precisely the intervening steps; contributions before the
interval are excluded.

**Assumptions:** a finite coordinate type, arbitrary real weights,
time-dependent real coupling matrices and step sizes, a state history
satisfying every implicit-midpoint update, and ordered interval
endpoints. No positivity, symmetry, skew-adjointness, or nonzero-step
assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_balance
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ i : Fin n, w i * x N i ^ 2) -
        ∑ i : Fin n, w i * x M i ^ 2 =
      ∑ k ∈ Finset.range (N - M),
        2 * τ (M + k) *
          (∑ i : Fin n,
            w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
              finiteModeCoupling (V (M + k))
                (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i) := by
  let shifted : ℕ → Fin n → ℝ := fun k => x (M + k)
  have hshift : ∀ k i,
      shifted (k + 1) i - shifted k i =
        τ (M + k) * finiteModeCoupling (V (M + k))
          (fun j => (shifted (k + 1) j + shifted k j) / 2) i := by
    intro k i
    have hidx : M + (k + 1) = (M + k) + 1 := by omega
    dsimp [shifted]
    rw [hidx]
    exact hstep (M + k) i
  have hbalance :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_balance
      w shifted (fun k => V (M + k)) (fun k => τ (M + k))
      (N - M) hshift
  have hN : M + (N - M) = N := Nat.add_sub_of_le hMN
  calc
    (∑ i : Fin n, w i * x N i ^ 2) -
        ∑ i : Fin n, w i * x M i ^ 2 =
      (∑ i : Fin n, w i * shifted (N - M) i ^ 2) -
        ∑ i : Fin n, w i * shifted 0 i ^ 2 := by
          simp [shifted, hN]
    _ = ∑ k ∈ Finset.range (N - M),
        2 * τ (M + k) *
          (∑ i : Fin n,
            w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
              finiteModeCoupling (V (M + k))
                (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i) := by
          simpa [shifted] using hbalance



/-- On any finite interval of a time-dependent implicit-midpoint
trajectory, equality of the endpoint weighted energies is equivalent
to exact cancellation of the total weighted midpoint power over that
interval. Individual steps may increase or decrease the energy; only
the aggregate balance must vanish.

**Assumptions:** a finite coordinate type, arbitrary real weights,
time-dependent real coupling matrices and step sizes, a state history
satisfying every implicit-midpoint update, and ordered interval
endpoints. No positivity, symmetry, skew-adjointness, or nonzero-step
assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_conserved_iff_zero_total_midpoint_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ i : Fin n, w i * x N i ^ 2) =
        ∑ i : Fin n, w i * x M i ^ 2 ↔
      (∑ k ∈ Finset.range (N - M),
        2 * τ (M + k) *
          (∑ i : Fin n,
            w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
              finiteModeCoupling (V (M + k))
                (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i)) = 0 := by
  have hbalance :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_balance
      w x V τ M N hMN hstep
  constructor <;> intro h
  · linarith
  · linarith


/-- The absolute change of weighted quadratic energy over a finite
implicit-midpoint interval is bounded by the sum of the absolute
stepwise weighted midpoint-power contributions. Unlike the signed
energy ledger, this estimate does not rely on cancellation between
positive and negative steps, and remains valid for arbitrary real
weights, time-dependent couplings, and step sizes.

**Assumptions:** a finite coordinate type, arbitrary real weights,
time-dependent real coupling matrices and step sizes, a state history
satisfying every implicit-midpoint update, and ordered interval
endpoints. No positivity, symmetry, skew-adjointness, or nonzero-step
assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_abs_power_bound
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    |(∑ i : Fin n, w i * x N i ^ 2) -
        ∑ i : Fin n, w i * x M i ^ 2| ≤
      ∑ k ∈ Finset.range (N - M),
        |2 * τ (M + k) *
          (∑ i : Fin n,
            w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
              finiteModeCoupling (V (M + k))
                (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i)| := by
  rw [finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_balance
    w x V τ M N hMN hstep]
  exact Finset.abs_sum_le_sum_abs
    (fun k => 2 * τ (M + k) *
      (∑ i : Fin n,
        w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
          finiteModeCoupling (V (M + k))
            (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i))
    (Finset.range (N - M))


/-- Exact finite-interval total-variation identity for the weighted
quadratic energy along an implicit-midpoint trajectory. Summing the
absolute energy change at every individual step gives exactly the
sum of the absolute step-size-weighted midpoint-power contributions.
Unlike an endpoint estimate, this records all intermediate excursions
and therefore does not discard reversals or cancellations.

**Assumptions:** a finite coordinate type, arbitrary real weights,
time-dependent real coupling matrices and step sizes, a state history
satisfying every implicit-midpoint update, and ordered interval
endpoints. No positivity, symmetry, skew-adjointness, or nonzero-step
assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_total_variation_eq_abs_midpoint_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∑ k ∈ Finset.range (N - M),
      |(∑ i : Fin n, w i * x (M + k + 1) i ^ 2) -
        ∑ i : Fin n, w i * x (M + k) i ^ 2|) =
    ∑ k ∈ Finset.range (N - M),
      |2 * τ (M + k) *
        (∑ i : Fin n,
          w i * ((x (M + k + 1) i + x (M + k) i) / 2) *
            finiteModeCoupling (V (M + k))
              (fun j => (x (M + k + 1) j + x (M + k) j) / 2) i)| := by
  apply Finset.sum_congr rfl
  intro k hk
  have hbalance :=
    finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_interval_balance
      w x V τ (M + k) (M + k + 1) (by omega) hstep
  have hlength : (M + k + 1) - (M + k) = 1 := by omega
  simpa [hlength] using congrArg abs hbalance



/-- A finite implicit-midpoint energy trajectory is nonincreasing at
every step of a prescribed finite schedule if and only if every
stepwise weighted midpoint-power contribution is nonpositive. This
criterion is stronger than an endpoint test: it excludes temporary
energy increases that could later be cancelled by decreases.

**Assumptions:** a finite coordinate type, arbitrary real coordinate
weights, arbitrary time-dependent real coupling matrices and step
sizes, and a real state history satisfying every implicit-midpoint
update equation on the schedule. No positivity, symmetry,
skew-adjointness, or nonzero-step assumption is imposed. -/
theorem finiteModeCoupling_implicitMidpoint_weightedEnergy_finite_schedule_prefix_nonincreasing_iff_each_step_nonpositive_power
    {n : ℕ} (w : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ)
    (V : ℕ → Fin n → Fin n → ℝ)
    (τ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k i,
      x (k + 1) i - x k i =
        τ k * finiteModeCoupling (V k)
          (fun j => (x (k + 1) j + x k j) / 2) i) :
    (∀ k ∈ Finset.range N,
      (∑ i : Fin n, w i * x (k + 1) i ^ 2) ≤
        ∑ i : Fin n, w i * x k i ^ 2) ↔
    (∀ k ∈ Finset.range N,
      2 * τ k *
        (∑ i : Fin n,
          w i * ((x (k + 1) i + x k i) / 2) *
            finiteModeCoupling (V k)
              (fun j => (x (k + 1) j + x k j) / 2) i) ≤ 0) := by
  have hbalance : ∀ k,
      (∑ i : Fin n, w i * x (k + 1) i ^ 2) -
          ∑ i : Fin n, w i * x k i ^ 2 =
        2 * τ k *
          (∑ i : Fin n,
            w i * ((x (k + 1) i + x k i) / 2) *
              finiteModeCoupling (V k)
                (fun j => (x (k + 1) j + x k j) / 2) i) := by
    intro k
    exact finiteModeCoupling_implicitMidpoint_weightedEnergy_balance
      w (x k) (x (k + 1)) (V k) (τ k) (hstep k)
  constructor
  · intro h k hk
    have hmono := h k hk
    have hstepBalance := hbalance k
    linarith
  · intro h k hk
    have hpower := h k hk
    have hstepBalance := hbalance k
    linarith




/-- A finite multiplicative aggregate of coordinatewise coherence
separation moments is invariant under the same pair of real diagonal
Schrödinger evolutions. Each coordinate separation is multiplied by
a unit complex phase, so arbitrary real coordinate weights and
coordinate-dependent natural moment orders can be combined
multiplicatively without positivity assumptions.

**Assumptions:** a finite coordinate type, an arbitrary natural
moment-order function, arbitrary real coordinate weights, two
arbitrary real diagonal spectra, two arbitrary real evolution times,
and four arbitrary complex initial amplitude profiles. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_product_moment
    {n : ℕ} (p : Fin n → ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∏ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ (p i)) =
    ∏ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  calc
    weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (f i) * g i) -
          Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (u i) * v i)‖ ^ (p i) =
      weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ ^ (p i) := by
          congr 2
          ring
    _ = weight i * ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
          rw [norm_mul, hphase]
          simp


/-- A finite weighted power-sum distance between two cross-coherence
profiles is preserved by independent real-time diagonal Schrödinger
evolutions. The moment order may vary by coordinate, so this gives a
finite weighted mixed-power isometry rather than only the quadratic
profile-distance identity. Signed coordinate weights are allowed.

**Assumptions:** a finite coordinate type, an arbitrary natural
moment-order function, arbitrary real coordinate weights, two
arbitrary real diagonal spectra, two arbitrary real evolution times,
and four arbitrary complex initial amplitude profiles. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_weighted_coherence_profile_power_sum
    {n : ℕ} (p : Fin n → ℕ) (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight weight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (∑ i : Fin n, weight i *
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖ ^ (p i)) =
    ∑ i : Fin n, weight i *
      ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  calc
    weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (f i) * g i) -
          Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          (star (u i) * v i)‖ ^ (p i) =
      weight i *
        ‖Complex.exp
            (star ((tLeft : ℂ) *
                (-Complex.I * (eigenvalueLeft i : ℂ))) +
              (tRight : ℂ) *
                (-Complex.I * (eigenvalueRight i : ℂ))) *
          ((star (f i) * g i) - (star (u i) * v i))‖ ^ (p i) := by
          congr 2
          ring
    _ = weight i * ‖(star (f i) * g i) - (star (u i) * v i)‖ ^ (p i) := by
          rw [norm_mul, hphase]
          simp


/-- The maximum coordinatewise separation of two finite cross-coherence
profiles is invariant under independent real-time diagonal
Schrödinger evolution. Unlike a weighted sum of moments, this
controls the worst coordinate discrepancy and requires no sign
condition or summability assumption on coordinate weights.

**Assumptions:** a finite coordinate type, two arbitrary real
diagonal spectra, two arbitrary real evolution times, and four
arbitrary complex initial amplitude profiles. -/
theorem finiteDiagonalSchrodingerEvolution_real_time_preserves_coherence_profile_sup_distance
    {n : ℕ} (tLeft tRight : ℝ)
    (eigenvalueLeft eigenvalueRight : Fin n → ℝ)
    (f g u v : Fin n → ℂ) :
    (⨆ i : Fin n,
      ‖(star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft f i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight g i) -
        (star (finiteDiagonalSchrodingerEvolution (tLeft : ℂ)
            eigenvalueLeft u i) *
          finiteDiagonalSchrodingerEvolution (tRight : ℂ)
            eigenvalueRight v i)‖) =
    ⨆ i : Fin n,
      ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
  apply iSup_congr
  intro i
  have hphase :
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hreal :
        (star ((tLeft : ℂ) *
            (-Complex.I * (eigenvalueLeft i : ℂ))) +
          (tRight : ℂ) *
            (-Complex.I * (eigenvalueRight i : ℂ))).re = 0 := by
      simp
    rw [hreal]
    simp
  rw [finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport,
    finiteDiagonalSchrodingerEvolution_real_time_pointwise_relative_phase_transport]
  calc
    ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
        (star (f i) * g i) -
      Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
        (star (u i) * v i)‖ =
      ‖Complex.exp
          (star ((tLeft : ℂ) *
              (-Complex.I * (eigenvalueLeft i : ℂ))) +
            (tRight : ℂ) *
              (-Complex.I * (eigenvalueRight i : ℂ))) *
        ((star (f i) * g i) - (star (u i) * v i))‖ := by
          congr 1
          ring
    _ = ‖(star (f i) * g i) - (star (u i) * v i)‖ := by
          rw [norm_mul, hphase]
          simp


/--
A finite diagonal heat evolution preserves a weighted quadratic energy
for every initial profile exactly when every coordinate carrying a
nonzero weight has zero damping-time-spectral exposure. Coordinates
with zero weight are invisible to the observable and impose no
spectral restriction. The weights and spectral values may have either
sign.

**Assumptions:** a finite coordinate type, arbitrary real damping,
time, spectral values, and coordinate weights. The equivalence is
uniform over all real initial profiles; no positivity assumptions are
imposed.
-/
theorem finiteModeHeatEvolution_weighted_quadratic_energy_preserved_for_all_profiles_iff_zero_exposure_on_weight_support
    {n : ℕ} (κ t : ℝ)
    (eigenvalue weight : Fin n → ℝ) :
    (∀ f : Fin n → ℝ,
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ t eigenvalue f i) ^ 2) =
      ∑ i : Fin n, weight i * f i ^ 2) ↔
    ∀ i, weight i = 0 ∨ κ * t * eigenvalue i = 0 := by
  constructor
  · intro h i
    let f : Fin n → ℝ := fun j => if j = i then 1 else 0
    have htest := h f
    have hcoord :
        weight i * (Real.exp (-κ * t * eigenvalue i) ^ 2) =
          weight i := by
      simpa [finiteModeHeatEvolution, f] using htest
    have hzero :
        weight i * (Real.exp (-κ * t * eigenvalue i) ^ 2 - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hzero with hw | hexp
    · exact Or.inl hw
    · have hsq : Real.exp (-κ * t * eigenvalue i) ^ 2 = 1 := by
        linarith
      have hexpOne : Real.exp (-κ * t * eigenvalue i) = 1 := by
        have hpos := Real.exp_pos (-κ * t * eigenvalue i)
        nlinarith
      have harg := (Real.exp_eq_one_iff _).mp hexpOne
      right
      nlinarith
  · intro h f
    apply Finset.sum_congr rfl
    intro i hi
    rcases h i with hw | hexposure
    · simp [hw]
    · have harg : -κ * t * eigenvalue i = 0 := by
        nlinarith
      simp [finiteModeHeatEvolution, hexposure]

 
/--
Two successive finite diagonal heat exposures with distinct spectral
profiles preserve an arbitrary signed weighted quadratic energy for
every initial profile exactly when the combined exposure vanishes on
the support of the weights. The two spectral contributions may
cancel coordinatewise; zero-weight coordinates impose no condition.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, arbitrary real spectral profiles, and
arbitrary real coordinate weights. No sign or normalization
assumptions are imposed.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_preserved_for_all_profiles_iff_zero_combined_exposure_on_weight_support
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight : Fin n → ℝ) :
    (∀ f : Fin n → ℝ,
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) =
      ∑ i : Fin n, weight i * f i ^ 2) ↔
    ∀ i, weight i = 0 ∨
      κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i = 0 := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile (f : Fin n → ℝ) :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    funext i
    simp only [finiteModeHeatEvolution, combined, one_mul, mul_one]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          rw [← Real.exp_add]
          congr 2 <;> ring
      _ = Real.exp (-1 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          congr 2
          ring
  constructor
  · intro h
    have hall : ∀ f : Fin n → ℝ,
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution 1 1 combined f i) ^ 2) =
        ∑ i : Fin n, weight i * f i ^ 2 := by
      intro f
      have hf := h f
      rw [hprofile f] at hf
      exact hf
    intro i
    have hi :=
      (finiteModeHeatEvolution_weighted_quadratic_energy_preserved_for_all_profiles_iff_zero_exposure_on_weight_support
        1 1 combined weight).mp hall i
    simpa [combined] using hi
  · intro hexposure
    have hcondition : ∀ i,
        weight i = 0 ∨ (1 : ℝ) * 1 * combined i = 0 := by
      intro i
      rcases hexposure i with hw | hc
      · exact Or.inl hw
      · exact Or.inr (by simpa using hc)
    have hall :=
      (finiteModeHeatEvolution_weighted_quadratic_energy_preserved_for_all_profiles_iff_zero_exposure_on_weight_support
        1 1 combined weight).mpr hcondition
    intro f
    rw [hprofile f]
    exact hall f


/--
The exact weighted quadratic-energy defect of two successive finite
diagonal heat exposures with distinct spectral profiles is a finite
sum governed by their coordinatewise cumulative exposure. This
identity retains signed weights and allows cancellation between
different coordinates, while combining both stages exactly at each
coordinate.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, arbitrary real spectral profiles, arbitrary
real coordinate weights, and an arbitrary real initial profile. No
positivity or normalization assumptions are imposed.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_exact_cumulative_exposure_defect
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ) :
    let combined : Fin n → ℝ := fun i =>
      κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) -
      (∑ i : Fin n, weight i * f i ^ 2) =
    ∑ i : Fin n, weight i *
      ((Real.exp (-(2 * 1 * 1 * combined i)) - 1) * f i ^ 2) := by
  dsimp
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) =
      finiteModeHeatEvolution 1 1 combined f := by
    funext i
    simp only [finiteModeHeatEvolution]
    calc
      Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          (Real.exp (-κ₂ * t₂ * eigenvalue₂ i) * f i) =
        (Real.exp (-κ₁ * t₁ * eigenvalue₁ i) *
          Real.exp (-κ₂ * t₂ * eigenvalue₂ i)) * f i := by ring
      _ = Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) * f i := by
          rw [← Real.exp_add]
          congr 2 <;> ring
      _ = Real.exp (-1 * 1 * combined i) * f i := by
          congr 2
          dsimp [combined]
          ring
  rw [hprofile]
  simpa [one_mul, mul_one] using
    (finiteModeHeatEvolution_weighted_quadratic_energy_exact_defect
      1 1 combined weight f)



/--
Two successive finite diagonal heat evolutions with distinct
spectral profiles are nonincreasing for every nonnegative weighted
quadratic energy and every initial profile exactly when the combined
coordinatewise exposure is nonnegative wherever the weight is
nonzero. The two spectral contributions may have opposite signs and
cancel; neither exposure is required to be nonnegative separately.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, arbitrary real spectral profiles,
nonnegative coordinate weights, and arbitrary real initial profiles.
The criterion is pointwise nonnegativity of the sum of the two
effective exposures on the support of the weights.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_nonincreasing_for_all_profiles_iff_nonnegative_combined_exposure_on_weight_support
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight : Fin n → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∀ f : Fin n → ℝ,
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) ≤
      ∑ i : Fin n, weight i * f i ^ 2) ↔
    ∀ i, weight i = 0 ∨
      0 ≤ κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i := by
  constructor
  · intro h i
    by_cases hw : weight i = 0
    · exact Or.inl hw
    · right
      by_contra hnonneg
      have hexposure :
          κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i < 0 :=
        lt_of_not_ge hnonneg
      have hwpos : 0 < weight i :=
        lt_of_le_of_ne (hweight i) (Ne.symm hw)
      let f : Fin n → ℝ := fun j => if j = i then 1 else 0
      have htest := h f
      have hexp :
          1 < Real.exp (-(2 *
            (κ₁ * t₁ * eigenvalue₁ i +
              κ₂ * t₂ * eigenvalue₂ i))) :=
        Real.one_lt_exp_iff.mpr (by nlinarith)
      have hterm :
          0 < weight i *
            ((Real.exp (-(2 *
              (κ₁ * t₁ * eigenvalue₁ i +
                κ₂ * t₂ * eigenvalue₂ i))) - 1) *
              (1 : ℝ) ^ 2) := by
        have hgap :
            0 < Real.exp (-(2 *
              (κ₁ * t₁ * eigenvalue₁ i +
                κ₂ * t₂ * eigenvalue₂ i))) - 1 := by
          linarith
        positivity
      have hsum :
          0 < ∑ j : Fin n, weight j *
            ((Real.exp (-(2 *
              (κ₁ * t₁ * eigenvalue₁ j +
                κ₂ * t₂ * eigenvalue₂ j))) - 1) * f j ^ 2) := by
        rw [Finset.sum_eq_single i]
        · simpa [f] using hterm
        · intro j hj hji
          simp [f, hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have hbalance :=
        finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_exact_cumulative_exposure_defect
          κ₁ κ₂ t₁ t₂ eigenvalue₁ eigenvalue₂ weight f
      have hle :
          (∑ j : Fin n, weight j *
            (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
              (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) j) ^ 2) -
            (∑ j : Fin n, weight j * f j ^ 2) ≤ 0 := by
        exact sub_nonpos.mpr htest
      rw [hbalance] at hle
      have hsum' :
          0 < ∑ j : Fin n, weight j *
            ((Real.exp (-(2 *
              (κ₁ * t₁ * eigenvalue₁ j +
                κ₂ * t₂ * eigenvalue₂ j))) - 1) * f j ^ 2) := by
        simpa using hsum
      simp only [one_mul, mul_one] at hle
      linarith
  · intro hexposure f
    rw [← sub_nonpos]
    rw [finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_exact_cumulative_exposure_defect]
    apply Finset.sum_nonpos
    intro i hi
    rcases hexposure i with hw | he
    · simp [hw]
    · have harg :
          -(2 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i)) ≤ 0 := by
        nlinarith
      have hexp :
          Real.exp (-(2 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i))) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg
      have hgap :
          (Real.exp (-(2 * (κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i))) - 1) * f i ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      simpa [one_mul, mul_one] using
        (mul_nonpos_of_nonneg_of_nonpos (hweight i) hgap)

/--
Two successive finite diagonal heat exposures with distinct spectral
profiles preserve every signed weighted bilinear pairing between
arbitrary initial profiles if and only if the cumulative exposure
vanishes on the support of the weights. This is a bilinear
characterization: it detects the full weighted interaction, not only
the diagonal quadratic energy.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, arbitrary real spectral profiles, arbitrary
real coordinate weights, and arbitrary real initial profiles. No
positivity, nonzero, or normalization assumptions are imposed.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_cross_pairing_preserved_for_all_profile_pairs_iff_zero_combined_exposure_on_weight_support
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight : Fin n → ℝ) :
    (∀ f g : Fin n → ℝ,
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i *
         finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ g) i)) =
      ∑ i : Fin n, weight i * (f i * g i)) ↔
    ∀ i, weight i = 0 ∨
      κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i = 0 := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile (u : Fin n → ℝ) :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ u) =
      (fun i => Real.exp (-(combined i)) * u i) := by
    simpa [combined] using
      (finiteModeHeatEvolution_compose_distinct_spectra
        κ₁ t₁ κ₂ t₂ eigenvalue₁ eigenvalue₂ u)
  constructor
  · intro h
    have hdiag : ∀ f : Fin n → ℝ,
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) =
        ∑ i : Fin n, weight i * f i ^ 2 := by
      intro f
      have hff := h f f
      simpa [pow_two] using hff
    exact
      (finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_preserved_for_all_profiles_iff_zero_combined_exposure_on_weight_support
        κ₁ κ₂ t₁ t₂ eigenvalue₁ eigenvalue₂ weight).mp hdiag
  · intro hexposure f g
    rw [hprofile f, hprofile g]
    apply Finset.sum_congr rfl
    intro i hi
    rcases hexposure i with hw | hc
    · simp [hw]
    · simp [combined, hc]


/--
The exact defect in the weighted bilinear pairing of two profiles
subjected to the same two successive heat evolutions with distinct
spectra is determined by their coordinatewise cumulative exposure.
The formula retains signed weights and permits cancellation between
coordinates, extending the quadratic energy balance to arbitrary
profile pairs.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, two arbitrary real spectral profiles,
arbitrary real coordinate weights, and two arbitrary real initial
profiles. No positivity or normalization assumptions are imposed.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_cross_pairing_exact_cumulative_exposure_defect
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f g : Fin n → ℝ) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i *
       finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ g) i)) -
      (∑ i : Fin n, weight i * (f i * g i)) =
    ∑ i : Fin n, weight i *
      ((Real.exp (-(
          (κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i) +
          (κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i))) - 1) *
        (f i * g i)) := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hprofile (u : Fin n → ℝ) :
      finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ u) =
      (fun i => Real.exp (-(combined i)) * u i) := by
    simpa [combined] using
      (finiteModeHeatEvolution_compose_distinct_spectra
        κ₁ t₁ κ₂ t₂ eigenvalue₁ eigenvalue₂ u)
  rw [hprofile f, hprofile g, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hexp :
      Real.exp (-((κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i) +
          (κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i))) =
        Real.exp (-(combined i)) * Real.exp (-(combined i)) := by
    rw [← Real.exp_add]
    congr 1
    simp [combined]
  rw [hexp]
  ring


/--
For two successive finite diagonal heat exposures with distinct
spectra, the weighted quadratic energy of a fixed initial profile is
unchanged exactly when no coordinate is simultaneously positively
weighted, initially active, and subject to positive combined
exposure. Under nonnegative stage exposures, cancellation between
spectral contributions is included through their coordinatewise sum.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times with nonnegative products, pointwise
nonnegative spectral profiles and coordinate weights, and an
arbitrary real initial profile.
-/
theorem finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_equal_iff_no_active_positive_combined_exposure
    {n : ℕ} (κ₁ κ₂ t₁ t₂ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ)
    (hExposure₁ : 0 ≤ κ₁ * t₁)
    (hExposure₂ : 0 ≤ κ₂ * t₂)
    (heigenvalue₁ : ∀ i, 0 ≤ eigenvalue₁ i)
    (heigenvalue₂ : ∀ i, 0 ≤ eigenvalue₂ i)
    (hweight : ∀ i, 0 ≤ weight i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) =
      ∑ i : Fin n, weight i * f i ^ 2 ↔
    ¬ ∃ i, 0 < weight i ∧ f i ≠ 0 ∧
      0 < κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i := by
  let combined : Fin n → ℝ := fun i =>
    κ₁ * t₁ * eigenvalue₁ i + κ₂ * t₂ * eigenvalue₂ i
  have hcombined : ∀ i, 0 ≤ combined i := by
    intro i
    dsimp [combined]
    exact add_nonneg
      (mul_nonneg hExposure₁ (heigenvalue₁ i))
      (mul_nonneg hExposure₂ (heigenvalue₂ i))
  have hnonincrease :
      (∑ i : Fin n, weight i *
        (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
          (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) ≤
        ∑ i : Fin n, weight i * f i ^ 2 := by
    have hcondition : ∀ i,
        weight i = 0 ∨
          0 ≤ κ₁ * t₁ * eigenvalue₁ i +
            κ₂ * t₂ * eigenvalue₂ i := by
      intro i
      exact Or.inr (hcombined i)
    exact
      (finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_nonincreasing_for_all_profiles_iff_nonnegative_combined_exposure_on_weight_support
        κ₁ κ₂ t₁ t₂ eigenvalue₁ eigenvalue₂ weight hweight).2
        hcondition f
  have hstrict :=
    finiteModeHeatEvolution_two_exposure_distinct_spectra_weighted_quadratic_energy_strict_iff_positive_combined_exposure
      κ₁ κ₂ t₁ t₂ eigenvalue₁ eigenvalue₂ weight f
      hExposure₁ hExposure₂ heigenvalue₁ heigenvalue₂ hweight
  constructor
  · intro heq hexists
    have hlt :
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) <
          ∑ i : Fin n, weight i * f i ^ 2 :=
      hstrict.2 hexists
    linarith
  · intro hnone
    apply le_antisymm hnonincrease
    by_contra hnot
    have hlt :
        (∑ i : Fin n, weight i *
          (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
            (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) <
          ∑ i : Fin n, weight i * f i ^ 2 :=
      lt_of_not_ge hnot
    exact hnone (hstrict.1 hlt)


/--
Two successive finite diagonal heat exposures with distinct spectra
satisfy a uniform exponential decay estimate for every nonnegative
weighted quadratic energy, provided the combined coordinatewise
exposure is bounded below by a common nonnegative spectral gap. The
two stage spectra and exposure parameters may differ independently.

**Assumptions:** a finite coordinate type, arbitrary real damping
coefficients and times, arbitrary real spectral profiles, a
nonnegative real coordinate weight at each coordinate, an arbitrary
real initial profile, and a common real lower bound on the sum of
the two effective exposures.
-/
theorem finiteModeHeatEvolution_two_distinct_spectra_weighted_quadratic_energy_uniform_exponential_decay_bound
    {n : ℕ} (κ₁ κ₂ t₁ t₂ δ : ℝ)
    (eigenvalue₁ eigenvalue₂ weight f : Fin n → ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hlower : ∀ i,
      δ ≤ κ₁ * t₁ * eigenvalue₁ i +
        κ₂ * t₂ * eigenvalue₂ i) :
    (∑ i : Fin n, weight i *
      (finiteModeHeatEvolution κ₁ t₁ eigenvalue₁
        (finiteModeHeatEvolution κ₂ t₂ eigenvalue₂ f) i) ^ 2) ≤
      Real.exp (-2 * δ) *
        (∑ i : Fin n, weight i * f i ^ 2) := by
  have hprofile :=
    finiteModeHeatEvolution_compose_distinct_spectra
      κ₁ t₁ κ₂ t₂ eigenvalue₁ eigenvalue₂ f
  rw [hprofile]
  calc
    (∑ i : Fin n, weight i *
        (Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
          κ₂ * t₂ * eigenvalue₂ i)) * f i) ^ 2) ≤
      ∑ i : Fin n, weight i *
        (Real.exp (-2 * δ) * f i ^ 2) := by
          apply Finset.sum_le_sum
          intro i hi
          have hexp_eq :
              Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
                κ₂ * t₂ * eigenvalue₂ i)) ^ 2 =
                Real.exp (-2 *
                  (κ₁ * t₁ * eigenvalue₁ i +
                    κ₂ * t₂ * eigenvalue₂ i)) := by
            rw [pow_two, ← Real.exp_add]
            congr 1
            ring
          have hexp_le :
              Real.exp (-2 *
                (κ₁ * t₁ * eigenvalue₁ i +
                  κ₂ * t₂ * eigenvalue₂ i)) ≤
                Real.exp (-2 * δ) :=
            Real.exp_le_exp.mpr (by nlinarith [hlower i])
          have hfactor :
              Real.exp (-(κ₁ * t₁ * eigenvalue₁ i +
                κ₂ * t₂ * eigenvalue₂ i)) ^ 2 ≤
                Real.exp (-2 * δ) := by
            rw [hexp_eq]
            exact hexp_le
          have hterm :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfactor (sq_nonneg (f i)))
              (hweight i)
          simpa [mul_pow] using hterm
    _ = Real.exp (-2 * δ) *
        (∑ i : Fin n, weight i * f i ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring


end CRPCRD.Omnidirectional
