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
  positivity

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
  have hprod := mul_pos hcast hsum
  dsimp [sphereDegreeEigenvalue]
  nlinarith

/-- Distinct nonnegative degrees have distinct scalar eigenvalues. -/
theorem sphereDegreeEigenvalue_injective :
    Function.Injective sphereDegreeEigenvalue :=
  sphereDegreeEigenvalue_strictMono.injective

/-- A diagonal operator specified by a spectral value for each mode. -/
def finiteDiagonalModeOperator {n : ℕ}
    (λ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => λ i * x i

/--
An eigenvector of the diagonal mode operator has zero coordinates
outside the level set of its eigenvalue.
-/
theorem finiteModeEigenvector_support
    {n : ℕ} (λ x : Fin n → ℝ) (μ : ℝ)
    (heigen :
      finiteDiagonalModeOperator λ x = fun i => μ * x i) :
    ∀ i, λ i ≠ μ → x i = 0 := by
  intro i hi
  have hcoord := congrFun heigen i
  dsimp [finiteDiagonalModeOperator] at hcoord
  have hzero : (λ i - μ) * x i = 0 := by
    nlinarith [hcoord]
  have hne : λ i - μ ≠ 0 := sub_ne_zero.mpr hi
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- A finite mode-coupling operator represented by a real matrix. -/
def finiteModeCoupling {n : ℕ}
    (V : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, V i j * x j

/--
A coupling with no matrix entries between distinct spectral values
preserves every spectral sector. Any vector supported on λ = μ is
mapped to another vector supported on λ = μ.
-/
theorem finiteModeCoupling_preserves_spectral_sector
    {n : ℕ} (λ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : ℝ)
    (hsupport : ∀ j, λ j ≠ μ → x j = 0)
    (hblock : ∀ i j, λ i ≠ λ j → V i j = 0) :
    ∀ i, λ i ≠ μ → finiteModeCoupling V x i = 0 := by
  intro i hi
  unfold finiteModeCoupling
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hEq : λ i = λ j
  · have hjneq : λ j ≠ μ := by
      intro h
      exact hi (hEq.trans h)
    simp [hsupport j hjneq]
  · simp [hblock i j hEq]


/-- Finite diagonal spectral energy for mode amplitudes. -/
def finiteModeDirichletEnergy {n : ℕ}
    (λ f : Fin n → ℝ) : ℝ :=
  ∑ i, λ i * (f i) ^ 2

/-- Energy retained by a selected set of finite modes. -/
def finiteModeRetainedEnergy {n : ℕ}
    (λ f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] : ℝ :=
  ∑ i, if P i then λ i * (f i) ^ 2 else 0

/-- Exact energy in the discarded finite mode tail. -/
def finiteModeDiscardedTailEnergy {n : ℕ}
    (λ f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] : ℝ :=
  ∑ i, if P i then 0 else λ i * (f i) ^ 2

/-- Exact finite spectral-tail identity: total energy is the sum of
the retained-mode energy and the discarded tail. -/
theorem finiteModeDirichletEnergy_eq_retained_add_tail
    {n : ℕ} (λ f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] :
    finiteModeDirichletEnergy λ f =
      finiteModeRetainedEnergy λ f P +
        finiteModeDiscardedTailEnergy λ f P := by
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
    {n : ℕ} (λ f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] (hλ : ∀ i, 0 ≤ λ i) :
    0 ≤ finiteModeDiscardedTailEnergy λ f P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : P i <;> simp [h]
  exact mul_nonneg (hλ i) (sq_nonneg (f i))

/-- The finite retained-energy truncation error is exactly the
discarded spectral tail. -/
theorem finiteModeDirichletEnergy_sub_retained_eq_tail
    {n : ℕ} (λ f : Fin n → ℝ) (P : Fin n → Prop)
    [DecidablePred P] :
    finiteModeDirichletEnergy λ f -
      finiteModeRetainedEnergy λ f P =
        finiteModeDiscardedTailEnergy λ f P := by
  rw [finiteModeDirichletEnergy_eq_retained_add_tail]
  ring


/-- Finite diagonal heat evolution generated by the spectral values. -/
def finiteModeHeatEvolution {n : ℕ}
    (κ t : ℝ) (λ f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (-κ * t * λ i) * f i

/-- The diagonal spectral evolution has the semigroup property. -/
theorem finiteModeHeatEvolution_semigroup
    {n : ℕ} (κ s t : ℝ) (λ f : Fin n → ℝ) :
    finiteModeHeatEvolution κ s λ
      (finiteModeHeatEvolution κ t λ f) =
    finiteModeHeatEvolution κ (s + t) λ f := by
  funext i
  simp only [finiteModeHeatEvolution]
  calc
    Real.exp (-κ * s * λ i) *
        (Real.exp (-κ * t * λ i) * f i) =
      (Real.exp (-κ * s * λ i) *
        Real.exp (-κ * t * λ i)) * f i := by ring
    _ = Real.exp ((-κ * s * λ i) + (-κ * t * λ i)) * f i := by
      rw [← Real.exp_add]
    _ = Real.exp (-κ * (s + t) * λ i) * f i := by
      congr 1
      ring

/-- A selected finite spectral sector, represented by a coordinate
projection. -/
def finiteModeCutoff {n : ℕ}
    (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if P i then f i else 0

/-- A diagonal spectral evolution preserves every selected mode
sector and commutes with its coordinate cutoff. -/
theorem finiteModeHeatEvolution_commutes_cutoff
    {n : ℕ} (κ t : ℝ) (λ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeCutoff P (finiteModeHeatEvolution κ t λ f) =
      finiteModeHeatEvolution κ t λ (finiteModeCutoff P f) := by
  funext i
  by_cases h : P i <;> simp [finiteModeCutoff, finiteModeHeatEvolution, h]

/-- The exact time-dependent energy carried by discarded finite
spectral modes under diagonal heat evolution. -/
theorem finiteModeDiscardedTailEnergy_heat_formula
    {n : ℕ} (κ t : ℝ) (λ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    finiteModeDiscardedTailEnergy λ
      (finiteModeHeatEvolution κ t λ f) P =
    ∑ i, if P i then 0 else
      λ i * (Real.exp (-κ * t * λ i) * f i) ^ 2 := by
  rfl


/-- Under nonnegative damping and spectral values, every discarded
mode's contribution decreases with time. This is the finite exact
monotonicity counterpart of the heat evolution in Corollary 9.5. -/
theorem finiteModeDiscardedTailEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (λ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (hλ : ∀ i, 0 ≤ λ i) (ht : t₁ ≤ t₂) :
    finiteModeDiscardedTailEnergy λ
      (finiteModeHeatEvolution κ t₂ λ f) P ≤
    finiteModeDiscardedTailEnergy λ
      (finiteModeHeatEvolution κ t₁ λ f) P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp [hP]
  · simp only [if_neg hP]
    have hprod : κ * λ i * t₁ ≤ κ * λ i * t₂ :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (hλ i))
    have hexp :
        Real.exp (-κ * t₂ * λ i) ≤ Real.exp (-κ * t₁ * λ i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hnonneg₁ : 0 ≤ Real.exp (-κ * t₂ * λ i) := by positivity
    have hsquare :
        (Real.exp (-κ * t₂ * λ i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * λ i)) ^ 2 := by
      nlinarith [sq_nonneg
        (Real.exp (-κ * t₁ * λ i) -
          Real.exp (-κ * t₂ * λ i))]
    have hweighted := mul_le_mul_of_nonneg_left hsquare (hλ i)
    have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield

/-- The total finite spectral Dirichlet energy is nonincreasing
under the same diagonal heat evolution. -/
theorem finiteModeDirichletEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (λ f : Fin n → ℝ)
    (hκ : 0 ≤ κ) (hλ : ∀ i, 0 ≤ λ i) (ht : t₁ ≤ t₂) :
    finiteModeDirichletEnergy λ
      (finiteModeHeatEvolution κ t₂ λ f) ≤
    finiteModeDirichletEnergy λ
      (finiteModeHeatEvolution κ t₁ λ f) := by
  unfold finiteModeDirichletEnergy
  apply Finset.sum_le_sum
  intro i hi
  have hprod : κ * λ i * t₁ ≤ κ * λ i * t₂ :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (hλ i))
  have hexp :
      Real.exp (-κ * t₂ * λ i) ≤ Real.exp (-κ * t₁ * λ i) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hprod]
  have hsquare :
      (Real.exp (-κ * t₂ * λ i)) ^ 2 ≤
        (Real.exp (-κ * t₁ * λ i)) ^ 2 := by
    nlinarith [sq_nonneg
      (Real.exp (-κ * t₁ * λ i) -
        Real.exp (-κ * t₂ * λ i))]
  have hweighted := mul_le_mul_of_nonneg_left hsquare (hλ i)
  have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
  simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
    mul_left_comm, mul_comm] using hfield

/-- The retained finite spectral energy is also nonincreasing:
the cutoff commutes with the diagonal evolution and each retained
mode decays independently. -/
theorem finiteModeRetainedEnergy_heat_antitone
    {n : ℕ} (κ t₁ t₂ : ℝ) (λ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (hλ : ∀ i, 0 ≤ λ i) (ht : t₁ ≤ t₂) :
    finiteModeRetainedEnergy λ
      (finiteModeHeatEvolution κ t₂ λ f) P ≤
    finiteModeRetainedEnergy λ
      (finiteModeHeatEvolution κ t₁ λ f) P := by
  classical
  unfold finiteModeRetainedEnergy
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp only [if_pos hP]
    have hprod : κ * λ i * t₁ ≤ κ * λ i * t₂ :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg hκ (hλ i))
    have hexp :
        Real.exp (-κ * t₂ * λ i) ≤ Real.exp (-κ * t₁ * λ i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hprod]
    have hsquare :
        (Real.exp (-κ * t₂ * λ i)) ^ 2 ≤
          (Real.exp (-κ * t₁ * λ i)) ^ 2 := by
      nlinarith [sq_nonneg
        (Real.exp (-κ * t₁ * λ i) -
          Real.exp (-κ * t₂ * λ i))]
    have hweighted := mul_le_mul_of_nonneg_left hsquare (hλ i)
    have hfield := mul_le_mul_of_nonneg_right hweighted (sq_nonneg (f i))
    simpa [finiteModeHeatEvolution, mul_pow, mul_assoc,
      mul_left_comm, mul_comm] using hfield
  · simp [hP]


/-- A uniform spectral gap on the discarded modes gives an
exponential bound on the entire discarded energy tail. The estimate
is finite-dimensional and assumes nonnegative time, damping, and
spectral weights. -/
theorem finiteModeDiscardedTailEnergy_heat_gap_bound
    {n : ℕ} (κ t μ : ℝ) (λ f : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P]
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hλ : ∀ i, 0 ≤ λ i)
    (hgap : ∀ i, ¬ P i → μ ≤ λ i) :
    finiteModeDiscardedTailEnergy λ
      (finiteModeHeatEvolution κ t λ f) P ≤
    Real.exp (-2 * κ * t * μ) *
      finiteModeDiscardedTailEnergy λ f P := by
  classical
  unfold finiteModeDiscardedTailEnergy
  have hfactor :
      Real.exp (-κ * t * μ) ^ 2 =
        Real.exp (-2 * κ * t * μ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp [hP]
  · simp only [if_neg hP]
    have harg :
        -κ * t * λ i ≤ -κ * t * μ := by
      have hmul := mul_le_mul_of_nonneg_left (hgap i hP)
        (mul_nonneg hκ ht)
      nlinarith [hmul]
    have hexp :
        Real.exp (-κ * t * λ i) ≤ Real.exp (-κ * t * μ) :=
      Real.exp_le_exp.mpr harg
    have hsquare :
        (Real.exp (-κ * t * λ i)) ^ 2 ≤
          (Real.exp (-κ * t * μ)) ^ 2 := by
      nlinarith [sq_nonneg
        (Real.exp (-κ * t * μ) -
          Real.exp (-κ * t * λ i))]
    have hweighted := mul_le_mul_of_nonneg_left hsquare (hλ i)
    have hfield := mul_le_mul_of_nonneg_right hweighted
      (sq_nonneg (f i))
    calc
      λ i * (Real.exp (-κ * t * λ i) * f i) ^ 2 ≤
          λ i * (Real.exp (-κ * t * μ)) ^ 2 * (f i) ^ 2 := by
            simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hfield
      _ = Real.exp (-2 * κ * t * μ) * (λ i * (f i) ^ 2) := by
            rw [← hfactor]
            ring


end CRPCRD.Omnidirectional
