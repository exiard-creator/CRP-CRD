import Mathlib

/-!
# Finite two-path interference and cancellation recovery

Finite complex-amplitude formalization of Propositions 15.1 and 15.3
in "Complementary Relational Dynamics and Three-Dimensional Closure".

The phase control is represented by a unit complex number u rather
than by an angle. This captures every phase rotation algebraically
without importing a trigonometric parametrization.
-/

namespace CRPCRD

noncomputable section

/-- A two-path amplitude state. -/
abbrev TwoPathAmplitude := ℂ × ℂ

/-- The coherent two-path readout amplitude. -/
def twoPathReadout (s : TwoPathAmplitude) : ℂ :=
  s.1 + s.2

/-- Apply a controlled phase factor to the second path. -/
def twoPathPhaseShift (u : ℂ) (s : TwoPathAmplitude) :
    TwoPathAmplitude :=
  (s.1, u * s.2)


/-- Apply a common phase to both paths. -/
def twoPathCommonPhase (θ : ℂ) (s : TwoPathAmplitude) :
    TwoPathAmplitude :=
  (θ * s.1, θ * s.2)

/-- Controlled phase shifts on the second path compose by
multiplication of their phase factors. -/
theorem twoPathPhaseShift_comp
    (u v : ℂ) (s : TwoPathAmplitude) :
    twoPathPhaseShift u (twoPathPhaseShift v s) =
      twoPathPhaseShift (u * v) s := by
  cases s
  simp [twoPathPhaseShift, mul_assoc]

/-- The identity phase leaves both path amplitudes unchanged. -/
theorem twoPathPhaseShift_one (s : TwoPathAmplitude) :
    twoPathPhaseShift 1 s = s := by
  cases s
  simp [twoPathPhaseShift]

/-- A common phase multiplies the coherent readout by that phase. -/
theorem twoPathReadout_commonPhase
    (θ : ℂ) (s : TwoPathAmplitude) :
    twoPathReadout (twoPathCommonPhase θ s) =
      θ * twoPathReadout s := by
  cases s
  simp [twoPathReadout, twoPathCommonPhase]
  ring

/-- A common phase scales the readout intensity by its squared
magnitude. -/
theorem twoPathReadout_commonPhase_intensity
    (θ : ℂ) (s : TwoPathAmplitude) :
    Complex.normSq (twoPathReadout (twoPathCommonPhase θ s)) =
      Complex.normSq θ * Complex.normSq (twoPathReadout s) := by
  rw [twoPathReadout_commonPhase, Complex.normSq_mul]

/-- The coherent intensity is invariant under every common
unit-modulus phase. -/
theorem twoPathReadout_commonUnitPhase_intensity
    (θ : ℂ) (s : TwoPathAmplitude)
    (hθ : Complex.normSq θ = 1) :
    Complex.normSq (twoPathReadout (twoPathCommonPhase θ s)) =
      Complex.normSq (twoPathReadout s) := by
  rw [twoPathReadout_commonPhase_intensity, hθ, one_mul]



/-- The unit complex phase associated with a real angle δ. -/
def twoPathAnglePhase (δ : ℝ) : ℂ :=
  ⟨Real.cos δ, Real.sin δ⟩

/-- Euler-circle parametrization has unit squared magnitude. -/
theorem twoPathAnglePhase_normSq (δ : ℝ) :
    Complex.normSq (twoPathAnglePhase δ) = 1 := by
  rw [twoPathAnglePhase, Complex.normSq_mk]
  nlinarith [Real.sin_sq_add_cos_sq δ]

/-- The real part of the angle phase is cos δ. -/
theorem twoPathAnglePhase_re (δ : ℝ) :
    (twoPathAnglePhase δ).re = Real.cos δ :=
  rfl

/-- The double-angle identity converts the unit-phase contrast
into four times the squared half-angle sine. -/
theorem unitPhase_contrast_angle
    (δ : ℝ) :
    2 * (1 - (twoPathAnglePhase δ).re) =
      4 * (Real.sin (δ / 2)) ^ 2 := by
  rw [twoPathAnglePhase_re]
  have hcos :
      Real.cos δ = 2 * (Real.cos (δ / 2)) ^ 2 - 1 := by
    calc
      Real.cos δ = Real.cos (2 * (δ / 2)) := by
        congr 1
        ring
      _ = 2 * (Real.cos (δ / 2)) ^ 2 - 1 :=
        Real.cos_two_mul (δ / 2)
  rw [hcos]
  nlinarith [Real.sin_sq_add_cos_sq (δ / 2)]

/-- Exact angular form of the dark-fringe recovery intensity,
matching equation (163): 4A² sin²(δ/2). -/
def darkFringeState (A : ℝ) : TwoPathAmplitude :=
  ((A : ℂ), -(A : ℂ))

/-- The cancellation state is nonzero when its path amplitude is
strictly positive. -/
theorem darkFringeState_ne_zero {A : ℝ} (hA : 0 < A) :
    darkFringeState A ≠ (0, 0) := by
  intro h
  have hfirst := congrArg Prod.fst h
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hA)
  exact hA0 (by simpa [darkFringeState] using hfirst)

/-- The two nonzero path components cancel exactly at the dark
fringe. -/
theorem darkFringeState_readout_eq_zero (A : ℝ) :
    twoPathReadout (darkFringeState A) = 0 := by
  simp [twoPathReadout, darkFringeState]

/-- Both path amplitudes in a positive dark-fringe state are
nonzero. -/
theorem darkFringeState_components_ne_zero {A : ℝ}
    (hA : 0 < A) :
    (darkFringeState A).1 ≠ 0 ∧
      (darkFringeState A).2 ≠ 0 := by
  constructor
  · simp only [darkFringeState]
    exact_mod_cast (ne_of_gt hA)
  · simp only [darkFringeState]
    exact neg_ne_zero.mpr (by exact_mod_cast (ne_of_gt hA))

/-- The phase-shifted readout of the dark-fringe state is
A(1-u). -/
theorem darkFringeState_shifted_readout
    (A : ℝ) (u : ℂ) :
    twoPathReadout
      (twoPathPhaseShift u (darkFringeState A)) =
      (A : ℂ) * (1 - u) := by
  simp [twoPathReadout, twoPathPhaseShift, darkFringeState]
  ring

/-- The shifted intensity is the exact squared magnitude of the
phase-controlled amplitude. -/
theorem darkFringeState_shifted_intensity
    (A : ℝ) (u : ℂ) :
    Complex.normSq
      (twoPathReadout
        (twoPathPhaseShift u (darkFringeState A))) =
      Complex.normSq ((A : ℂ) * (1 - u)) := by
  rw [darkFringeState_shifted_readout]


/-- The recovered intensity separates into the squared path
amplitude A² and the phase-contrast factor normSq(1-u). -/
theorem darkFringeState_shifted_intensity_factorization
    (A : ℝ) (u : ℂ) :
    Complex.normSq
      (twoPathReadout
        (twoPathPhaseShift u (darkFringeState A))) =
      A ^ 2 * Complex.normSq (1 - u) := by
  rw [darkFringeState_shifted_intensity, Complex.normSq_mul,
    Complex.normSq_ofReal]
  ring


/-- Any nontrivial phase factor recovers a nonzero readout from a
nonzero dark-fringe state. -/
theorem darkFringeState_shifted_readout_ne_zero
    {A : ℝ} (hA : 0 < A) (u : ℂ) (hu : u ≠ 1) :
    twoPathReadout
      (twoPathPhaseShift u (darkFringeState A)) ≠ 0 := by
  rw [darkFringeState_shifted_readout]
  apply mul_ne_zero
  · exact_mod_cast (ne_of_gt hA)
  · exact sub_ne_zero.mpr hu.symm

/-- The recovered intensity is strictly nonzero for every
nontrivial phase factor. -/
theorem darkFringeState_shifted_intensity_ne_zero
    {A : ℝ} (hA : 0 < A) (u : ℂ) (hu : u ≠ 1) :
    Complex.normSq
      (twoPathReadout
        (twoPathPhaseShift u (darkFringeState A))) ≠ 0 := by
  intro hzero
  have hreadout :=
    Complex.normSq_eq_zero.mp hzero
  exact (darkFringeState_shifted_readout_ne_zero hA u hu)
    hreadout


/-- The intensity of a general coherent two-path readout expands
into the two individual intensities and the interference cross term. -/
theorem twoPathIntensity_expansion (a b : ℂ) :
    Complex.normSq (a + b) =
      Complex.normSq a + Complex.normSq b +
        2 * (a * star b).re := by
  exact Complex.normSq_add a b

/-- A unit-modulus phase changes only the relative phase: it
preserves the second path's individual intensity. -/
theorem twoPathPhaseShift_second_path_intensity
    (u y : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (u * y) = Complex.normSq y := by
  rw [Complex.normSq_mul, hu, one_mul]


/-- The full phase-controlled two-path intensity, including the
relative-phase cross term, for arbitrary complex path amplitudes. -/
theorem twoPathPhaseShift_intensity_expansion
    (a b u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (a + u * b) =
      Complex.normSq a + Complex.normSq b +
        2 * (a * star (u * b)).re := by
  rw [Complex.normSq_add, Complex.normSq_mul, hu, one_mul]
  rfl


/-- For a unit phase u, the phase-contrast factor is
normSq(1-u) = 2(1-Re(u)). -/
theorem unitPhase_contrast_normSq
    (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (1 - u) = 2 * (1 - u.re) := by
  have hrewrite : (1 : ℂ) - u = 1 + (-u) := by ring
  rw [hrewrite, Complex.normSq_add]
  simp [hu]
  <;> ring

/-- At a dark fringe, the recovered intensity under a unit phase
is exactly 2A²(1-Re(u)). -/
theorem darkFringeState_shifted_intensity_unitPhase
    (A : ℝ) (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq
      (twoPathReadout
        (twoPathPhaseShift u (darkFringeState A))) =
      A ^ 2 * (2 * (1 - u.re)) := by
  rw [darkFringeState_shifted_intensity_factorization,
    unitPhase_contrast_normSq u hu]

/-- Every unit phase other than one has strictly positive phase
contrast, hence strictly positive recovered intensity for A>0. -/

theorem darkFringeState_shifted_intensity_angle
    (A δ : ℝ) :
    Complex.normSq
      (twoPathReadout
        (twoPathPhaseShift (twoPathAnglePhase δ)
          (darkFringeState A))) =
      4 * A ^ 2 * (Real.sin (δ / 2)) ^ 2 := by
  rw [darkFringeState_shifted_intensity_unitPhase
    A (twoPathAnglePhase δ) (twoPathAnglePhase_normSq δ),
    unitPhase_contrast_angle]
  ring


/-- The angle phase is the identity exactly when its half-angle
sine vanishes. This is the phase-period degeneracy in equation (163). -/
theorem twoPathAnglePhase_eq_one_iff_sin_half_eq_zero
    (δ : ℝ) :
    twoPathAnglePhase δ = 1 ↔ Real.sin (δ / 2) = 0 := by
  have hnorm :
      Complex.normSq (1 - twoPathAnglePhase δ) =
        4 * (Real.sin (δ / 2)) ^ 2 := by
    rw [unitPhase_contrast_normSq (twoPathAnglePhase δ)
      (twoPathAnglePhase_normSq δ),
      unitPhase_contrast_angle]
  constructor
  · intro hphase
    have hzero :
        Complex.normSq (1 - twoPathAnglePhase δ) = 0 := by
      simp [hphase]
    rw [hnorm] at hzero
    have hsquare : (Real.sin (δ / 2)) ^ 2 = 0 := by
      nlinarith
    exact (sq_eq_zero_iff).mp hsquare
  · intro hsin
    have hzero :
        Complex.normSq (1 - twoPathAnglePhase δ) = 0 := by
      rw [hnorm, hsin]
      norm_num
    have hsub : 1 - twoPathAnglePhase δ = 0 :=
      Complex.normSq_eq_zero.mp hzero
    exact (sub_eq_zero.mp hsub).symm


/-- The angular phase is the identity exactly at integer full
turns, δ = 2nπ. -/
theorem twoPathAnglePhase_eq_one_iff_integer_turns
    (δ : ℝ) :
    twoPathAnglePhase δ = 1 ↔
      ∃ n : ℤ, δ = 2 * (n : ℝ) * Real.pi := by
  rw [twoPathAnglePhase_eq_one_iff_sin_half_eq_zero,
    Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    calc
      δ = 2 * (δ / 2) := by ring
      _ = 2 * ((n : ℝ) * Real.pi) := by rw [hn]
      _ = 2 * (n : ℝ) * Real.pi := by ring
      _ = 2 * (n : ℝ) * Real.pi := by ring
      _ = 2 * (n : ℝ) * Real.pi := by ring
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    ring

/-- The dark-fringe readout is recovered precisely away from
integer full-turn phase shifts. -/
theorem darkFringeState_shifted_intensity_angle_pos
    {A δ : ℝ} (hA : 0 < A)
    (hsin : Real.sin (δ / 2) ≠ 0) :
    0 <
      Complex.normSq
        (twoPathReadout
          (twoPathPhaseShift (twoPathAnglePhase δ)
            (darkFringeState A))) := by
  rw [darkFringeState_shifted_intensity_angle]
  have hsinpos : 0 < (Real.sin (δ / 2)) ^ 2 :=
    sq_pos_of_ne_zero hsin
  positivity


/-- The nonzero two-path state at a perfect cancellation fringe. -/
theorem darkFringeState_shifted_readout_angle_ne_zero_iff
    {A δ : ℝ} (hA : 0 < A) :
    twoPathReadout
      (twoPathPhaseShift (twoPathAnglePhase δ)
        (darkFringeState A)) ≠ 0 ↔
      Real.sin (δ / 2) ≠ 0 := by
  constructor
  · intro hreadout hsin
    have hphase := twoPathAnglePhase_eq_one_iff_sin_half_eq_zero δ
    have hu : twoPathAnglePhase δ = 1 := hphase.mpr hsin
    rw [darkFringeState_shifted_readout] at hreadout
    simp [hu] at hreadout
  · intro hsin
    have hpos :=
      darkFringeState_shifted_intensity_angle_pos hA hsin
    intro hzero
    exact (ne_of_gt hpos) (Complex.normSq_eq_zero.mpr hzero)


/-- A nonzero half-angle sine gives strictly positive recovered
intensity in the angular parametrization. -/
theorem darkFringeState_shifted_readout_angle_ne_zero_iff_not_integer_turns
    {A δ : ℝ} (hA : 0 < A) :
    twoPathReadout
      (twoPathPhaseShift (twoPathAnglePhase δ)
        (darkFringeState A)) ≠ 0 ↔
      ¬ ∃ n : ℤ, δ = 2 * (n : ℝ) * Real.pi := by
  rw [darkFringeState_shifted_readout_angle_ne_zero_iff hA]
  constructor
  · intro hsin hturns
    rcases hturns with ⟨n, hn⟩
    have hzero : Real.sin (δ / 2) = 0 := by
      apply Real.sin_eq_zero_iff.mpr
      refine ⟨n, ?_⟩
      rw [hn]
      ring
    exact hsin hzero
  · intro hturns hsin
    rcases (Real.sin_eq_zero_iff).mp hsin with ⟨n, hn⟩
    apply hturns
    refine ⟨n, ?_⟩
    calc
      δ = 2 * (δ / 2) := by ring
      _ = 2 * ((n : ℝ) * Real.pi) := by rw [hn]


/-- For positive A, angular phase control recovers a nonzero
readout exactly when sin(δ/2) is nonzero. -/
theorem unitPhase_contrast_pos
    (u : ℂ) (hu : Complex.normSq u = 1) (hune : u ≠ 1) :
    0 < 2 * (1 - u.re) := by
  have hpos : 0 < Complex.normSq (1 - u) :=
    (Complex.normSq_pos).2 (sub_ne_zero.mpr hune.symm)
  rw [unitPhase_contrast_normSq u hu] at hpos
  exact hpos

/-- The recovered intensity is strictly positive for a positive
dark-fringe amplitude and any nontrivial unit phase. -/
theorem darkFringeState_shifted_intensity_pos
    {A : ℝ} (hA : 0 < A) (u : ℂ)
    (hu : Complex.normSq u = 1) (hune : u ≠ 1) :
    0 <
      Complex.normSq
        (twoPathReadout
          (twoPathPhaseShift u (darkFringeState A))) := by
  rw [darkFringeState_shifted_intensity_unitPhase A u hu]
  have hcontrast := unitPhase_contrast_pos u hu hune
  have hAsq : 0 < A ^ 2 := sq_pos_of_pos hA
  exact mul_pos hAsq hcontrast


/-- The zero state remains zero under the same phase operation. -/
theorem twoPathPhaseShift_zero (u : ℂ) :
    twoPathPhaseShift u (0, 0) = (0, 0) := by
  simp [twoPathPhaseShift]

/-- The cancellation state and the zero state have identical
initial readout but distinct readouts after any nontrivial phase
shift of the second path. -/
theorem darkFringe_separates_from_zero
    {A : ℝ} (hA : 0 < A) (u : ℂ) (hu : u ≠ 1) :
    twoPathReadout (darkFringeState A) =
        twoPathReadout (0, 0) ∧
      twoPathReadout
          (twoPathPhaseShift u (darkFringeState A)) ≠
        twoPathReadout (twoPathPhaseShift u (0, 0)) := by
  constructor
  · simp [darkFringeState, twoPathReadout]
  · have hread := darkFringeState_shifted_readout_ne_zero hA u hu
    have hzero : twoPathReadout (twoPathPhaseShift u (0, 0)) = 0 := by
      rw [twoPathPhaseShift_zero]
      simp [twoPathReadout]
    rw [hzero]
    exact hread


end

end CRPCRD
