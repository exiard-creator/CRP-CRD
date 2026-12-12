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

/-- A two-path amplitude state. -/
abbrev TwoPathAmplitude := ℂ × ℂ

/-- The coherent two-path readout amplitude. -/
def twoPathReadout (s : TwoPathAmplitude) : ℂ :=
  s.1 + s.2

/-- Apply a controlled phase factor to the second path. -/
def twoPathPhaseShift (u : ℂ) (s : TwoPathAmplitude) :
    TwoPathAmplitude :=
  (s.1, u * s.2)

/-- The nonzero two-path state at a perfect cancellation fringe. -/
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


/-- Any nontrivial phase factor recovers a nonzero readout from a
nonzero dark-fringe state. -/
theorem darkFringeState_shifted_readout_ne_zero
    {A : ℝ} (hA : 0 < A) (u : ℂ) (hu : u ≠ 1) :
    twoPathReadout
      (twoPathPhaseShift u (darkFringeState A)) ≠ 0 := by
  rw [darkFringeState_shifted_readout]
  apply mul_ne_zero
  · exact_mod_cast (ne_of_gt hA)
  · exact sub_ne_zero.mpr hu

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
  · simp [darkFringeState_readout_eq_zero, twoPathReadout]
  · rw [twoPathPhaseShift_zero, twoPathReadout]
    exact darkFringeState_shifted_readout_ne_zero hA u hu

/-- Unit-modulus phase control preserves the magnitude of each
individual path amplitude. -/
theorem twoPathPhaseShift_second_path_normSq
    (u y : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (u * y) = Complex.normSq y := by
  rw [Complex.normSq_mul, hu, one_mul]

end CRPCRD
