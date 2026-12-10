import Mathlib
import CRPCRD.SingletCorrelation

/-!
# Finite singlet joint probabilities and no-signalling marginals

A finite two-outcome Born-readout model for Proposition 16.6 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The joint probability is expanded from the two local Pauli
expectations and the tensor-factor singlet expectation already
derived from the two-qubit state. The module proves nonnegativity
for unit directions, normalized marginals independent of the remote
setting, and recovery of the singlet correlation.
-/

namespace CRPCRD

open SpatialClosure

/-- The ±1 value associated with a binary outcome. -/
def singletOutcomeSign (s : Bool) : ℝ :=
  if s then 1 else -1

/--
Joint Born probability for two binary Pauli outcomes, expressed
through the local and joint singlet expectations.
-/
def singletBinaryJointProbability
    (a b : Vec3) (s t : Bool) : ℝ :=
  (1 +
    singletOutcomeSign s * singletFirstPauliExpectation a +
    singletOutcomeSign t * singletSecondPauliExpectation b +
    singletOutcomeSign s * singletOutcomeSign t *
      singletPauliExpectation a b) / 4

/-- The joint probability reduces to the singlet dot-product formula. -/
theorem singletBinaryJointProbability_eq_dot_formula
    (a b : Vec3) (s t : Bool) :
    singletBinaryJointProbability a b s t =
      (1 - singletOutcomeSign s * singletOutcomeSign t *
        dot3 a b) / 4 := by
  simp [singletBinaryJointProbability,
    singletFirstPauliExpectation_eq_zero,
    singletSecondPauliExpectation_eq_zero,
    singletPauliExpectation_eq_neg_dot3]
  ring

/-- Unit measurement directions make every joint probability nonnegative. -/
theorem singletBinaryJointProbability_nonneg
    (a b : Vec3) (ha : normSq3 a = 1) (hb : normSq3 b = 1)
    (s t : Bool) :
    0 ≤ singletBinaryJointProbability a b s t := by
  have hcs := dot3_cauchy_schwarz_sq a b
  have hsq : (dot3 a b) ^ 2 ≤ 1 := by
    nlinarith [hcs, ha, hb]
  have habs : |dot3 a b| ≤ 1 := by
    simpa using (Real.abs_le_sqrt hsq)
  have habs' := abs_le.mp habs
  rw [singletBinaryJointProbability_eq_dot_formula]
  cases s <;> cases t <;>
    simp [singletOutcomeSign] <;>
    linarith

/-- The first-party marginal is 1/2 and is independent of b. -/
theorem singletBinaryJointProbability_first_marginal
    (a b : Vec3) (s : Bool) :
    (∑ t : Bool, singletBinaryJointProbability a b s t) = 1 / 2 := by
  cases s <;>
    simp [singletBinaryJointProbability_eq_dot_formula,
      singletOutcomeSign] <;>
    ring

/-- The second-party marginal is 1/2 and is independent of a. -/
theorem singletBinaryJointProbability_second_marginal
    (a b : Vec3) (t : Bool) :
    (∑ s : Bool, singletBinaryJointProbability a b s t) = 1 / 2 := by
  cases t <;>
    simp [singletBinaryJointProbability_eq_dot_formula,
      singletOutcomeSign] <;>
    ring

/-- The correlation reconstructed from the four joint probabilities
equals the two-qubit singlet Pauli expectation. -/
theorem singletBinaryJointProbability_correlation
    (a b : Vec3) :
    (∑ s : Bool, ∑ t : Bool,
      singletOutcomeSign s * singletOutcomeSign t *
        singletBinaryJointProbability a b s t) =
      singletPauliExpectation a b := by
  simp [singletBinaryJointProbability_eq_dot_formula,
    singletOutcomeSign, singletPauliExpectation_eq_neg_dot3]
  ring

end CRPCRD
