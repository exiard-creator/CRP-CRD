import Mathlib
import CRPCRD.FiniteSingletProbabilities

/-!
# Maximal CHSH value in the finite singlet model

A concrete two-qubit realization using the singlet correlation
already established in SingletCorrelation.lean. The four coplanar
unit directions give a CHSH value of magnitude 2√2.

This is an explicit saturating example. It is not a proof of the
general Tsirelson bound for arbitrary observables; the abstract
noncommutative CHSH square identity is treated separately.
-/

namespace CRPCRD

open SpatialClosure

/-- The first local CHSH measurement direction. -/
def finiteSingletCHSHA0 : Vec3 := ![(1 : ℝ), 0, 0]

/-- The second local CHSH measurement direction. -/
def finiteSingletCHSHA1 : Vec3 := ![0, (1 : ℝ), 0]

/-- The first remote CHSH measurement direction. -/
def finiteSingletCHSHB0 : Vec3 :=
  ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0]

/-- The second remote CHSH measurement direction. -/
def finiteSingletCHSHB1 : Vec3 :=
  ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0]

/-- The four CHSH directions are unit vectors. -/
theorem finiteSingletCHSH_directions_unit :
    normSq3 finiteSingletCHSHA0 = 1 ∧
    normSq3 finiteSingletCHSHA1 = 1 ∧
    normSq3 finiteSingletCHSHB0 = 1 ∧
    normSq3 finiteSingletCHSHB1 = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := by
    exact Real.sq_sqrt (by norm_num)
  constructor
  · norm_num [normSq3, dot3, finiteSingletCHSHA0]
  constructor
  · norm_num [normSq3, dot3, finiteSingletCHSHA1]
  constructor
  · simp [normSq3, dot3, finiteSingletCHSHB0]
    nlinarith
  · simp [normSq3, dot3, finiteSingletCHSHB1]
    nlinarith

/-- The CHSH combination of the four singlet correlations. -/
def finiteSingletCHSHCombination : ℝ :=
  singletPauliExpectation finiteSingletCHSHA0 finiteSingletCHSHB0 +
  singletPauliExpectation finiteSingletCHSHA0 finiteSingletCHSHB1 +
  singletPauliExpectation finiteSingletCHSHA1 finiteSingletCHSHB0 -
  singletPauliExpectation finiteSingletCHSHA1 finiteSingletCHSHB1

/-- The selected singlet measurement settings attain the maximal
quantum CHSH magnitude 2√2, with the sign fixed by the convention
E(a,b) = −a·b. -/
theorem finiteSingletCHSHCombination_eq_neg_two_sqrt_two :
    finiteSingletCHSHCombination = -2 * Real.sqrt 2 := by
  unfold finiteSingletCHSHCombination
  rw [singletPauliExpectation_eq_neg_dot3,
    singletPauliExpectation_eq_neg_dot3,
    singletPauliExpectation_eq_neg_dot3,
    singletPauliExpectation_eq_neg_dot3]
  simp [dot3, finiteSingletCHSHA0, finiteSingletCHSHA1,
    finiteSingletCHSHB0, finiteSingletCHSHB1]
  ring

/-- The absolute CHSH value for these settings is 2√2. -/
theorem finiteSingletCHSHCombination_abs :
    |finiteSingletCHSHCombination| = 2 * Real.sqrt 2 := by
  rw [finiteSingletCHSHCombination_eq_neg_two_sqrt_two]
  rw [abs_of_nonpos]
  · ring
  · positivity

end CRPCRD
