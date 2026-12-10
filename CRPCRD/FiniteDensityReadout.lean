import Mathlib

/-!
# A finite real density-matrix readout example

This module gives an explicit two-dimensional real symmetric
positive-semidefinite trace-one example for the information-loss
phenomenon in Proposition 5.1 of "Omnidirectional Complementary
Relational Dynamics".

The detector reads only the first diagonal entry. Two distinct
density matrices have the same detector value. This is an explicit
counterexample to injectivity on this finite real state space.

This is not the full complex trace-class theorem: no complex Hilbert
space, general rank-one detector, or infinite-dimensional operator
is formalized here.
-/

namespace CRPCRD.Omnidirectional

/-- A real symmetric 2×2 matrix represented by its three entries. -/
structure RealSymmetricMatrix2 where
  a : ℝ
  b : ℝ
  c : ℝ

/-- The quadratic form associated with [[a,b],[b,c]]. -/
def RealSymmetricMatrix2.quadratic (M : RealSymmetricMatrix2)
    (x y : ℝ) : ℝ :=
  M.a * x ^ 2 + 2 * M.b * x * y + M.c * y ^ 2

/-- Positive semidefiniteness, stated through the quadratic form. -/
def RealSymmetricMatrix2.IsPositiveSemidefinite
    (M : RealSymmetricMatrix2) : Prop :=
  ∀ x y : ℝ, 0 ≤ M.quadratic x y

/-- Trace-one condition for a symmetric 2×2 matrix. -/
def RealSymmetricMatrix2.HasTraceOne
    (M : RealSymmetricMatrix2) : Prop :=
  M.a + M.c = 1

/-- A finite real density matrix in the symmetric 2×2 model. -/
structure FiniteRealDensity2 where
  matrix : RealSymmetricMatrix2
  positive : matrix.IsPositiveSemidefinite
  trace_one : matrix.HasTraceOne

/-- The fixed detector measures the first diagonal entry. -/
def firstCoordinateDetector (ρ : FiniteRealDensity2) : ℝ :=
  ρ.matrix.a

/-- A diagonal maximally mixed state. -/
def densityStateA : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), 0, (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    positivity
  trace_one := by
    simp [RealSymmetricMatrix2.HasTraceOne]

/-- A distinct positive state with the same diagonal entries. -/
def densityStateB : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  trace_one := by
    simp [RealSymmetricMatrix2.HasTraceOne]

/-- The two density matrices give the same fixed detector result. -/
theorem densityStateA_B_same_detector :
    firstCoordinateDetector densityStateA =
      firstCoordinateDetector densityStateB := by
  rfl

/-- The two density matrices are nevertheless distinct. -/
theorem densityStateA_ne_densityStateB :
    densityStateA ≠ densityStateB := by
  intro h
  have hb := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.b) h
  norm_num [densityStateA, densityStateB] at hb

/-- The fixed detector is not injective on this finite density-state model. -/
theorem firstCoordinateDetector_not_injective :
    ¬ Function.Injective firstCoordinateDetector := by
  intro hinj
  exact densityStateA_ne_densityStateB
    (hinj densityStateA_B_same_detector)

/--
A one-parameter family of real density matrices with fixed diagonal
entries and variable off-diagonal coherence.
-/
def densityStateOffDiagonal (t : ℝ) (ht : |t| ≤ 1 / 2) :
    FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), t, (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    have ht' := abs_le.mp ht
    rcases ht' with ⟨htlo, hthi⟩
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
  trace_one := by
    simp [RealSymmetricMatrix2.HasTraceOne]

/-- The diagonal detector is independent of the coherence parameter. -/
theorem offDiagonal_family_same_detector
    (s t : ℝ) (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    firstCoordinateDetector (densityStateOffDiagonal s hs) =
      firstCoordinateDetector (densityStateOffDiagonal t ht) := by
  rfl

/-- A nonzero coherence parameter gives a state distinct from the
maximally mixed state, without changing the diagonal detector output. -/
theorem offDiagonal_family_noninjective
    {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    densityStateOffDiagonal t ht ≠ densityStateOffDiagonal 0 (by norm_num) ∧
      firstCoordinateDetector (densityStateOffDiagonal t ht) =
        firstCoordinateDetector (densityStateOffDiagonal 0 (by norm_num)) := by
  constructor
  · intro h
    have hb := congrArg
      (fun ρ : FiniteRealDensity2 => ρ.matrix.b) h
    simpa [densityStateOffDiagonal] using hb
  · rfl

end CRPCRD.Omnidirectional
