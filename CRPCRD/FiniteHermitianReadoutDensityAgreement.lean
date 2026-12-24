import Mathlib
import CRPCRD.FiniteHermitianReadoutComplexification
import CRPCRD.FiniteAffineQuantumReadout

/-!
# Agreement of the Hermitian complexification on density states

The complexified real-linear readout restricts to the original
density-domain probability on every finite density matrix. This is
the density-state compatibility step needed before proving its
pure-vector bounds and constructing a FiniteAffineQuantumReadout.
-/ 

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a density matrix, the Hermitian component is the matrix itself
and the skew-derived Hermitian component vanishes. -/
theorem finiteComplexifiedParts_density
    (ρ : FiniteGeneralDensityState ι) :
    finiteComplexifiedHermitianPart ρ.matrix = ρ.matrix ∧
    finiteComplexifiedSkewHermitianPart ρ.matrix = 0 := by
  constructor
  · ext i j
    simp [finiteComplexifiedHermitianPart,
      Matrix.add_apply, Matrix.smul_apply,
      ρ.positive.isHermitian.apply]
    ring
  · ext i j
    simp [finiteComplexifiedSkewHermitianPart,
      Matrix.sub_apply, Matrix.smul_apply,
      ρ.positive.isHermitian.apply]

/-- The complexified readout agrees exactly with the original
density-domain readout on every density state. -/
theorem finiteHermitianComplexifiedReadout_eq_on_density
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ρ : FiniteGeneralDensityState ι) :
    finiteHermitianComplexifiedReadout R hn ρ.matrix =
      (R.value ρ : ℂ) := by
  let Hρ : FiniteHermitianRealTraceMatrix ι :=
    ⟨ρ.matrix, ρ.positive.isHermitian, 1, by
      simpa using ρ.trace_one⟩
  have hparts := finiteComplexifiedParts_density ρ
  have hH :
      finiteComplexifiedHermitianPart_realTrace ρ.matrix = Hρ := by
    apply FiniteHermitianRealTraceMatrix.ext
    · exact hparts.1
    · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hparts.1
  have hKMatrix :
      finiteComplexifiedSkewHermitianPart ρ.matrix =
        (0 : ℂ) • Hρ.matrix := by
    simpa [Hρ, finiteHermitianRealTraceSMul] using hparts.2
  have hK :
      finiteComplexifiedSkewHermitianPart_realTrace ρ.matrix =
        finiteHermitianRealTraceSMul 0 Hρ := by
    apply FiniteHermitianRealTraceMatrix.ext
    · exact hKMatrix
    · exact FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq _ _ hKMatrix
  unfold finiteHermitianComplexifiedReadout
  rw [hH, hK, finiteHermitianRealLinearReadout_smul]
  simp [Hρ, finiteHermitianRealLinearReadout_eq_on_density]

/-- The complexified readout has the original [0,1] probability
bounds on every density matrix. -/
theorem finiteHermitianComplexifiedReadout_density_mem_Icc
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ρ : FiniteGeneralDensityState ι) :
    Complex.re (finiteHermitianComplexifiedReadout R hn ρ.matrix) ∈
      Set.Icc (0 : ℝ) 1 := by
  rw [finiteHermitianComplexifiedReadout_eq_on_density]
  exact ⟨R.probability_nonneg ρ, R.probability_le_one ρ⟩

end

end CRPCRD
