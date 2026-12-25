import Mathlib
import CRPCRD.FiniteAffineQuantumReadout
import CRPCRD.FiniteHermitianReadoutComplexification
import CRPCRD.FiniteHermitianReadoutDensityAgreement
import CRPCRD.FinitePureVectorDensity

/-!
# Complex-linear readout and effect representation from an affine density readout

A readout is initially supplied only on the finite-dimensional
density-state space, with the binary convex-affine law and the
probability bounds. This module constructs its real-linear extension
on Hermitian matrices and its complex-linear extension to all matrices,
proves star compatibility and the pure-state probability bounds, and
then constructs the representing Hermitian effect. The result is
finite-dimensional; no infinite-dimensional or continuity claim is
made.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalized rank-one matrix is the squared norm times the
normalized rank-one density matrix. -/
theorem finitePureVector_rankOne_eq_normSq_smul_density
    (ψ : ι → ℂ) (hψ : ψ ≠ 0) :
    Matrix.vecMulVec ψ (star ψ) =
      (finitePureVectorNormSq ψ : ℂ) •
        (finitePureVector_rankOneDensityState ψ hψ).matrix := by
  let s := finitePureVectorNormSq ψ
  have hs : 0 < s := finitePureVector_normSq_pos ψ hψ
  change Matrix.vecMulVec ψ (star ψ) =
    (s : ℂ) • (((1 / s : ℝ) : ℂ) •
      Matrix.vecMulVec ψ (star ψ))
  rw [smul_smul]
  congr 1
  push_cast
  field_simp [ne_of_gt hs]

/-- Nonnegativity of the complexified readout on every pure
rank-one vector, including the zero vector. -/
theorem finiteHermitianComplexifiedReadout_pure_nonneg
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) (ψ : ι → ℂ) :
    0 ≤ finiteHermitianComplexifiedReadout R hn
      (Matrix.vecMulVec ψ (star ψ)) := by
  by_cases hψ : ψ = 0
  · subst ψ
    have hzero :
        Matrix.vecMulVec (0 : ι → ℂ) (star (0 : ι → ℂ)) =
          (0 : Matrix ι ι ℂ) := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hzero, finiteHermitianComplexifiedReadout_zero]
  · let ρ := finitePureVector_rankOneDensityState ψ hψ
    let s := finitePureVectorNormSq ψ
    have hs : 0 < s := finitePureVector_normSq_pos ψ hψ
    have hscale := finitePureVector_rankOne_eq_normSq_smul_density ψ hψ
    rw [hscale, finiteHermitianComplexifiedReadout_smul,
      finiteHermitianComplexifiedReadout_eq_on_density]
    exact_mod_cast
      (mul_nonneg hs.le (R.probability_nonneg ρ))

/-- The complexified readout on every pure vector is bounded above
by that vector's squared norm. -/
theorem finiteHermitianComplexifiedReadout_pure_le_normSq
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) (ψ : ι → ℂ) :
    finiteHermitianComplexifiedReadout R hn
      (Matrix.vecMulVec ψ (star ψ)) ≤
        dotProduct (star ψ) ψ := by
  by_cases hψ : ψ = 0
  · subst ψ
    have hzero :
        Matrix.vecMulVec (0 : ι → ℂ) (star (0 : ι → ℂ)) =
          (0 : Matrix ι ι ℂ) := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hzero, finiteHermitianComplexifiedReadout_zero]
    simp [dotProduct]
  · let ρ := finitePureVector_rankOneDensityState ψ hψ
    let s := finitePureVectorNormSq ψ
    have hs : 0 < s := finitePureVector_normSq_pos ψ hψ
    have hscale := finitePureVector_rankOne_eq_normSq_smul_density ψ hψ
    rw [hscale, finiteHermitianComplexifiedReadout_smul,
      finiteHermitianComplexifiedReadout_eq_on_density,
      finitePureVector_dotProduct_eq_normSq]
    have hbound :
        finitePureVectorNormSq ψ *
          R.value (finitePureVector_rankOneDensityState ψ hψ) ≤
          finitePureVectorNormSq ψ := by
      simpa using
        (mul_le_mul_of_nonneg_left
          (R.probability_le_one
            (finitePureVector_rankOneDensityState ψ hψ))
          (finitePureVector_normSq_pos ψ hψ).le)
    exact_mod_cast hbound

/-- The affine density-domain readout, extended complex-linearly,
packages as a FiniteAffineQuantumReadout. -/
def finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    FiniteAffineQuantumReadout ι where
  functional :=
    { toFun := finiteHermitianComplexifiedReadout R hn
      map_add' := finiteHermitianComplexifiedReadout_add R hn
      map_smul' := finiteHermitianComplexifiedReadout_smul R hn }
  star_compatible := finiteHermitianComplexifiedReadout_adjoint R hn
  pure_nonneg := finiteHermitianComplexifiedReadout_pure_nonneg R hn
  pure_le_normSq :=
    finiteHermitianComplexifiedReadout_pure_le_normSq R hn

/-- Theorem 8.17: the affine density-domain probability is represented
by a finite Hermitian effect E with 0 ≤ E ≤ I. The trace identity
is stated as an equality in ℂ, not merely equality of real parts. -/
theorem finiteDensityDomainAffineReadout_theorem_817
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    let Q := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn
    let E := finiteAffineReadoutEffect Q
    (∀ ρ : FiniteGeneralDensityState ι,
      (R.value ρ : ℂ) = Matrix.trace (ρ.matrix * E)) ∧
    Matrix.PosSemidef E ∧
    Matrix.PosSemidef (1 - E) := by
  let Q := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn
  let E := finiteAffineReadoutEffect Q
  refine ⟨?_, finiteAffineReadoutEffect_posSemidef Q,
    finiteAffineReadoutEffect_complement_posSemidef Q⟩
  intro ρ
  calc
    (R.value ρ : ℂ) =
        finiteHermitianComplexifiedReadout R hn ρ.matrix :=
      (finiteHermitianComplexifiedReadout_eq_on_density R hn ρ).symm
    _ = Q.functional ρ.matrix := rfl
    _ = Matrix.trace (ρ.matrix * E) :=
      finiteAffineReadout_trace_representation Q ρ.matrix

/-- Uniqueness of the effect matrix from its pure-vector readouts,
using the existing polarization/uniqueness theorem. -/
theorem finiteDensityDomainAffineReadout_effect_unique
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (S : FiniteAffineQuantumReadout ι)
    (h : ∀ ψ : ι → ℂ,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn).functional
          (Matrix.vecMulVec ψ (star ψ)) =
        S.functional (Matrix.vecMulVec ψ (star ψ))) :
    finiteAffineReadoutEffect
        (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn) =
      finiteAffineReadoutEffect S :=
  finiteAffineReadoutEffect_unique_of_pure
    (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn)
    S h


/-- Uniqueness in the density-domain formulation: two affine
readouts with identical probabilities on every density matrix have
the same reconstructed effect. The reduction to normalized
rank-one density matrices and complex homogeneity gives equality on
all pure rank-one matrices; polarization then gives equality of the
effects. -/
theorem finiteDensityDomainAffineReadout_effect_unique_of_value_eq
    (R S : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hRS : ∀ ρ : FiniteGeneralDensityState ι, R.value ρ = S.value ρ) :
    finiteAffineReadoutEffect
        (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn) =
      finiteAffineReadoutEffect
        (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout S hn) := by
  let Q := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn
  let T := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout S hn
  apply finiteAffineReadoutEffect_unique_of_pure Q T
  intro ψ
  by_cases hψ : ψ = 0
  · subst ψ
    have hzero :
        Matrix.vecMulVec (0 : ι → ℂ) (star (0 : ι → ℂ)) =
          (0 : Matrix ι ι ℂ) := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hzero]
    simp
  · let ρ := finitePureVector_rankOneDensityState ψ hψ
    have hscale := finitePureVector_rankOne_eq_normSq_smul_density ψ hψ
    have hR :
        Q.functional ρ.matrix = (R.value ρ : ℂ) := by
      change finiteHermitianComplexifiedReadout R hn ρ.matrix = _
      exact finiteHermitianComplexifiedReadout_eq_on_density R hn ρ
    have hS :
        T.functional ρ.matrix = (S.value ρ : ℂ) := by
      change finiteHermitianComplexifiedReadout S hn ρ.matrix = _
      exact finiteHermitianComplexifiedReadout_eq_on_density S hn ρ
    calc
      Q.functional (Matrix.vecMulVec ψ (star ψ)) =
          (finitePureVectorNormSq ψ : ℂ) * (R.value ρ : ℂ) := by
            rw [hscale, map_smul, hR]
            simp only [smul_eq_mul]
      _ = (finitePureVectorNormSq ψ : ℂ) * (S.value ρ : ℂ) := by
            exact congrArg (fun x : ℝ => (finitePureVectorNormSq ψ : ℂ) * (x : ℂ))
              (hRS ρ)
      _ = T.functional (Matrix.vecMulVec ψ (star ψ)) := by
            rw [hscale, map_smul, hS]
            simp only [smul_eq_mul]

end

end CRPCRD
