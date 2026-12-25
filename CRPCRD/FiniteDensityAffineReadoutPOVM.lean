import Mathlib
import CRPCRD.FiniteDensityAffineReadoutEffect
import CRPCRD.FiniteGeneralQuantumMeasurement

/-!
# POVM reconstruction from a normalized finite family of affine readouts

A finite family of density-domain affine probability readouts whose
values sum to one on every density matrix determines a finite POVM.
The proof first complexifies every outcome readout, then uses the
rank-one density states and the matrix-unit polarization identity to
prove that the reconstructed effects sum to the identity.

This module has not yet been checked by a local Lean build.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The complex-linear functional obtained by summing the
complexifications of a finite family of density-domain readouts. -/
def finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun A => ∑ k,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim_positiveDim
        (R k) hn).functional A
    map_add' := by
      intro A B
      simp only [map_add]
      exact Finset.sum_add_distrib
    map_smul' := by
      intro c A
      simp only [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum]
      simp [RingHom.id_apply] }

/-- On every rank-one matrix, the sum functional is exactly the
squared norm, provided the outcome probabilities sum to one on
density matrices. -/
theorem finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim_pure_positiveDim_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1)
    (ψ : ι → ℂ) :
    finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim_positiveDim R hn
      (Matrix.vecMulVec ψ (star ψ)) =
        dotProduct (star ψ) ψ := by
  by_cases hψ : ψ = 0
  · subst ψ
    have hzero :
        Matrix.vecMulVec (0 : ι → ℂ) (star (0 : ι → ℂ)) =
          (0 : Matrix ι ι ℂ) := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hzero]
    simp [finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim, dotProduct]
  · let ρ := finitePureVector_rankOneDensityState ψ hψ
    have hscale := finitePureVector_rankOne_eq_normSq_smul_density ψ hψ
    have hsumDensity :
        (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
          (R k) hn).functional ρ.matrix) = (1 : ℂ) := by
      calc
        (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
            (R k) hn).functional ρ.matrix) =
            ∑ k, ((R k).value ρ : ℂ) := by
              apply Finset.sum_congr rfl
              intro k hk
              change finiteHermitianComplexifiedReadout (R k) hn
                ρ.matrix = _
              exact finiteHermitianComplexifiedReadout_eq_on_density
                (R k) hn ρ
        _ = 1 := by
          exact_mod_cast hprob ρ
    have hpure :
        finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim R hn
          (Matrix.vecMulVec ψ (star ψ)) = (finitePureVectorNormSq ψ : ℂ) := by
      change (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn).functional (Matrix.vecMulVec ψ (star ψ))) =
          (finitePureVectorNormSq ψ : ℂ)
      rw [hscale]
      simp only [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum, hsumDensity]
      simp
    calc
      finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim R hn
          (Matrix.vecMulVec ψ (star ψ)) = (finitePureVectorNormSq ψ : ℂ) := hpure
      _ = dotProduct (star ψ) ψ :=
        (finitePureVector_dotProduct_eq_normSq ψ).symm

/-- The identity trace functional, packaged as a finite affine
quantum readout. Its pure-vector value is the squared norm. -/
def finiteIdentityTraceAffineQuantumReadout :
    FiniteAffineQuantumReadout ι where
  functional :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  star_compatible := by
    intro A
    simp [Matrix.trace, Matrix.conjTranspose_apply]
  pure_nonneg := by
    intro ψ
    have htrace :
        Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
          dotProduct (star ψ) ψ := by
      calc
        Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
            Matrix.trace (Matrix.vecMulVec ψ (star ψ) * 1) := by simp
        _ = dotProduct (star ψ) (1 *ᵥ ψ) :=
          finiteTrace_rankOne_mul 1 ψ
        _ = dotProduct (star ψ) ψ := by simp
    change 0 ≤ Matrix.trace (Matrix.vecMulVec ψ (star ψ))
    rw [htrace, finitePureVector_dotProduct_eq_normSq]
    exact_mod_cast
      (Finset.sum_nonneg fun i hi => sq_nonneg (‖ψ i‖))
  pure_le_normSq := by
    intro ψ
    have htrace :
        Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
          dotProduct (star ψ) ψ := by
      calc
        Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
            Matrix.trace (Matrix.vecMulVec ψ (star ψ) * 1) := by simp
        _ = dotProduct (star ψ) (1 *ᵥ ψ) :=
          finiteTrace_rankOne_mul 1 ψ
        _ = dotProduct (star ψ) ψ := by simp
    change Matrix.trace (Matrix.vecMulVec ψ (star ψ)) ≤
      dotProduct (star ψ) ψ
    rw [htrace]

/-- The effect represented by the identity trace functional is the
identity matrix. -/
theorem finiteAffineReadoutEffect_identityTrace :
    finiteAffineReadoutEffect finiteIdentityTraceAffineQuantumReadout =
      (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [finiteAffineReadoutEffect,
      finiteIdentityTraceAffineQuantumReadout, Matrix.trace,
      Matrix.stdBasisMatrix]
  · change Matrix.trace (Matrix.stdBasisMatrix j i 1) =
      (1 : Matrix ι ι ℂ) i j
    change (∑ x : ι, (Matrix.stdBasisMatrix j i (1 : ℂ)) x x) =
      (1 : Matrix ι ι ℂ) i j
    calc
      (∑ x : ι, (Matrix.stdBasisMatrix j i (1 : ℂ)) x x) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        change (if j = x ∧ i = x then (1 : ℂ) else 0) = 0
        by_cases h : j = x ∧ i = x
        · exact False.elim (hij (h.2.trans h.1.symm))
        · simp [h]
      _ = (1 : Matrix ι ι ℂ) i j := by simp [hij]

/-- Package the sum of a normalized family of density-domain
readouts as a finite affine quantum readout. -/
def finiteDensityDomainAffineReadoutFamily_sumReadout_positiveDim_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1) :
    FiniteAffineQuantumReadout ι where
  functional :=
    finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim R hn
  star_compatible := by
    intro A
    change
      (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn).functional Aᴴ) =
        star (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
          (R k) hn).functional A)
    calc
      (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
          (R k) hn).functional Aᴴ) =
          ∑ k, star ((finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
            (R k) hn).functional A) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
                (R k) hn).star_compatible A
      _ = star (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
            (R k) hn).functional A) := by simp
  pure_nonneg := by
    intro ψ
    change 0 ≤ finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim
      R hn (Matrix.vecMulVec ψ (star ψ))
    simp only [finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim]
    apply Finset.sum_nonneg
    intro k hk
    exact (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
      (R k) hn).pure_nonneg ψ
  pure_le_normSq := by
    intro ψ
    rw [finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim_pure_positiveDim_positiveDim
      R hn hprob ψ]

/-- The effects reconstructed from the individual outcomes sum to
the effect reconstructed from the summed functional. -/
theorem finiteDensityDomainAffineReadoutFamily_effect_sum_eq_sumReadoutEffect_positiveDim_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1) :
    (∑ k, finiteAffineReadoutEffect
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn)) =
      finiteAffineReadoutEffect
        (finiteDensityDomainAffineReadoutFamily_sumReadout_positiveDim_positiveDim R hn hprob) := by
  ext i j
  simp only [Matrix.sum_apply, finiteAffineReadoutEffect]
  change
    (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
      (R k) hn).functional (Matrix.stdBasisMatrix j i 1)) =
      ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn).functional (Matrix.stdBasisMatrix j i 1)
  rfl

/-- Completeness of the reconstructed effects. The equality on
rank-one matrices is extended to all matrix units by
finiteMatrixUnit_polarization, through the existing pure-readout
uniqueness theorem. -/
theorem finiteDensityDomainAffineReadoutFamily_effects_sum_eq_one_positiveDim_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1) :
    (∑ k, finiteAffineReadoutEffect
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn)) = (1 : Matrix ι ι ℂ) := by
  rw [finiteDensityDomainAffineReadoutFamily_effect_sum_eq_sumReadoutEffect_positiveDim_positiveDim
    R hn hprob]
  calc
    finiteAffineReadoutEffect
        (finiteDensityDomainAffineReadoutFamily_sumReadout_positiveDim R hn hprob) =
      finiteAffineReadoutEffect finiteIdentityTraceAffineQuantumReadout :=
        finiteAffineReadoutEffect_unique_of_pure
          (finiteDensityDomainAffineReadoutFamily_sumReadout_positiveDim R hn hprob)
          finiteIdentityTraceAffineQuantumReadout
          (by
            intro ψ
            change finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim R hn
              (Matrix.vecMulVec ψ (star ψ)) =
              Matrix.trace (Matrix.vecMulVec ψ (star ψ))
            rw [finiteDensityDomainAffineReadoutFamily_sumFunctional_positiveDim_pure_positiveDim
              R hn hprob ψ]
            symm
            calc
              Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
                  Matrix.trace (Matrix.vecMulVec ψ (star ψ) * 1) := by simp
              _ = dotProduct (star ψ) (1 *ᵥ ψ) :=
                finiteTrace_rankOne_mul 1 ψ
              _ = dotProduct (star ψ) ψ := by simp)
    _ = 1 := finiteAffineReadoutEffect_identityTrace

/-- A normalized finite family of affine density-domain probability
readouts determines a finite general POVM. Each effect is positive
by Theorem 8.17, and completeness is proved by polarization. -/
def finiteDensityDomainAffineReadouts_toFiniteGeneralPOVM_positiveDim
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1) :
    FiniteGeneralPOVM ι κ where
  effects := fun k =>
    finiteAffineReadoutEffect
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn)
  effects_positive := by
    intro k
    exact finiteAffineReadoutEffect_posSemidef
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim
        (R k) hn)
  normalized :=
    finiteDensityDomainAffineReadoutFamily_effects_sum_eq_one_positiveDim_positiveDim
      R hn hprob

/-- A normalized family of affine density-domain readouts determines
a finite POVM in every finite dimension. In dimension zero the matrix
space is a singleton and its identity is the zero matrix, so the
unique zero effects form the (vacuously normalized) POVM. -/
def finiteDensityDomainAffineReadouts_toFiniteGeneralPOVM
    (R : κ → FiniteDensityDomainAffineReadout ι)
    (hprob : ∀ ρ : FiniteGeneralDensityState ι,
      (∑ k, (R k).value ρ) = 1) :
    FiniteGeneralPOVM ι κ := by
  classical
  by_cases hn : 0 < (Fintype.card ι : ℝ)
  · exact finiteDensityDomainAffineReadouts_toFiniteGeneralPOVM_positiveDim
      R hn hprob
  · have hcardReal : (Fintype.card ι : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    have hcard : Fintype.card ι = 0 := by
      exact_mod_cast hcardReal
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    refine
      { effects := fun k =>
          finiteAffineReadoutEffect
            (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout
              (R k))
        effects_positive := ?_
        normalized := ?_ }
    · intro k
      exact finiteAffineReadoutEffect_posSemidef _
    · ext i j
      exact isEmptyElim i

end

end CRPCRD
