import Mathlib
import CRPCRD.FiniteDensitySpectralMixture
import CRPCRD.FiniteDensityAffineExtension

/-!
# Density state associated with an arbitrary nonzero pure vector

The squared norm is written in the same dot-product form used by
FiniteAffineQuantumReadout. The normalized rank-one matrix is a
finite density state. The spectral-mixture module's rank-one
positivity construction is reused.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared norm of a finite complex vector, as a real sum. -/
def finitePureVectorNormSq (ψ : ι → ℂ) : ℝ :=
  ∑ i, ‖ψ i‖ ^ 2

/-- The dot product of a vector with itself is its real squared norm. -/
theorem finitePureVector_dotProduct_eq_normSq
    (ψ : ι → ℂ) :
    dotProduct (star ψ) ψ =
      (finitePureVectorNormSq ψ : ℂ) := by
  simp [finitePureVectorNormSq, dotProduct,
    Complex.norm_mul_self_eq_normSq,
    Complex.normSq_eq_conj_mul_self]

/-- A nonzero finite vector has strictly positive squared norm. -/
theorem finitePureVector_normSq_pos
    (ψ : ι → ℂ) (hψ : ψ ≠ 0) :
    0 < finitePureVectorNormSq ψ := by
  obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hψ
    funext j
    exact h j
  have hterm : 0 < ‖ψ i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hsum :
      ‖ψ i‖ ^ 2 ≤ finitePureVectorNormSq ψ := by
    unfold finitePureVectorNormSq
    exact Finset.single_le_sum
      (fun j hj => sq_nonneg (‖ψ j‖)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hsum

/-- The normalized rank-one matrix of a nonzero vector is a
finite-dimensional density state. Its normalization uses precisely
the dot-product squared norm appearing in the pure-vector fields of
FiniteAffineQuantumReadout. -/
def finitePureVector_rankOneDensityState
    (ψ : ι → ℂ) (hψ : ψ ≠ 0) :
    FiniteGeneralDensityState ι :=
  let s := finitePureVectorNormSq ψ
  let hs := finitePureVector_normSq_pos ψ hψ
  { matrix := ((1 / s : ℝ) : ℂ) •
      Matrix.vecMulVec ψ (star ψ)
    positive := finiteDensityAffine_posSemidef_real_smul
      (Matrix.vecMulVec ψ (star ψ))
      (Matrix.posSemidef_vecMulVec_self_star ψ)
      (1 / s) (by positivity)
    trace_one := by
      have hdot := finitePureVector_dotProduct_eq_normSq ψ
      have htrace :
          Matrix.trace (Matrix.vecMulVec ψ (star ψ)) = (s : ℂ) := by
        simp [Matrix.trace, Matrix.vecMulVec, dotProduct,
          finitePureVectorNormSq, Complex.norm_mul_self_eq_normSq,
          Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [Matrix.trace_smul, htrace]
      push_cast
      field_simp [ne_of_gt hs] }

end

end CRPCRD
