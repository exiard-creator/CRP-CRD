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
  calc
    dotProduct (star ψ) ψ =
        ∑ i, star (ψ i) * ψ i := by simp [dotProduct]
    _ = ∑ i, (‖ψ i‖ ^ 2 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        star (ψ i) * ψ i = (Complex.normSq (ψ i) : ℂ) :=
          Complex.normSq_eq_conj_mul_self.symm
        _ = (‖ψ i‖ ^ 2 : ℂ) := by
          rw [← Complex.norm_mul_self_eq_normSq]
          simp [pow_two]
    _ = (finitePureVectorNormSq ψ : ℂ) := by
      simp [finitePureVectorNormSq]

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
    positive := by
      apply finiteDensityAffine_posSemidef_real_smul
        (Matrix.vecMulVec ψ (star ψ)) ?_ (1 / s) (by positivity)
      refine ⟨?_, ?_⟩
      · apply Matrix.IsHermitian.ext
        intro i j
        simp [Matrix.vecMulVec, Matrix.vecMulVec_apply,
          Matrix.conjTranspose_apply, star_mul, mul_comm]
      · intro x
        let z : ℂ := dotProduct (star ψ) x
        have hmul :
            (Matrix.vecMulVec ψ (star ψ)) *ᵥ x =
              fun i => ψ i * z := by
          funext i
          change (∑ j, (ψ i * star (ψ j)) * x j) = ψ i * z
          calc
            (∑ j, (ψ i * star (ψ j)) * x j) =
                ∑ j, ψ i * (star (ψ j) * x j) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = ψ i * (∑ j, star (ψ j) * x j) := by
                  symm
                  rw [Finset.mul_sum]
            _ = ψ i * z := rfl
        have hstar : star z =
            ∑ i, star (x i) * ψ i := by
          change star (∑ i, star (ψ i) * x i) = _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [map_mul, star_mul, star_star]
          ring
        have hquad :
            dotProduct (star x)
              ((Matrix.vecMulVec ψ (star ψ)) *ᵥ x) = star z * z := by
          calc
            dotProduct (star x)
                ((Matrix.vecMulVec ψ (star ψ)) *ᵥ x) =
                ∑ i, star (x i) * (ψ i * z) := by
                  simp [dotProduct, hmul]
            _ = ∑ i, (star (x i) * ψ i) * z := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (∑ i, star (x i) * ψ i) * z := by
                  symm
                  rw [Finset.sum_mul]
            _ = star z * z := by rw [hstar]
        rw [hquad]
        exact star_mul_self_nonneg z
    trace_one := by
      have hdot := finitePureVector_dotProduct_eq_normSq ψ
      have htrace :
          Matrix.trace (Matrix.vecMulVec ψ (star ψ)) = (s : ℂ) := by
        calc
          Matrix.trace (Matrix.vecMulVec ψ (star ψ)) =
              dotProduct (star ψ) ψ := by
                simp [Matrix.trace, Matrix.vecMulVec, Matrix.vecMulVec_apply,
                  dotProduct, mul_comm]
          _ = (s : ℂ) := by
                simpa [s] using finitePureVector_dotProduct_eq_normSq ψ
      rw [Matrix.trace_smul, htrace]
      push_cast
      field_simp [ne_of_gt hs] }

end

end CRPCRD
