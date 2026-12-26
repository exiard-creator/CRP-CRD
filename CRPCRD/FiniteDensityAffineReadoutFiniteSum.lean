import Mathlib
import CRPCRD.FiniteDensityAffineCastSucc

/-!
# Affine readout preservation for arbitrary finite weighted mixtures

This module proves the finite-index preservation law by induction on
the cardinality of Fin n. The empty index type is excluded by the
normalization hypothesis. The successor step separates the final
weight, handles weight one directly, and otherwise constructs the
normalized tail state from finiteDensityWeightedMixture.

This is an implementation of the density-domain binary affine law;
it does not assert an affine extension to arbitrary Hermitian
trace-one matrices. No existing declarations are modified. This
module is unverified pending a local Lean 4.19.0 / Mathlib 4.19.0
build. The user-managed error/ directory is not part of this change.
-/

namespace CRPCRD

open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An affine readout preserves every normalized nonnegative finite
weighted mixture of density states indexed by Fin n. -/
theorem finiteDensityDomainAffineReadout_finiteWeightedSum
    (R : FiniteDensityDomainAffineReadout ι) :
    ∀ (n : ℕ)
      (w : Fin n → ℝ)
      (ρ : Fin n → FiniteGeneralDensityState ι)
      (hw : ∀ i, 0 ≤ w i)
      (hsum : ∑ i : Fin n, w i = 1),
      R.value (finiteDensityWeightedMixture w ρ hw hsum) =
        ∑ i : Fin n, w i * R.value (ρ i) := by
  intro n
  induction n with
  | zero =>
      intro w ρ hw hsum
      simp at hsum
  | succ n ih =>
      intro w ρ hw hsum
      let q : ℝ := w (Fin.last n)
      have htail :
          (∑ i : Fin n, w (Fin.castSucc i)) = 1 - q := by
        have hsplit :=
          Fin.sum_univ_castSucc (fun i : Fin (n + 1) => w i)
        have hsplit' :
            (∑ i : Fin n, w (Fin.castSucc i)) + q = 1 := by
          simpa [q] using hsplit.symm.trans hsum
        linarith
      have hq0 : 0 ≤ q := hw (Fin.last n)
      have hq1 : q ≤ 1 := by
        have htail_nonneg :
            0 ≤ ∑ i : Fin n, w (Fin.castSucc i) :=
          Finset.sum_nonneg (fun i hi => hw (Fin.castSucc i))
        rw [htail] at htail_nonneg
        linarith
      by_cases hq : q = 1
      · have htail_zero :
            (∑ i : Fin n, w (Fin.castSucc i)) = 0 := by
          rw [htail, hq]
          ring
        have hzero :
            ∀ i : Fin n, w (Fin.castSucc i) = 0 :=
          finiteDensityAffine_nonneg_sum_eq_zero
            (fun i : Fin n => w (Fin.castSucc i))
            (fun i => hw (Fin.castSucc i)) htail_zero
        have hmatrix_tail :
            (∑ i : Fin n,
              (w (Fin.castSucc i) : ℂ) •
                (ρ (Fin.castSucc i)).matrix) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp [hzero i]
        have hstate :
            finiteDensityWeightedMixture w ρ hw hsum =
              ρ (Fin.last n) := by
          apply FiniteGeneralDensityState.ext
          ext i j
          rw [finiteDensityWeightedMixture_matrix_castSucc]
          have hentry := congrArg (fun M : Matrix ι ι ℂ => M i j) hmatrix_tail
          simp [q, hq] at hentry ⊢
          exact hentry
        rw [hstate, finiteDensityWeightedReadoutSum_castSucc]
        simp [hq, q, hzero]
      · have hq_lt : q < 1 := lt_of_le_of_ne hq1 hq
        have hden : 0 < 1 - q := sub_pos.mpr hq_lt
        let v : Fin n → ℝ :=
          fun i => w (Fin.castSucc i) / (1 - q)
        have hv_nonneg : ∀ i : Fin n, 0 ≤ v i := by
          intro i
          exact finiteDensityAffine_normalizedWeights_nonneg
            (fun j : Fin n => w (Fin.castSucc j))
            (1 - q) hden (fun j => hw (Fin.castSucc j)) i
        have hv_sum : ∑ i : Fin n, v i = 1 := by
          dsimp [v]
          exact finiteDensityAffine_normalizedWeights_sum
            (fun i : Fin n => w (Fin.castSucc i))
            (1 - q) (ne_of_gt hden) htail
        let σ : FiniteGeneralDensityState ι :=
          finiteDensityWeightedMixture v
            (fun i => ρ (Fin.castSucc i)) hv_nonneg hv_sum
        have ih_tail :
            R.value σ =
              ∑ i : Fin n,
                v i * R.value (ρ (Fin.castSucc i)) := by
          simpa [σ] using
            ih v (fun i => ρ (Fin.castSucc i)) hv_nonneg hv_sum
        have hreadout_cast :
            R.value σ =
              (∑ i : Fin n,
                w (Fin.castSucc i) *
                  R.value (ρ (Fin.castSucc i))) / (1 - q) := by
          rw [ih_tail]
          dsimp [v]
          calc
            (∑ i : Fin n,
                (w (Fin.castSucc i) / (1 - q)) *
                  R.value (ρ (Fin.castSucc i))) =
                ∑ i : Fin n,
                  (w (Fin.castSucc i) *
                    R.value (ρ (Fin.castSucc i))) / (1 - q) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      ring
            _ = _ := by rw [Finset.sum_div]
        have hEraseWeight :
            (∑ i ∈ Finset.univ.erase (Fin.last n), w i) =
              ∑ i : Fin n, w (Fin.castSucc i) := by
          have h₁ :
              (∑ i ∈ Finset.univ.erase (Fin.last n), w i) +
                w (Fin.last n) =
                ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), w i :=
            Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last n))
          have h₂ := Fin.sum_univ_castSucc
            (fun i : Fin (n + 1) => w i)
          linarith
        have hEraseReadout :
            (∑ i ∈ Finset.univ.erase (Fin.last n),
              w i * R.value (ρ i)) =
              ∑ i : Fin n,
                w (Fin.castSucc i) *
                  R.value (ρ (Fin.castSucc i)) := by
          have h₁ :
              (∑ i ∈ Finset.univ.erase (Fin.last n),
                w i * R.value (ρ i)) +
                w (Fin.last n) * R.value (ρ (Fin.last n)) =
                ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
                  w i * R.value (ρ i) :=
            Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last n))
          have h₂ := Fin.sum_univ_castSucc
            (fun i : Fin (n + 1) =>
              w i * R.value (ρ i))
          linarith
        have htail_weight :
            (∑ i ∈ Finset.univ.erase (Fin.last n), w i) =
              1 - w (Fin.last n) := by
          rw [hEraseWeight]
          simpa [q] using htail
        have htail_readout :
            R.value σ =
              (∑ i ∈ Finset.univ.erase (Fin.last n),
                w i * R.value (ρ i)) /
                (1 - w (Fin.last n)) := by
          rw [hEraseReadout]
          simpa [q] using hreadout_cast
        have hα0 : 0 ≤ 1 - w (Fin.last n) := by
          simpa [q] using le_of_lt hden
        have hα1 : 1 - w (Fin.last n) ≤ 1 := by
          linarith
        have hdecomp :
            finiteDensityWeightedMixture w ρ hw hsum =
              finiteDensityConvexMix σ (ρ (Fin.last n))
                (1 - w (Fin.last n)) hα0 hα1 := by
          apply FiniteGeneralDensityState.ext
          ext i j
          rw [finiteDensityWeightedMixture_matrix_castSucc]
          simp only [finiteDensityConvexMix, Matrix.add_apply,
            Matrix.smul_apply, Matrix.sum_apply, σ,
            finiteDensityWeightedMixture]
          have hlast :
              1 - (1 - w (Fin.last n)) = w (Fin.last n) := by ring
          rw [hlast]
          simp only [smul_eq_mul]
          have htail_matrix :
              (∑ k : Fin n,
                (w (Fin.castSucc k) : ℂ) *
                  (ρ (Fin.castSucc k)).matrix i j) =
                (1 - q : ℂ) *
                  ∑ k : Fin n,
                    (v k : ℂ) * (ρ (Fin.castSucc k)).matrix i j := by
            calc
              (∑ k : Fin n,
                  (w (Fin.castSucc k) : ℂ) *
                    (ρ (Fin.castSucc k)).matrix i j) =
                  ∑ k : Fin n,
                    (1 - q : ℂ) *
                      ((v k : ℂ) * (ρ (Fin.castSucc k)).matrix i j) := by
                        apply Finset.sum_congr rfl
                        intro k hk
                        have hdenC : (1 - (q : ℂ)) ≠ 0 := by
                          exact_mod_cast (ne_of_gt hden)
                        have hvk :
                            (1 - (q : ℂ)) * (v k : ℂ) =
                              (w (Fin.castSucc k) : ℂ) := by
                          dsimp [v]
                          push_cast
                          field_simp [hdenC] <;> ring
                        calc
                          ((w (Fin.castSucc k) : ℂ) *
                              (ρ (Fin.castSucc k)).matrix i j) =
                              ((1 - (q : ℂ)) * (v k : ℂ)) *
                                (ρ (Fin.castSucc k)).matrix i j := by
                                  rw [hvk]
                          _ = (1 - (q : ℂ)) *
                                ((v k : ℂ) *
                                  (ρ (Fin.castSucc k)).matrix i j) := by ring
              _ = (1 - q : ℂ) *
                    ∑ k : Fin n,
                      (v k : ℂ) * (ρ (Fin.castSucc k)).matrix i j := by
                        symm
                        rw [Finset.mul_sum]
          have hcoeff :
              ((1 - w (Fin.last n) : ℝ) : ℂ) = (1 - q : ℂ) := by
            simp [q]
          rw [hcoeff, ← htail_matrix]
        have hstep :=
          finiteDensityDomainAffineReadout_lastWeight_step
            R w ρ hw hsum (Fin.last n) σ htail_weight
            htail_readout hα0 hα1 hq_lt hdecomp
        rw [finiteDensityWeightedReadoutSum_castSucc]
        rw [← hEraseReadout]
        simpa [q] using hstep
end

/-- An affine readout preserves every normalized nonnegative finite
weighted mixture indexed by an arbitrary finite type. This removes
the special `Fin n` indexing restriction by transporting the family
along a finite equivalence.

**Assumptions:** a finite index type `κ`; nonnegative real weights
whose finite sum is one; and a density state at each index. The
readout satisfies the existing binary affine law. -/
theorem finiteDensityDomainAffineReadout_finiteWeightedMixture
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : FiniteDensityDomainAffineReadout ι)
    (w : κ → ℝ) (ρ : κ → FiniteGeneralDensityState ι)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    R.value (finiteDensityWeightedMixture w ρ hw hsum) =
      ∑ k, w k * R.value (ρ k) := by
  classical
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let w' : Fin (Fintype.card κ) → ℝ := fun i => w (e.symm i)
  let ρ' : Fin (Fintype.card κ) → FiniteGeneralDensityState ι :=
    fun i => ρ (e.symm i)
  have hw' : ∀ i, 0 ≤ w' i := by
    intro i
    exact hw (e.symm i)
  have hsum' : ∑ i, w' i = 1 := by
    simpa [w'] using
      (Equiv.sum_comp e.symm (fun k => w k)).trans hsum
  have hstate :
      finiteDensityWeightedMixture w' ρ' hw' hsum' =
        finiteDensityWeightedMixture w ρ hw hsum := by
    apply FiniteGeneralDensityState.ext
    simp only [finiteDensityWeightedMixture, w', ρ']
    exact Equiv.sum_comp e.symm
      (fun k => (w k : ℂ) • (ρ k).matrix)
  have hreadout :=
    finiteDensityDomainAffineReadout_finiteWeightedSum
      R (Fintype.card κ) w' ρ' hw' hsum'
  rw [← hstate]
  calc
    R.value (finiteDensityWeightedMixture w' ρ' hw' hsum') =
        ∑ i : Fin (Fintype.card κ), w' i * R.value (ρ' i) :=
      hreadout
    _ = ∑ k, w k * R.value (ρ k) := by
      simpa [w', ρ'] using
        (Equiv.sum_comp e.symm
          (fun k => w k * R.value (ρ k)))

end CRPCRD
