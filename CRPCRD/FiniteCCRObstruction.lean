import Mathlib

/-!
# Finite-dimensional canonical-commutator obstruction

A finite-matrix boundary result related to Corollary 10.2 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The trace of every finite-dimensional matrix commutator is zero.
Consequently no pair of finite complex matrices can satisfy
[X,P] = iℏ I with ℏ ≠ 0. This explains why the canonical
commutation relation requires an infinite-dimensional setting or
unbounded-operator domain qualifications; it does not formalize
the continuum canonical commutator itself.
-/

namespace CRPCRD

noncomputable section

/-- Ordinary trace of a finite complex matrix. -/
def finiteMatrixTrace {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, A i i

/-- Cyclicity of the trace for a product of two finite matrices. -/
theorem finiteMatrixTrace_mul_comm
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    finiteMatrixTrace (A * B) = finiteMatrixTrace (B * A) := by
  classical
  unfold finiteMatrixTrace
  calc
    (∑ i, (A * B) i i) =
        ∑ i, ∑ j, A i j * B j i := by
          simp [Matrix.mul_apply]
    _ = ∑ j, ∑ i, B j i * A i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ j, (B * A) j j := by
          simp [Matrix.mul_apply, mul_comm]

/-- Trace of a scalar multiple of the identity matrix. -/
theorem finiteMatrixTrace_smul_one
    {n : ℕ} (c : ℂ) :
    finiteMatrixTrace (c • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (n : ℂ) * c := by
  classical
  simp [finiteMatrixTrace, Matrix.one_apply]

/-- The trace of a finite matrix commutator is zero. -/
theorem finiteMatrixTrace_commutator_zero
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    finiteMatrixTrace (A * B - B * A) = 0 := by
  calc
    finiteMatrixTrace (A * B - B * A) =
        finiteMatrixTrace (A * B) - finiteMatrixTrace (B * A) := by
          simp [finiteMatrixTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
    _ = 0 := by rw [finiteMatrixTrace_mul_comm]; ring

/-- No finite-dimensional complex matrix pair satisfies the exact
canonical commutation relation with nonzero ℏ. -/
theorem finiteMatrix_canonical_commutator_impossible
    {n : ℕ} (hn : 0 < n) (ℏ : ℝ) (hℏ : ℏ ≠ 0)
    (X P : Matrix (Fin n) (Fin n) ℂ) :
    X * P - P * X ≠
      (Complex.I * (ℏ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro hcomm
  have htrace := congrArg finiteMatrixTrace hcomm
  rw [finiteMatrixTrace_commutator_zero,
    finiteMatrixTrace_smul_one] at htrace
  have hnC : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hℏC : (ℏ : ℂ) ≠ 0 := by
    exact_mod_cast hℏ
  have hI : Complex.I ≠ 0 := by norm_num
  have hc : Complex.I * (ℏ : ℂ) ≠ 0 :=
    mul_ne_zero hI hℏC
  have hprod : (n : ℂ) * (Complex.I * (ℏ : ℂ)) = 0 :=
    htrace.symm
  exact (mul_eq_zero.mp hprod).elim hnC hc

end

end CRPCRD
