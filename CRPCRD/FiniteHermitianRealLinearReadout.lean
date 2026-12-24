import Mathlib
import CRPCRD.FiniteDensityAffineRealExtension

/-!
# Real-linear readout on finite-dimensional Hermitian matrices

A Hermitian matrix is packaged together with its real trace and the
proof that its complex matrix trace is the corresponding real scalar.
The normalization map therefore has a trace-one Hermitian codomain by
construction. The functional is obtained from the trace-one affine
extension and its arbitrary-real affine law.

This module adds declarations only. No existing declarations are changed
and the user-managed error/ directory is untouched. A local Lean 4.19.0 /
Mathlib 4.19.0 build remains necessary.
-/

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hermitian matrix together with its real trace. The field
trace_eq certifies the coercion from the real trace to Matrix.trace. -/
@[ext]
structure FiniteHermitianRealTraceMatrix (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℂ
  hermitian : matrix.IsHermitian
  traceReal : ℝ
  trace_eq : Matrix.trace matrix = (traceReal : ℂ)

/-- The certified real trace is determined by the matrix field.
This lets structure extensionality proofs avoid repeating trace calculations. -/
theorem FiniteHermitianRealTraceMatrix.traceReal_eq_of_matrix_eq
    (H K : FiniteHermitianRealTraceMatrix ι)
    (h : H.matrix = K.matrix) :
    H.traceReal = K.traceReal := by
  have htrace : (H.traceReal : ℂ) = (K.traceReal : ℂ) := by
    calc
      (H.traceReal : ℂ) = Matrix.trace H.matrix := H.trace_eq.symm
      _ = Matrix.trace K.matrix := congrArg Matrix.trace h
      _ = (K.traceReal : ℂ) := K.trace_eq
  exact_mod_cast htrace

/-- Addition in the type of Hermitian matrices with certified real trace. -/
def finiteHermitianRealTraceAdd
    (H K : FiniteHermitianRealTraceMatrix ι) :
    FiniteHermitianRealTraceMatrix ι where
  matrix := H.matrix + K.matrix
  hermitian := H.hermitian.add K.hermitian
  traceReal := H.traceReal + K.traceReal
  trace_eq := by
    rw [Matrix.trace_add, H.trace_eq, K.trace_eq]
    push_cast
    ring

/-- Real scalar multiplication in the type of Hermitian matrices
with certified real trace. -/
def finiteHermitianRealTraceSMul
    (r : ℝ) (H : FiniteHermitianRealTraceMatrix ι) :
    FiniteHermitianRealTraceMatrix ι where
  matrix := (r : ℂ) • H.matrix
  hermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [Matrix.smul_apply, Complex.conj_ofReal, H.hermitian.apply]
  traceReal := r * H.traceReal
  trace_eq := by
    rw [Matrix.trace_smul, H.trace_eq]
    push_cast
    simp only [smul_eq_mul]

/-- Normalize a Hermitian matrix to trace one by adding the required
multiple of the fixed maximally mixed state. The subtype guarantees
that the result is Hermitian and has trace exactly one. -/
def finiteHermitianRealTraceNormalize
    (hn : 0 < (Fintype.card ι : ℝ))
    (H : FiniteHermitianRealTraceMatrix ι) :
    FiniteTraceOneHermitianMatrix ι where
  val := H.matrix +
    (((1 - H.traceReal : ℝ) : ℂ) •
      (finiteDensityMaximallyMixedState hn).matrix)
  property := by
    constructor
    · have hτ : (((1 - H.traceReal : ℝ) : ℂ) •
          (finiteDensityMaximallyMixedState hn).matrix).IsHermitian := by
        apply Matrix.IsHermitian.ext
        intro i j
        simp [Matrix.smul_apply, Complex.conj_ofReal,
          (finiteDensityMaximallyMixedState hn).positive.isHermitian.apply]
      exact H.hermitian.add hτ
    · rw [Matrix.trace_add, Matrix.trace_smul, H.trace_eq,
        (finiteDensityMaximallyMixedState hn).trace_one]
      push_cast
      simp only [smul_eq_mul]
      ring

/-- The real-linear extension on Hermitian matrices, defined by
subtracting the trace correction from the trace-one affine extension. -/
def finiteHermitianRealLinearReadout
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (H : FiniteHermitianRealTraceMatrix ι) : ℝ :=
  finiteDensityAffineExtendedReadout R hn
      (finiteHermitianRealTraceNormalize hn H) -
    (1 - H.traceReal) *
      R.value (finiteDensityMaximallyMixedState hn)

/-- The normalized trace-one representative of a density state is
the state itself. -/
theorem finiteHermitianRealTraceNormalize_density
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ρ : FiniteGeneralDensityState ι) :
    finiteHermitianRealTraceNormalize hn
      ⟨ρ.matrix, ρ.positive.isHermitian, 1, by
        simpa using ρ.trace_one⟩ =
      ⟨ρ.matrix, ρ.positive.isHermitian, ρ.trace_one⟩ := by
  apply Subtype.ext
  simp [finiteHermitianRealTraceNormalize]

/-- On density matrices, the real-linear extension agrees with the
original density-domain readout. -/
theorem finiteHermitianRealLinearReadout_eq_on_density
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (ρ : FiniteGeneralDensityState ι) :
    finiteHermitianRealLinearReadout R hn
      ⟨ρ.matrix, ρ.positive.isHermitian, 1, by
        simpa using ρ.trace_one⟩ =
      R.value ρ := by
  unfold finiteHermitianRealLinearReadout
  rw [finiteHermitianRealTraceNormalize_density R hn ρ]
  rw [finiteDensityAffineExtendedReadout_eq_on_density R hn ρ]
  simp

/-- The value of the functional on the maximally mixed reference state. -/
theorem finiteHermitianRealLinearReadout_maximallyMixed
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ)) :
    finiteHermitianRealLinearReadout R hn
      ⟨(finiteDensityMaximallyMixedState hn).matrix,
        (finiteDensityMaximallyMixedState hn).positive.isHermitian,
        1, by simpa using
          (finiteDensityMaximallyMixedState hn).trace_one⟩ =
      R.value (finiteDensityMaximallyMixedState hn) := by
  exact finiteHermitianRealLinearReadout_eq_on_density
    R hn (finiteDensityMaximallyMixedState hn)

/-- The real-linear extension is additive. -/
theorem finiteHermitianRealLinearReadout_add
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (H K : FiniteHermitianRealTraceMatrix ι) :
    finiteHermitianRealLinearReadout R hn
        (finiteHermitianRealTraceAdd H K) =
      finiteHermitianRealLinearReadout R hn H +
        finiteHermitianRealLinearReadout R hn K := by
  let τ := finiteDensityMaximallyMixedState hn
  let A := finiteHermitianRealTraceNormalize hn H
  let B := finiteHermitianRealTraceNormalize hn K
  let D := finiteHermitianRealTraceNormalize hn
    (finiteHermitianRealTraceAdd H K)
  let M : FiniteTraceOneHermitianMatrix ι :=
    ⟨((1 / 2 : ℝ) : ℂ) • A.1 + (((1 - 1 / 2 : ℝ)) : ℂ) • B.1,
      (by
        apply Matrix.IsHermitian.ext
        intro i j
        simp only [Matrix.add_apply, Matrix.smul_apply,
          starRingEnd_apply, star_add, star_mul, star_smul,
          Complex.conj_ofReal, A.2.1.apply, B.2.1.apply]
        simp only [Complex.star_def, Complex.conj_ofReal]),
      (by
        simp only [Matrix.trace_add, Matrix.trace_smul, A.2.2, B.2.2,
          smul_eq_mul]
        push_cast
        ring)⟩
  have hM := finiteDensityAffineExtendedReadout_affine_real
    R hn A B (1 / 2)
  have hM' :
      finiteDensityAffineExtendedReadout R hn M =
        (1 / 2 : ℝ) * finiteDensityAffineExtendedReadout R hn A +
          (1 - 1 / 2 : ℝ) * finiteDensityAffineExtendedReadout R hn B := by
    simpa only [M] using hM
  have hD : D =
      ⟨((2 : ℝ) : ℂ) • M.1 +
          ((1 - 2 : ℝ) : ℂ) • τ.matrix,
        (by
          apply Matrix.IsHermitian.ext
          intro i j
          simp only [Matrix.add_apply, Matrix.smul_apply,
            starRingEnd_apply, star_add, star_mul, star_smul,
            Complex.conj_ofReal, M.2.1.apply,
            τ.positive.isHermitian.apply]
          simp only [Complex.star_def, Complex.conj_ofReal]),
        (by
          simp only [Matrix.trace_add, Matrix.trace_smul,
            M.2.2, τ.trace_one, smul_eq_mul]
          push_cast
          norm_num)⟩ := by
    apply Subtype.ext
    ext i j
    simp only [D, M, A, B, τ, finiteHermitianRealTraceNormalize,
      finiteHermitianRealTraceAdd, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hDA := finiteDensityAffineExtendedReadout_affine_real
    R hn M
      ⟨τ.matrix, τ.positive.isHermitian, τ.trace_one⟩ 2
  have hτ := finiteDensityAffineExtendedReadout_eq_on_density
    R hn τ
  have hDvalue :
      finiteDensityAffineExtendedReadout R hn D =
        finiteDensityAffineExtendedReadout R hn A +
          finiteDensityAffineExtendedReadout R hn B -
            R.value τ := by
    rw [← hD] at hDA
    rw [hτ] at hDA
    rw [hM'] at hDA
    ring_nf at hDA ⊢
    exact hDA
  rw [finiteHermitianRealLinearReadout, hDvalue]
  rw [finiteHermitianRealLinearReadout,
    finiteHermitianRealLinearReadout]
  simp only [finiteHermitianRealTraceAdd]
  ring

/-- The real-linear extension preserves multiplication by every
real scalar. -/
theorem finiteHermitianRealLinearReadout_smul
    (R : FiniteDensityDomainAffineReadout ι)
    (hn : 0 < (Fintype.card ι : ℝ))
    (r : ℝ) (H : FiniteHermitianRealTraceMatrix ι) :
    finiteHermitianRealLinearReadout R hn
        (finiteHermitianRealTraceSMul r H) =
      r * finiteHermitianRealLinearReadout R hn H := by
  let τ := finiteDensityMaximallyMixedState hn
  let A := finiteHermitianRealTraceNormalize hn H
  let B := finiteHermitianRealTraceNormalize hn
    (finiteHermitianRealTraceSMul r H)
  have hB : B =
      ⟨(r : ℂ) • A.1 + ((1 - r : ℝ) : ℂ) • τ.matrix,
        (by
          apply Matrix.IsHermitian.ext
          intro i j
          simp only [Matrix.add_apply, Matrix.smul_apply,
            starRingEnd_apply, star_add, star_mul, star_smul,
            Complex.conj_ofReal, A.2.1.apply,
            τ.positive.isHermitian.apply]
          simp only [Complex.star_def, Complex.conj_ofReal]),
        (by
          simp only [Matrix.trace_add, Matrix.trace_smul,
            A.2.2, τ.trace_one, smul_eq_mul]
          push_cast
          ring)⟩ := by
    apply Subtype.ext
    ext i j
    simp only [B, A, τ, finiteHermitianRealTraceNormalize,
      finiteHermitianRealTraceSMul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hτ := finiteDensityAffineExtendedReadout_eq_on_density
    R hn τ
  have hAffine := finiteDensityAffineExtendedReadout_affine_real
    R hn A
      ⟨τ.matrix, τ.positive.isHermitian, τ.trace_one⟩ r
  rw [← hB] at hAffine
  rw [hτ] at hAffine
  rw [finiteHermitianRealLinearReadout,
    finiteHermitianRealLinearReadout]
  change
    finiteDensityAffineExtendedReadout R hn B -
        (1 - r * H.traceReal) * R.value τ =
      r * (finiteDensityAffineExtendedReadout R hn A -
        (1 - H.traceReal) * R.value τ)
  rw [hAffine]
  ring

end

end CRPCRD
