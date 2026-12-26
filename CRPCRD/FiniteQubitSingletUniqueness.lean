import CRPCRD.FiniteQubitSU2Action

/-!
# Uniqueness of the invariant two-qubit singlet (Proposition 16.5)

The theorem below keeps the normalization and invariance-under-every-SU(2)
conditions explicit. The proof uses two concrete elements of SU(2):
a quarter-turn about the third axis removes the 00 and 11 coordinates,
and a half-turn about the first axis gives the antisymmetric relation
between the 01 and 10 coordinates. Normalization fixes the modulus of
the remaining coefficient.

UNVERIFIED: this file has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

private def singletZQuarterTurnMatrix :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then (if j = 0 then Complex.I else 0)
    else if j = 1 then -Complex.I else 0

private def singletXHalfTurnMatrix :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then (if j = 1 then 1 else 0)
    else if j = 0 then -1 else 0

private theorem singletZQuarterTurnMatrix_mem :
    singletZQuarterTurnMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singletZQuarterTurnMatrix, Matrix.conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_succ]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singletZQuarterTurnMatrix, Matrix.conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    simp [singletZQuarterTurnMatrix]

private theorem singletXHalfTurnMatrix_mem :
    singletXHalfTurnMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singletXHalfTurnMatrix, Matrix.conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_succ]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singletXHalfTurnMatrix, Matrix.conjTranspose,
          Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.det_fin_two]
    simp [singletXHalfTurnMatrix]

private noncomputable def singletZQuarterTurn : FiniteQubitSU2 :=
  ⟨singletZQuarterTurnMatrix, singletZQuarterTurnMatrix_mem⟩

private noncomputable def singletXHalfTurn : FiniteQubitSU2 :=
  ⟨singletXHalfTurnMatrix, singletXHalfTurnMatrix_mem⟩

private theorem finiteTwoQubitDiagonalSU2Action_apply
    (U : FiniteQubitSU2) (ψ : FiniteTwoQubitTensorState)
    (i j : Fin 2) :
    finiteTwoQubitDiagonalSU2Action U ψ (i, j) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (U : Matrix (Fin 2) (Fin 2) ℂ) i a *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j b * ψ (a, b) := by
  classical
  simp [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

/-- A normalized vector fixed by every simultaneous SU(2) action is
a phase multiple of the normalized singlet. The assumptions are stated
directly here: unit squared-coordinate norm and invariance for every
element of SU(2). -/
theorem finiteTwoQubitSU2_invariant_normalized_unique
    (ψ : FiniteTwoQubitTensorState)
    (hNorm : ∑ x : Fin 2 × Fin 2, Complex.normSq (ψ x) = 1)
    (hInv : ∀ U : FiniteQubitSU2,
      finiteTwoQubitDiagonalSU2Action U ψ = ψ) :
    ∃ phase : ℂ,
      Complex.normSq phase = 1 ∧
      ψ = phase • finiteTwoQubitNormalizedSU2Singlet := by
  classical
  have hz := hInv singletZQuarterTurn
  have hx := hInv singletXHalfTurn
  have h00 : ψ (0, 0) = 0 := by
    have h := congrFun hz (0, 0)
    rw [finiteTwoQubitDiagonalSU2Action_apply] at h
    simp [singletZQuarterTurn, singletZQuarterTurnMatrix,
      Fin.sum_univ_succ] at h
    have hcoord : (0 : Fin 2 × Fin 2) = (0, 0) := rfl
    rw [hcoord] at h
    have h' : (4 : ℂ) * ψ (0, 0) = 0 := by
      linear_combination -2 * h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have h11 : ψ (1, 1) = 0 := by
    have h := congrFun hz (1, 1)
    rw [finiteTwoQubitDiagonalSU2Action_apply] at h
    simp [singletZQuarterTurn, singletZQuarterTurnMatrix,
      Fin.sum_univ_succ] at h
    have hcoord : (1 : Fin 2 × Fin 2) = (1, 1) := rfl
    rw [hcoord] at h
    have h' : (4 : ℂ) * ψ (1, 1) = 0 := by
      linear_combination -2 * h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have h10 : ψ (1, 0) = -ψ (0, 1) := by
    have h := congrFun hx (0, 1)
    rw [finiteTwoQubitDiagonalSU2Action_apply] at h
    simp [singletXHalfTurn, singletXHalfTurnMatrix,
      Fin.sum_univ_succ] at h
    linear_combination -h
  have hzero : (0 : Fin 2 × Fin 2) = (0, 0) := rfl
  have hone : (1 : Fin 2 × Fin 2) = (1, 1) := rfl
  have hNormExpanded :
      Complex.normSq (ψ (0, 0)) +
        Complex.normSq (ψ (0, 1)) +
        (Complex.normSq (ψ (1, 0)) +
          Complex.normSq (ψ (1, 1))) = 1 := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two] using hNorm
  rw [h00, h11] at hNormExpanded
  simp at hNormExpanded
  have hNorm' :
      Complex.normSq (ψ (0, 1)) +
        Complex.normSq (ψ (1, 0)) = 1 := by
    nlinarith [hNormExpanded]
  have hCoeff :
      2 * Complex.normSq (ψ (0, 1)) = 1 := by
    rw [h10, Complex.normSq_neg] at hNorm'
    nlinarith

  let phase : ℂ := (Real.sqrt 2 : ℂ) * ψ (0, 1)
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsquare : Real.sqrt 2 ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hPhase : Complex.normSq phase = 1 := by
    simp [phase, Complex.normSq_mul, Complex.normSq_ofReal,
      hsquare, hCoeff]
  refine ⟨phase, hPhase, ?_⟩
  funext x
  rcases x with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · simpa [finiteTwoQubitNormalizedSU2Singlet,
      finiteTwoQubitSU2Singlet] using h00
  · simp [phase, finiteTwoQubitNormalizedSU2Singlet,
      finiteTwoQubitSU2Singlet, hsqrt]
    field_simp
  · simp [phase, finiteTwoQubitNormalizedSU2Singlet,
      finiteTwoQubitSU2Singlet, h10, hsqrt]
    field_simp
  · simpa [finiteTwoQubitNormalizedSU2Singlet,
      finiteTwoQubitSU2Singlet] using h11


/-- The phase-independent coordinate consequence of Proposition 16.5:
for every normalized vector fixed by the diagonal SU(2) action, its
|01⟩ coefficient has the singlet magnitude and is the common phase
times 1/√2. This is a finite two-qubit statement. -/
theorem finiteTwoQubitSU2_invariant_normalized_01_coefficient
    (ψ : FiniteTwoQubitTensorState)
    (hNorm : ∑ x : Fin 2 × Fin 2, Complex.normSq (ψ x) = 1)
    (hInv : ∀ U : FiniteQubitSU2,
      finiteTwoQubitDiagonalSU2Action U ψ = ψ) :
    ∃ phase : ℂ,
      Complex.normSq phase = 1 ∧
      ψ (0, 1) = phase * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  obtain ⟨phase, hphase, hψ⟩ :=
    finiteTwoQubitSU2_invariant_normalized_unique ψ hNorm hInv
  refine ⟨phase, hphase, ?_⟩
  have hcoord := congrFun hψ (0, 1)
  simpa [finiteTwoQubitNormalizedSU2Singlet,
    finiteTwoQubitSU2Singlet, smul_eq_mul] using hcoord

end CRPCRD
