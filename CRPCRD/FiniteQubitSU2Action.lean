import Mathlib

/-!
# The diagonal SU(2) action on two qubits

Source correspondence: Proposition 16.5 of Section 16 in
*Complementary Relational Dynamics and Three-Dimensional Closure*.

This module defines the simultaneous two-qubit action U ⊗ U for
U ∈ SU(2). It proves the Kronecker mixed-product identity, the
representation law, and invariance of the computational vector
|01⟩ − |10⟩ using det(U)=1. It also defines the normalized singlet,
proves its unit squared-coordinate norm, and proves its invariance.

Scope limitation: Proposition 16.5 also states uniqueness, up to
overall phase, among normalized vectors invariant under every
U ∈ SU(2). That uniqueness statement and the derivation from the
infinitesimal generators remain open. The module does not claim
that the CRP alone selects the tensor-product Hilbert space or the
SU(2) representation; the paper explicitly treats these as model
premises.

UNVERIFIED: these additions have not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

/-- The concrete group SU(2), as unitary complex 2×2 matrices
with determinant one. Group operations are inherited from Mathlib. -/
abbrev FiniteQubitSU2 :=
  Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The two-qubit computational state space, indexed by the two
individual qubit basis coordinates. -/
abbrev FiniteTwoQubitTensorState :=
  (Fin 2 × Fin 2) → ℂ

/-- The simultaneous, diagonal action of one SU(2) matrix on both
qubit factors, represented by the Kronecker product U ⊗ U. -/
noncomputable def finiteTwoQubitDiagonalSU2Action (U : FiniteQubitSU2)
    (ψ : FiniteTwoQubitTensorState) : FiniteTwoQubitTensorState :=
  (Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)).mulVec ψ

/-- The identity element of SU(2) acts as the identity on the
two-qubit computational tensor space. -/
theorem finiteTwoQubitDiagonalSU2Action_one
    (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action (1 : FiniteQubitSU2) ψ = ψ := by
  classical
  funext x
  rcases x with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The mixed-product identity for the diagonal Kronecker action:
(UV) ⊗ (UV) = (U ⊗ U)(V ⊗ V). -/
theorem finiteTwoQubitDiagonalSU2Action_kronecker_mul
    (U V : FiniteQubitSU2) :
    Matrix.kronecker
        ((U * V : FiniteQubitSU2) : Matrix (Fin 2) (Fin 2) ℂ)
        ((U * V : FiniteQubitSU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
        (U : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.kronecker (V : Matrix (Fin 2) (Fin 2) ℂ)
        (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  change Matrix.kronecker
      ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        (V : Matrix (Fin 2) (Fin 2) ℂ))
      ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)) = _
  exact Matrix.mul_kronecker_mul
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ)

/-- Multiplication in SU(2) acts by composition:
the action of U * V is U acting after V. -/
theorem finiteTwoQubitDiagonalSU2Action_mul
    (U V : FiniteQubitSU2) (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action (U * V) ψ =
      finiteTwoQubitDiagonalSU2Action U
        (finiteTwoQubitDiagonalSU2Action V ψ) := by
  simp only [finiteTwoQubitDiagonalSU2Action]
  rw [finiteTwoQubitDiagonalSU2Action_kronecker_mul]
  exact (Matrix.mulVec_mulVec ψ
    (Matrix.kronecker (U : Matrix (Fin 2) (Fin 2) ℂ)
      (U : Matrix (Fin 2) (Fin 2) ℂ))
    (Matrix.kronecker (V : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2) (Fin 2) ℂ))).symm

/-- The unnormalized computational two-qubit singlet
|01⟩ − |10⟩ in pair-indexed tensor coordinates. -/
def finiteTwoQubitSU2Singlet : FiniteTwoQubitTensorState :=
  fun x => if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

/-- Coordinate formula for the diagonal action on the singlet.
The antisymmetric two-index expression is the 2×2 determinant. -/
theorem finiteTwoQubitDiagonalSU2Action_singlet_apply
    (U : FiniteQubitSU2) (i j : Fin 2) :
    finiteTwoQubitDiagonalSU2Action U finiteTwoQubitSU2Singlet (i, j) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) i 0 *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j 1 -
        (U : Matrix (Fin 2) (Fin 2) ℂ) i 1 *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j 0 := by
  classical
  simp only [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp [finiteTwoQubitSU2Singlet, Fin.sum_univ_succ] <;> ring

/-- Every SU(2) element fixes the two-qubit singlet. The proof uses
det(U)=1, which is the special-unitary condition. -/
theorem finiteTwoQubitDiagonalSU2Action_singlet
    (U : FiniteQubitSU2) :
    finiteTwoQubitDiagonalSU2Action U finiteTwoQubitSU2Singlet =
      finiteTwoQubitSU2Singlet := by
  have hdet :
      (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have hdet' := hdet
  rw [Matrix.det_fin_two] at hdet'
  funext x
  rcases x with ⟨i, j⟩
  rw [finiteTwoQubitDiagonalSU2Action_singlet_apply]
  fin_cases i <;> fin_cases j
  · simp [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff]
    ring
  · simpa [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff] using hdet'
  · simp [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff]
    linear_combination -hdet'
  · simp [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff]
    ring

end CRPCRD


namespace CRPCRD

/-! ## Normalized singlet state (Proposition 16.5)

The preceding invariance theorem was stated for the unnormalized
computational vector. The following finite-coordinate definition
packages the normalized vector appearing in the paper and records
both its unit norm and its diagonal SU(2) invariance. The uniqueness
of the invariant ray is a separate statement and is not claimed here.
-/

/-- The normalized two-qubit computational singlet. -/
noncomputable def finiteTwoQubitNormalizedSU2Singlet :
    FiniteTwoQubitTensorState :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • finiteTwoQubitSU2Singlet

/-- The normalized singlet has total squared coordinate norm one. -/
theorem finiteTwoQubitNormalizedSU2Singlet_normSq :
    (∑ x : Fin 2 × Fin 2,
      Complex.normSq (finiteTwoQubitNormalizedSU2Singlet x)) = 1 := by
  classical
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsquare : Real.sqrt 2 ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  simp only [finiteTwoQubitNormalizedSU2Singlet,
    smul_eq_mul, finiteTwoQubitSU2Singlet]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ]
  simp [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff,
    Complex.normSq_mul, Complex.normSq_ofReal]
  norm_num

/-- The normalized singlet is invariant under the diagonal SU(2)
action on the two finite qubit factors. -/
theorem finiteTwoQubitDiagonalSU2Action_normalizedSinglet
    (U : FiniteQubitSU2) :
    finiteTwoQubitDiagonalSU2Action U
        finiteTwoQubitNormalizedSU2Singlet =
      finiteTwoQubitNormalizedSU2Singlet := by
  change
    (Matrix.kronecker
      (U : Matrix (Fin 2) (Fin 2) ℂ)
      (U : Matrix (Fin 2) (Fin 2) ℂ)).mulVec
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • finiteTwoQubitSU2Singlet) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • finiteTwoQubitSU2Singlet
  rw [Matrix.mulVec_smul]
  exact congrArg
    (fun ψ : FiniteTwoQubitTensorState =>
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • ψ)
    (finiteTwoQubitDiagonalSU2Action_singlet U)


/-- The antisymmetric two-qubit singlet is orthogonal, in the
finite coordinate inner product, to every swap-symmetric vector.
This is a finite algebraic component of the uniqueness analysis;
it does not by itself prove uniqueness of the SU(2)-invariant ray. -/
theorem finiteTwoQubitSU2Singlet_orthogonal_of_swap_symmetric
    (ψ : FiniteTwoQubitTensorState)
    (hsymm : ∀ i j : Fin 2, ψ (i, j) = ψ (j, i)) :
    (∑ x : Fin 2 × Fin 2,
      star (finiteTwoQubitSU2Singlet x) * ψ x) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [finiteTwoQubitSU2Singlet, Fin.sum_univ_succ, hsymm]

/-- Every two-qubit tensor has a unique decomposition into a
swap-symmetric component and a scalar multiple of the antisymmetric
SU(2) singlet. This is the direct-sum decomposition of the
four-dimensional tensor space into its three-dimensional symmetric
sector and one-dimensional antisymmetric sector.

**Assumptions:** an arbitrary complex-valued function on the four
computational basis states; no invariance, normalization, or
non-vanishing assumption is required. -/
theorem finiteTwoQubitTensorState_symmetric_singlet_decomposition_unique
    (ψ : FiniteTwoQubitTensorState) :
    ∃! p : FiniteTwoQubitTensorState × ℂ,
      (∀ i j : Fin 2, p.1 (i, j) = p.1 (j, i)) ∧
        ψ = p.1 + p.2 • finiteTwoQubitSU2Singlet := by
  classical
  let s : FiniteTwoQubitTensorState :=
    fun x => (ψ x + ψ (x.2, x.1)) / 2
  let c : ℂ := (ψ (0, 1) - ψ (1, 0)) / 2
  have hsymmetric : ∀ i j : Fin 2, s (i, j) = s (j, i) := by
    intro i j
    simp [s, add_comm]
  have hdecomp : ψ = s + c • finiteTwoQubitSU2Singlet := by
    funext x
    rcases x with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s, c, finiteTwoQubitSU2Singlet, Prod.ext_iff] <;> ring
  refine ⟨(s, c), ⟨hsymmetric, hdecomp⟩, ?_⟩
  intro q hq
  rcases q with ⟨t, d⟩
  rcases hq with ⟨ht, hqdecomp⟩
  have hd : d = c := by
    have h01 := congrFun hqdecomp (0, 1)
    have h10 := congrFun hqdecomp (1, 0)
    have hsym := ht 0 1
    change t (0, 1) = t (1, 0) at hsym
    simp [finiteTwoQubitSU2Singlet] at h01 h10
    dsimp [c]
    linear_combination (-h01 + h10 - hsym) / 2
  have ht_eq : t = s := by
    funext x
    have hq := congrFun hqdecomp x
    have hs := congrFun hdecomp x
    rw [hd] at hq
    apply add_right_cancel
    calc
      t x + c • finiteTwoQubitSU2Singlet x = ψ x := hq.symm
      _ = s x + c • finiteTwoQubitSU2Singlet x := hs
  apply Prod.ext
  · exact ht_eq
  · exact hd


/-- The diagonal two-qubit action preserves the swap-symmetric sector.
This holds for every SU(2) element and every symmetric tensor; it is
the complementary invariant-sector statement to singlet invariance.

**Assumptions:** an arbitrary element of the finite matrix group SU(2)
and an arbitrary complex two-qubit tensor symmetric under factor swap.
No normalization or non-vanishing condition is required. -/
theorem finiteTwoQubitDiagonalSU2Action_preserves_swap_symmetric
    (U : FiniteQubitSU2) (ψ : FiniteTwoQubitTensorState)
    (hsymm : ∀ a b : Fin 2, ψ (a, b) = ψ (b, a)) :
    ∀ i j : Fin 2,
      finiteTwoQubitDiagonalSU2Action U ψ (i, j) =
        finiteTwoQubitDiagonalSU2Action U ψ (j, i) := by
  classical
  intro i j
  simp only [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ a : Fin 2, ∑ b : Fin 2,
        (U : Matrix (Fin 2) (Fin 2) ℂ) j a *
          (U : Matrix (Fin 2) (Fin 2) ℂ) i b * ψ (a, b)) =
      (∑ a : Fin 2, ∑ b : Fin 2,
        (U : Matrix (Fin 2) (Fin 2) ℂ) i a *
          (U : Matrix (Fin 2) (Fin 2) ℂ) j b * ψ (a, b)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hsymm b a]
    ring
  exact hsum.symm


/-- The simultaneous two-qubit SU(2) action commutes with exchange
of the two tensor factors. This operator identity holds for every
two-qubit tensor, without a symmetry, normalization, or nonzero
assumption.

**Assumptions:** an arbitrary element of the finite matrix group SU(2)
and an arbitrary complex-valued tensor on the two computational
factors. -/
theorem finiteTwoQubitDiagonalSU2Action_swap_commutes
    (U : FiniteQubitSU2) (ψ : FiniteTwoQubitTensorState) :
    finiteTwoQubitDiagonalSU2Action U
        (fun x => ψ (x.2, x.1)) =
      (fun x => finiteTwoQubitDiagonalSU2Action U ψ (x.2, x.1)) := by
  classical
  funext x
  rcases x with ⟨i, j⟩
  simp only [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.kronecker, Matrix.kroneckerMap, Matrix.of_apply]
  ring


/-- Pythagorean norm decomposition for the finite two-qubit
symmetric/antisymmetric splitting. The squared norm of an arbitrary
tensor is the squared norm of its swap-symmetric component plus the
squared norm of its singlet component.

**Assumptions:** an arbitrary complex-valued function on the four
computational basis states; no symmetry, normalization, or
non-vanishing assumption is imposed. -/
theorem finiteTwoQubitTensorState_symmetric_singlet_pythagorean
    (ψ : FiniteTwoQubitTensorState) :
    (∑ x : Fin 2 × Fin 2, Complex.normSq (ψ x)) =
      (∑ x : Fin 2 × Fin 2,
        Complex.normSq ((ψ x + ψ (x.2, x.1)) / 2)) +
        2 * Complex.normSq ((ψ (0, 1) - ψ (1, 0)) / 2) := by
  classical
  rw [Fintype.sum_prod_type]
  simp [Complex.normSq, Fin.sum_univ_succ]
  <;> ring

end CRPCRD
