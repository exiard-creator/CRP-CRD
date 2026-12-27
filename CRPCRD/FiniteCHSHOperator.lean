import Mathlib

/-!
# Finite noncommutative CHSH operator identity

The algebraic operator identity in Theorem 16.7 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The source theorem defines C = A₀ ⊗ (B₀ + B₁) +
A₁ ⊗ (B₀ - B₁) on a tensor-product representation and proves
C² = 4I - [A₀,A₁] ⊗ [B₀,B₁]. This file proves the corresponding
algebraic identity in a single unital ring with the two party
subalgebras represented by commuting elements. That is an algebraic
commuting-representation form of the displayed identity; it does not
construct the tensor-product algebra or its canonical embeddings.

The scalar deterministic identity and local-hidden-variable bound
in (178) are proved in BellCHSH.lean. The C⋆-algebra operator-norm
estimate yielding 2√2 in (181) is proved below for arbitrary
self-adjoint binary observables with commuting cross-party actions.
-/

namespace CRPCRD

variable {R : Type*} [Ring R]

/-- Noncommutative commutator [x,y] = xy − yx. -/
def finiteOperatorCommutator (x y : R) : R :=
  x * y - y * x

/-- The noncommutative CHSH operator expression. -/
def finiteCHSHOperator (A₀ A₁ B₀ B₁ : R) : R :=
  A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)

/--
CHSH square identity for two pairs of binary observables.
The A observables commute with the B observables, while each
observable is an involution.
-/
theorem finiteCHSHOperator_sq
    (A₀ A₁ B₀ B₁ : R)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₀B₀ : A₀ * B₀ = B₀ * A₀)
    (hA₀B₁ : A₀ * B₁ = B₁ * A₀)
    (hA₁B₀ : A₁ * B₀ = B₀ * A₁)
    (hA₁B₁ : A₁ * B₁ = B₁ * A₁) :
    finiteCHSHOperator A₀ A₁ B₀ B₁ *
      finiteCHSHOperator A₀ A₁ B₀ B₁ =
        4 * (1 : R) -
          finiteOperatorCommutator A₀ A₁ *
            finiteOperatorCommutator B₀ B₁ := by
  -- (X*Y)*(U*V) = (X*U)*(Y*V) whenever Y and U commute.
  have key : ∀ X Y U V : R, Y * U = U * Y →
      (X * Y) * (U * V) = (X * U) * (Y * V) := by
    intro X Y U V h
    rw [mul_assoc X Y (U * V), ← mul_assoc Y U V, h,
      mul_assoc U Y V, ← mul_assoc X U (Y * V)]
  have hC : finiteCHSHOperator A₀ A₁ B₀ B₁ =
      A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
    simp only [finiteCHSHOperator]
    noncomm_ring
  rw [hC]
  simp only [finiteOperatorCommutator,
    add_mul, sub_mul, mul_add, mul_sub]
  simp only [key A₀ B₀ A₀ B₀ hA₀B₀.symm, key A₀ B₀ A₀ B₁ hA₀B₀.symm,
    key A₀ B₀ A₁ B₀ hA₁B₀.symm, key A₀ B₀ A₁ B₁ hA₁B₀.symm,
    key A₀ B₁ A₀ B₀ hA₀B₁.symm, key A₀ B₁ A₀ B₁ hA₀B₁.symm,
    key A₀ B₁ A₁ B₀ hA₁B₁.symm, key A₀ B₁ A₁ B₁ hA₁B₁.symm,
    key A₁ B₀ A₀ B₀ hA₀B₀.symm, key A₁ B₀ A₀ B₁ hA₀B₀.symm,
    key A₁ B₀ A₁ B₀ hA₁B₀.symm, key A₁ B₀ A₁ B₁ hA₁B₀.symm,
    key A₁ B₁ A₀ B₀ hA₀B₁.symm, key A₁ B₁ A₀ B₁ hA₀B₁.symm,
    key A₁ B₁ A₁ B₀ hA₁B₁.symm, key A₁ B₁ A₁ B₁ hA₁B₁.symm]
  simp only [hA₀, hA₁, hB₀, hB₁, one_mul, mul_one]
  noncomm_ring
  all_goals norm_num <;> ac_rfl


/--
If either party's two binary observables commute, the CHSH square
collapses to four times the identity. In particular, noncommutativity
on both sides is necessary for a nontrivial commutator correction.
-/
theorem finiteCHSHOperator_sq_of_A_commute
    (A₀ A₁ B₀ B₁ : R)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₀B₀ : A₀ * B₀ = B₀ * A₀)
    (hA₀B₁ : A₀ * B₁ = B₁ * A₀)
    (hA₁B₀ : A₁ * B₀ = B₀ * A₁)
    (hA₁B₁ : A₁ * B₁ = B₁ * A₁)
    (hAcomm : A₀ * A₁ = A₁ * A₀) :
    finiteCHSHOperator A₀ A₁ B₀ B₁ *
      finiteCHSHOperator A₀ A₁ B₀ B₁ = 4 * (1 : R) := by
  rw [finiteCHSHOperator_sq A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀B₀ hA₀B₁ hA₁B₀ hA₁B₁]
  simp [finiteOperatorCommutator, hAcomm]

/-- Symmetric version: commuting B observables also remove the correction. -/
theorem finiteCHSHOperator_sq_of_B_commute
    (A₀ A₁ B₀ B₁ : R)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₀B₀ : A₀ * B₀ = B₀ * A₀)
    (hA₀B₁ : A₀ * B₁ = B₁ * A₀)
    (hA₁B₀ : A₁ * B₀ = B₀ * A₁)
    (hA₁B₁ : A₁ * B₁ = B₁ * A₁)
    (hBcomm : B₀ * B₁ = B₁ * B₀) :
    finiteCHSHOperator A₀ A₁ B₀ B₁ *
      finiteCHSHOperator A₀ A₁ B₀ B₁ = 4 * (1 : R) := by
  rw [finiteCHSHOperator_sq A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀B₀ hA₀B₁ hA₁B₀ hA₁B₁]
  simp [finiteOperatorCommutator, hBcomm]


/-!
## Tsirelson operator-norm bound

The following theorem is stated in a unital complex C⋆-algebra.  It
therefore applies to every finite-dimensional Hilbert-space
representation of the two-party tensor-product observables.  The
cross-party commutation hypotheses are exactly the algebraic
consequence of acting on separate tensor factors; no restriction on
the dimensions or on the choice of binary observables is imposed.
-/

/-- The CHSH operator for arbitrary binary self-adjoint observables
has norm at most 2√2.  The four observables are self-adjoint
involutions, and each A observable commutes with each B observable.
The proof derives the norm-one bounds from self-adjointness and
involutivity, then applies the CHSH square identity and the C⋆-norm
identity. -/
theorem finiteCHSHOperator_norm_le_two_sqrt_two
    {R : Type*} [CStarAlgebra R]
    (A₀ A₁ B₀ B₁ : R)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₀self : IsSelfAdjoint A₀) (hA₁self : IsSelfAdjoint A₁)
    (hB₀self : IsSelfAdjoint B₀) (hB₁self : IsSelfAdjoint B₁)
    (hA₀B₀ : A₀ * B₀ = B₀ * A₀)
    (hA₀B₁ : A₀ * B₁ = B₁ * A₀)
    (hA₁B₀ : A₁ * B₀ = B₀ * A₁)
    (hA₁B₁ : A₁ * B₁ = B₁ * A₁) :
    ‖finiteCHSHOperator A₀ A₁ B₀ B₁‖ ≤ 2 * Real.sqrt 2 := by
  let C := finiteCHSHOperator A₀ A₁ B₀ B₁
  have hnorm_one : ‖(1 : R)‖ ≤ 1 := by
    by_cases h : Nontrivial R
    · rw [norm_one]
    · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
      simp [Subsingleton.elim (1 : R) 0]
  have hnormA₀ : ‖A₀‖ ≤ 1 := by
    have hsquare : ‖A₀‖ ^ 2 = ‖A₀ * A₀‖ := by
      rw [pow_two, ← CStarRing.norm_self_mul_star,
        IsSelfAdjoint.star_eq hA₀self]
    rw [hA₀] at hsquare
    nlinarith [norm_nonneg A₀]
  have hnormA₁ : ‖A₁‖ ≤ 1 := by
    have hsquare : ‖A₁‖ ^ 2 = ‖A₁ * A₁‖ := by
      rw [pow_two, ← CStarRing.norm_self_mul_star,
        IsSelfAdjoint.star_eq hA₁self]
    rw [hA₁] at hsquare
    nlinarith [norm_nonneg A₁]
  have hnormB₀ : ‖B₀‖ ≤ 1 := by
    have hsquare : ‖B₀‖ ^ 2 = ‖B₀ * B₀‖ := by
      rw [pow_two, ← CStarRing.norm_self_mul_star,
        IsSelfAdjoint.star_eq hB₀self]
    rw [hB₀] at hsquare
    nlinarith [norm_nonneg B₀]
  have hnormB₁ : ‖B₁‖ ≤ 1 := by
    have hsquare : ‖B₁‖ ^ 2 = ‖B₁ * B₁‖ := by
      rw [pow_two, ← CStarRing.norm_self_mul_star,
        IsSelfAdjoint.star_eq hB₁self]
    rw [hB₁] at hsquare
    nlinarith [norm_nonneg B₁]
  have hCself : IsSelfAdjoint C := by
    rw [isSelfAdjoint_iff]
    dsimp [C, finiteCHSHOperator]
    simp only [star_add, star_sub, star_mul,
      hA₀self.star_eq, hA₁self.star_eq,
      hB₀self.star_eq, hB₁self.star_eq]
    calc
      (B₀ + B₁) * A₀ + (B₀ - B₁) * A₁ =
          B₀ * A₀ + B₁ * A₀ + (B₀ * A₁ - B₁ * A₁) := by noncomm_ring
      _ = A₀ * B₀ + A₀ * B₁ + (A₁ * B₀ - A₁ * B₁) := by
        rw [hA₀B₀.symm, hA₀B₁.symm, hA₁B₀.symm, hA₁B₁.symm]
      _ = A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁) := by noncomm_ring
  have hcommA :
      ‖finiteOperatorCommutator A₀ A₁‖ ≤ 2 := by
    unfold finiteOperatorCommutator
    calc
      ‖A₀ * A₁ - A₁ * A₀‖ ≤
          ‖A₀ * A₁‖ + ‖A₁ * A₀‖ := norm_sub_le _ _
      _ ≤ ‖A₀‖ * ‖A₁‖ + ‖A₁‖ * ‖A₀‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 + 1 := by
        apply add_le_add
        · calc
            ‖A₀‖ * ‖A₁‖ ≤ 1 * ‖A₁‖ :=
              mul_le_mul_of_nonneg_right hnormA₀ (norm_nonneg _)
            _ ≤ 1 := by nlinarith [norm_nonneg A₁, hnormA₁]
        · calc
            ‖A₁‖ * ‖A₀‖ ≤ 1 * ‖A₀‖ :=
              mul_le_mul_of_nonneg_right hnormA₁ (norm_nonneg _)
            _ ≤ 1 := by nlinarith [norm_nonneg A₀, hnormA₀]
      _ = 2 := by norm_num
  have hcommB :
      ‖finiteOperatorCommutator B₀ B₁‖ ≤ 2 := by
    unfold finiteOperatorCommutator
    calc
      ‖B₀ * B₁ - B₁ * B₀‖ ≤
          ‖B₀ * B₁‖ + ‖B₁ * B₀‖ := norm_sub_le _ _
      _ ≤ ‖B₀‖ * ‖B₁‖ + ‖B₁‖ * ‖B₀‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 + 1 := by
        apply add_le_add
        · calc
            ‖B₀‖ * ‖B₁‖ ≤ 1 * ‖B₁‖ :=
              mul_le_mul_of_nonneg_right hnormB₀ (norm_nonneg _)
            _ ≤ 1 := by nlinarith [norm_nonneg B₁, hnormB₁]
        · calc
            ‖B₁‖ * ‖B₀‖ ≤ 1 * ‖B₀‖ :=
              mul_le_mul_of_nonneg_right hnormB₁ (norm_nonneg _)
            _ ≤ 1 := by nlinarith [norm_nonneg B₀, hnormB₀]
      _ = 2 := by norm_num
  have hcommProduct :
      ‖finiteOperatorCommutator A₀ A₁ *
        finiteOperatorCommutator B₀ B₁‖ ≤ 4 := by
    calc
      ‖finiteOperatorCommutator A₀ A₁ *
          finiteOperatorCommutator B₀ B₁‖ ≤
          ‖finiteOperatorCommutator A₀ A₁‖ *
            ‖finiteOperatorCommutator B₀ B₁‖ := norm_mul_le _ _
      _ ≤ 2 * ‖finiteOperatorCommutator B₀ B₁‖ :=
        mul_le_mul_of_nonneg_right hcommA (norm_nonneg _)
      _ ≤ 2 * 2 :=
        mul_le_mul_of_nonneg_left hcommB (by norm_num)
      _ = 4 := by norm_num
  have hCsquare :
      C * C = 4 * (1 : R) -
        finiteOperatorCommutator A₀ A₁ *
          finiteOperatorCommutator B₀ B₁ := by
    dsimp [C]
    exact finiteCHSHOperator_sq A₀ A₁ B₀ B₁
      hA₀ hA₁ hB₀ hB₁ hA₀B₀ hA₀B₁ hA₁B₀ hA₁B₁
  have hCnormSq : ‖C‖ ^ 2 ≤ 8 := by
    calc
      ‖C‖ ^ 2 = ‖C * C‖ := by
        rw [pow_two, ← CStarRing.norm_self_mul_star,
          IsSelfAdjoint.star_eq hCself]
      _ = ‖4 * (1 : R) -
          finiteOperatorCommutator A₀ A₁ *
            finiteOperatorCommutator B₀ B₁‖ := by rw [hCsquare]
      _ ≤ ‖4 * (1 : R)‖ +
          ‖finiteOperatorCommutator A₀ A₁ *
            finiteOperatorCommutator B₀ B₁‖ := norm_sub_le _ _
      _ ≤ 4 + 4 := by
        have hfour : ‖(4 : R) * (1 : R)‖ ≤ 4 := by
          have h : (4 : R) * (1 : R) = 1 + 1 + 1 + 1 := by norm_num
          rw [h]
          calc
            ‖(1 : R) + 1 + 1 + 1‖ ≤
                ‖(1 : R)‖ + ‖(1 : R)‖ + ‖(1 : R)‖ + ‖(1 : R)‖ := by
              exact (norm_add_le _ _).trans
                (add_le_add_right
                  ((norm_add_le _ _).trans
                    (add_le_add_right (norm_add_le _ _) _)) _)
            _ ≤ 4 := by linarith [hnorm_one]
        exact add_le_add hfour hcommProduct
      _ = 8 := by norm_num
  have hsqrt : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith
  have htarget : 0 ≤ 2 * Real.sqrt 2 := by positivity
  have hCnonneg : 0 ≤ ‖C‖ := norm_nonneg C
  nlinarith [sq_nonneg (‖C‖ - 2 * Real.sqrt 2)]




open scoped ComplexOrder

/-- The Tsirelson bound in an explicit finite matrix representation.
This is the concrete finite-dimensional specialization of the
commuting-representation estimate above: all four observables are
square matrices on the same finite coordinate space, with the
cross-party commutation relations imposed entrywise through matrix
multiplication.

Assumptions: a finite coordinate type; four self-adjoint involutive
complex matrices; and pairwise commutation between the two parties.
No Pauli form, dimension restriction, or state-vector assumption is
needed. -/
theorem finiteMatrixCHSHOperator_norm_le_two_sqrt_two
    {n : ℕ} (A₀ A₁ B₀ B₁ : CStarMatrix (Fin n) (Fin n) ℂ)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₀self : IsSelfAdjoint A₀) (hA₁self : IsSelfAdjoint A₁)
    (hB₀self : IsSelfAdjoint B₀) (hB₁self : IsSelfAdjoint B₁)
    (hA₀B₀ : A₀ * B₀ = B₀ * A₀)
    (hA₀B₁ : A₀ * B₁ = B₁ * A₀)
    (hA₁B₀ : A₁ * B₀ = B₀ * A₁)
    (hA₁B₁ : A₁ * B₁ = B₁ * A₁) :
    ‖finiteCHSHOperator A₀ A₁ B₀ B₁‖ ≤ 2 * Real.sqrt 2 := by
  exact finiteCHSHOperator_norm_le_two_sqrt_two
    A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
    hA₀self hA₁self hB₀self hB₁self
    hA₀B₀ hA₀B₁ hA₁B₀ hA₁B₁

end CRPCRD
