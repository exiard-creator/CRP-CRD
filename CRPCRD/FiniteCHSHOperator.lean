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
in (178), and the operator-norm estimate yielding 2√2 in (181), are
not proved in this module.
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

end CRPCRD
