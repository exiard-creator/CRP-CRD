import Mathlib

/-!
# Finite noncommutative CHSH operator identity

The algebraic operator identity in Theorem 16.7 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

For two pairs of involutions whose cross-party operators commute,
the square of the CHSH expression is four times the identity minus
the product of the two commutators. This is stated in an abstract
unital ring, so it applies to concrete finite operator algebras once
the tensor-factor commutation hypotheses are supplied.

The operator-norm estimate yielding 2√2 for arbitrary observables
is not proved here.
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
  simp only [finiteCHSHOperator, finiteOperatorCommutator,
    mul_add, add_mul, mul_sub, sub_mul]
  noncomm_ring [hA₀, hA₁, hB₀, hB₁,
    hA₀B₀, hA₀B₁, hA₁B₀, hA₁B₁,
    hA₀B₀.symm, hA₀B₁.symm, hA₁B₀.symm, hA₁B₁.symm]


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
