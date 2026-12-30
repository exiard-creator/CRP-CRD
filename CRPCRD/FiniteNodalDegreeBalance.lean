import Mathlib
import CRPCRD.FiniteNodalCreation

/-!
# Signed balance and branch-speed identities for nodal pair creation

This module extends the explicit normal form in Proposition 22.16 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

It records exact cancellation of the two transverse Jacobians and the
reciprocal square-root scale obtained from the branch constraint.
These are identities for the displayed branches, not a general
existence theorem for moving nodal lines or global degree conservation.
-/

namespace CRPCRD.SpatialClosure

noncomputable section

/-- Algebraic positive-branch speed scale for x(t) = √t. -/
def quadraticNodePositiveBranchSpeed (t : ℝ) : ℝ :=
  1 / (2 * Real.sqrt t)

/-- Algebraic negative-branch speed scale for x(t) = -√t. -/
def quadraticNodeNegativeBranchSpeed (t : ℝ) : ℝ :=
  -(1 / (2 * Real.sqrt t))

/-- The positive branch speed solves 2 x ẋ = 1 at x = √t. -/
theorem quadraticNode_positive_branch_speed_constraint
    (t : ℝ) (ht : 0 < t) :
    2 * Real.sqrt t * quadraticNodePositiveBranchSpeed t = 1 := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  dsimp [quadraticNodePositiveBranchSpeed]
  field_simp
  <;> ring

/-- The negative branch speed solves 2 x ẋ = 1 at x = -√t. -/
theorem quadraticNode_negative_branch_speed_constraint
    (t : ℝ) (ht : 0 < t) :
    2 * (-Real.sqrt t) * quadraticNodeNegativeBranchSpeed t = 1 := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  dsimp [quadraticNodeNegativeBranchSpeed]
  field_simp
  <;> ring

/-- On each regular branch, the signed transverse Jacobian times
the corresponding signed branch speed is exactly one. Thus the
orientation reversal of the negative branch is compensated by its
opposite velocity, giving the same unit local branch flux on both
sides of the creation event.

**Assumptions:** a positive control parameter in the finite
quadratic-node normal form. -/
theorem quadraticNode_branch_jacobian_speed_product
    (t : ℝ) (ht : 0 < t) :
    quadraticNodeJacobian (Real.sqrt t) *
        quadraticNodePositiveBranchSpeed t = 1 ∧
      quadraticNodeJacobian (-Real.sqrt t) *
        quadraticNodeNegativeBranchSpeed t = 1 := by
  constructor
  · simpa [quadraticNodeJacobian] using
      quadraticNode_positive_branch_speed_constraint t ht
  · simpa [quadraticNodeJacobian] using
      quadraticNode_negative_branch_speed_constraint t ht

/-- Both regular branches have the same speed magnitude. -/
theorem quadraticNode_branch_speed_abs_equal
    (t : ℝ) (ht : 0 < t) :
    |quadraticNodePositiveBranchSpeed t| =
      |quadraticNodeNegativeBranchSpeed t| := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hp : 0 < quadraticNodePositiveBranchSpeed t := by
    dsimp [quadraticNodePositiveBranchSpeed]
    positivity
  have hn : quadraticNodeNegativeBranchSpeed t < 0 := by
    dsimp [quadraticNodeNegativeBranchSpeed]
    exact neg_lt_zero.mpr (by positivity)
  rw [abs_of_pos hp, abs_of_neg hn]
  simp [quadraticNodePositiveBranchSpeed,
    quadraticNodeNegativeBranchSpeed]

/-- The signed transverse Jacobian contributions of the two
regular branches cancel exactly. -/
theorem quadraticNode_pair_signed_jacobian_balance
    (t : ℝ) :
    quadraticNodeJacobian (Real.sqrt t) +
      quadraticNodeJacobian (-Real.sqrt t) = 0 := by
  exact quadraticNode_pair_jacobian_sum_zero t

/-- The positive branch's speed scale has reciprocal square-root
scaling: multiplying it by √t gives exactly 1/2. -/
theorem quadraticNode_positive_speed_times_sqrt
    (t : ℝ) (ht : 0 < t) :
    Real.sqrt t * quadraticNodePositiveBranchSpeed t = 1 / 2 := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  dsimp [quadraticNodePositiveBranchSpeed]
  field_simp
  <;> ring

/-- The negative branch has the opposite signed speed scale. -/
theorem quadraticNode_negative_speed_eq_neg_positive
    (t : ℝ) :
    quadraticNodeNegativeBranchSpeed t =
      -quadraticNodePositiveBranchSpeed t := by
  rfl

/-- The positive and negative branch secant slopes cancel for any
two distinct positive parameter values. -/
theorem quadraticNode_branch_secant_sum_zero
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    (Real.sqrt t - Real.sqrt s) / (t - s) +
      ((-Real.sqrt t) - (-Real.sqrt s)) / (t - s) = 0 := by
  rw [quadraticNode_positive_branch_secant hs ht hst,
    quadraticNode_negative_branch_secant hs ht hst]
  ring

/-- The finite secant response of either square-root branch speed
is an exact negative reciprocal cubic-scale expression. It quantifies
the decrease of the branch speed across any two distinct positive
control parameters, without taking a derivative.

**Assumptions:** distinct positive parameters in the finite
quadratic-node normal form. -/
theorem quadraticNode_branch_speed_secant_response
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    (quadraticNodePositiveBranchSpeed t -
      quadraticNodePositiveBranchSpeed s) / (t - s) =
        -(1 / (2 * Real.sqrt s * Real.sqrt t *
          (Real.sqrt t + Real.sqrt s))) := by
  have hs0 : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  have ht0 : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  calc
    (quadraticNodePositiveBranchSpeed t -
      quadraticNodePositiveBranchSpeed s) / (t - s) =
        -((1 / (2 * Real.sqrt s * Real.sqrt t)) *
          ((Real.sqrt t - Real.sqrt s) / (t - s))) := by
      simp only [quadraticNodePositiveBranchSpeed]
      field_simp [hs0, ht0, hts]
      <;> ring
    _ = -(1 / (2 * Real.sqrt s * Real.sqrt t *
          (Real.sqrt t + Real.sqrt s))) := by
      rw [quadraticNode_positive_branch_secant hs ht hst]
      field_simp [hs0, ht0,
        ne_of_gt (add_pos (Real.sqrt_pos.2 ht) (Real.sqrt_pos.2 hs))]

end

end CRPCRD.SpatialClosure
