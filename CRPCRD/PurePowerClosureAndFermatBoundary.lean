import Mathlib

/-!
# Continuous pure-power closure and the Fermat boundary

This file formalizes Sections 18 and 19 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The continuous closure is defined for nonnegative real inputs and a
strictly positive real exponent. The Fermat statement is represented
as an arithmetic proposition over integers. Its separation from
spatial dimension is made explicit by a two-field model: the
arithmetic proposition and a natural-number spatial dimension are
independent data.

No implication from the arithmetic statement to a dimension bound
is introduced. In particular, this file does not derive a spatial
dimension from the pure-power identities or from Fermat's Last Theorem.
-/

namespace CRPCRD

/-- Definition 18.1: continuous pure-power closure for nonnegative
real inputs and a strictly positive real exponent. -/
noncomputable def continuousPurePowerClosure (x y n : ℝ) : ℝ :=
  (x ^ n + y ^ n) ^ n⁻¹

/-- Proposition 18.2: raising the continuous pure-power closure to
the exponent recovers the sum of the two pure powers. -/
set_option maxHeartbeats 0 in
theorem continuousPurePowerClosure_eq_add_rpow
    (x y n : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) :
    continuousPurePowerClosure x y n ^ n = x ^ n + y ^ n := by
  unfold continuousPurePowerClosure
  exact Real.rpow_inv_rpow
    (add_nonneg (Real.rpow_nonneg hx n) (Real.rpow_nonneg hy n))
    (ne_of_gt hn)

/-- Proposition 18.4: inserting a zero second input leaves the
pure-power sum unchanged. -/
theorem purePowerZeroInsertion
    (x n : ℝ) (hx : 0 ≤ x) (hn : 0 < n) :
    x ^ n + (0 : ℝ) ^ n = x ^ n := by
  rw [Real.zero_rpow (ne_of_gt hn), add_zero]

/-- The continuous pure-power closure with zero second input is
exactly the first input. This records the degeneracy of the
two-input relation, not a nondegenerate composition law. -/
set_option maxHeartbeats 0 in
theorem continuousPurePowerClosure_second_zero
    (x n : ℝ) (hx : 0 ≤ x) (hn : 0 < n) :
    continuousPurePowerClosure x 0 n = x := by
  unfold continuousPurePowerClosure
  rw [Real.zero_rpow (ne_of_gt hn), add_zero]
  exact Real.rpow_inv_rpow hx (ne_of_gt hn)

/-- Symmetric zero-input form of the continuous closure. -/
set_option maxHeartbeats 0 in
theorem continuousPurePowerClosure_first_zero
    (y n : ℝ) (hy : 0 ≤ y) (hn : 0 < n) :
    continuousPurePowerClosure 0 y n = y := by
  unfold continuousPurePowerClosure
  rw [Real.zero_rpow (ne_of_gt hn), zero_add]
  exact Real.rpow_inv_rpow hy (ne_of_gt hn)

/-- The integer pure-power equation compared in Section 19. -/
def fermatIntegerEquation (n : ℕ) (x y z : ℤ) : Prop :=
  x ^ n + y ^ n = z ^ n

/-- Existence of a nonzero integer solution at exponent n. -/
def fermatNonzeroIntegerSolutionExists (n : ℕ) : Prop :=
  ∃ x y z : ℤ,
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ fermatIntegerEquation n x y z

/-- The arithmetic statement of Fermat's Last Theorem, stated for
nonzero integer triples and integer exponents greater than two.
This is a proposition used as a premise below; its number-theoretic
proof is not attempted in this file. -/
def fermatLastTheoremStatement : Prop :=
  ∀ n : ℕ, 2 < n → ¬ fermatNonzeroIntegerSolutionExists n

/-- The familiar nonzero integer solution at exponent two. -/
theorem fermatEquation_three_four_five :
    fermatIntegerEquation 2 3 4 5 := by
  norm_num [fermatIntegerEquation]

/-- A model that stores the Fermat arithmetic statement and a spatial
dimension as independent fields. -/
structure FermatDimensionModel where
  arithmetic : fermatLastTheoremStatement
  spatialDimension : ℕ

/-- The Fermat arithmetic statement can coexist with any chosen
natural-number spatial dimension; the arithmetic field imposes no
condition on the dimension field. -/
theorem fermat_statement_has_no_dimension_parameter
    (hFermat : fermatLastTheoremStatement) (d : ℕ) :
    Nonempty FermatDimensionModel :=
  ⟨⟨hFermat, d⟩⟩

/-- Proposition 19.2: Fermat's arithmetic statement alone yields no
finite upper bound on spatial dimension. For every proposed bound,
there is a model with the same arithmetic statement and a larger
spatial dimension. This is a logical independence result; it does
not prove Fermat's Last Theorem or identify physical dimension. -/
theorem fermat_alone_no_spatial_dimension_upper_bound
    (hFermat : fermatLastTheoremStatement) (bound : ℕ) :
    ∃ M : FermatDimensionModel,
      M.arithmetic = hFermat ∧ bound < M.spatialDimension := by
  refine ⟨⟨hFermat, bound + 1⟩, rfl, ?_⟩
  change bound < bound + 1
  exact Nat.lt_succ_self bound

end CRPCRD
