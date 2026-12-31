import Mathlib

/-!
# Finite algebraic normal form for nodal-line pair creation

A coordinate formalization of Proposition 22.16 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The field is represented by
  ψ_t(x,y,z) = x² - t + i y.
Its zero set is independent of z and is determined by x² = t and y = 0.
The module proves absence of nodes for negative t, one singular line at
t = 0, and two regular branches with opposite transverse Jacobian signs
for positive t. It formalizes the displayed normal form, not the full
topological degree theory or a dynamical creation mechanism.
-/

namespace CRPCRD.SpatialClosure

/-- Real part of the normal-form field x² − t + i y. -/
def quadraticNodeRealPart (t x : ℝ) : ℝ := x ^ 2 - t

/-- Imaginary part of the normal-form field x² − t + i y. -/
def quadraticNodeImagPart (y : ℝ) : ℝ := y

/-- Transverse Jacobian determinant of (x² − t, y). -/
def quadraticNodeJacobian (x : ℝ) : ℝ := 2 * x

/-- A transverse point is a node exactly when both field components vanish. -/
def IsQuadraticNode (t x y : ℝ) : Prop :=
  quadraticNodeRealPart t x = 0 ∧ quadraticNodeImagPart y = 0

/-- The normal-form family has no nodes when t is negative. -/
theorem quadraticNode_absent_of_negative
    (t : ℝ) (ht : t < 0) :
    ¬ ∃ x y : ℝ, IsQuadraticNode t x y := by
  rintro ⟨x, y, hx, hy⟩
  have hroot : x ^ 2 = t := by
    dsimp [IsQuadraticNode, quadraticNodeRealPart] at hx
    linarith
  nlinarith [sq_nonneg x]

/-- At the critical parameter t = 0, the unique transverse node is
the origin, and its transverse Jacobian is singular. -/
theorem quadraticNode_singular_at_zero
    (x y : ℝ) (hnode : IsQuadraticNode 0 x y) :
    x = 0 ∧ y = 0 ∧ quadraticNodeJacobian x = 0 := by
  rcases hnode with ⟨hx, hy⟩
  have hx' : x ^ 2 = 0 := by
    simpa [quadraticNodeRealPart] using hx
  have hxzero : x = 0 := (sq_eq_zero_iff).mp hx'
  refine ⟨hxzero, ?_, ?_⟩
  · simpa [quadraticNodeImagPart] using hy
  · simp [quadraticNodeJacobian, hxzero]

/-- Every positive-parameter node lies on one of the two branches
x = ±√t. -/
theorem quadraticNode_x_eq_pm_sqrt
    {t x : ℝ} (ht : 0 < t)
    (hroot : x ^ 2 = t) :
    x = Real.sqrt t ∨ x = -Real.sqrt t := by
  have hsqrt : (Real.sqrt t) ^ 2 = t :=
    Real.sq_sqrt (le_of_lt ht)
  have hfactor : (x - Real.sqrt t) * (x + Real.sqrt t) = 0 := by
    nlinarith [hroot, hsqrt]
  rcases mul_eq_zero.mp hfactor with h | h
  · left
    linarith
  · right
    linarith

/-- For t > 0, the two normal-form nodal branches are distinct
and both are actual nodes (with arbitrary z-coordinate). -/
theorem quadraticNode_two_branches
    (t : ℝ) (ht : 0 < t) :
    IsQuadraticNode t (Real.sqrt t) 0 ∧
      IsQuadraticNode t (-Real.sqrt t) 0 ∧
      Real.sqrt t ≠ -Real.sqrt t := by
  have hsqrt : (Real.sqrt t) ^ 2 = t :=
    Real.sq_sqrt (le_of_lt ht)
  have hpos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  constructor
  · constructor
    · dsimp [quadraticNodeRealPart]
      nlinarith [hsqrt]
    · rfl
  constructor
  · constructor
    · dsimp [quadraticNodeRealPart]
      nlinarith [hsqrt]
    · rfl
  · linarith

/-- The transverse Jacobian is positive on the positive branch. -/
theorem quadraticNodeJacobian_positive_branch
    (t : ℝ) (ht : 0 < t) :
    0 < quadraticNodeJacobian (Real.sqrt t) := by
  dsimp [quadraticNodeJacobian]
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  linarith

/-- The transverse Jacobian is negative on the negative branch. -/
theorem quadraticNodeJacobian_negative_branch
    (t : ℝ) (ht : 0 < t) :
    quadraticNodeJacobian (-Real.sqrt t) < 0 := by
  dsimp [quadraticNodeJacobian]
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  linarith

/-- The two regular branches have opposite transverse orientation,
as encoded by the signs of their Jacobian determinants. -/
theorem quadraticNode_branches_opposite_orientation
    (t : ℝ) (ht : 0 < t) :
    0 < quadraticNodeJacobian (Real.sqrt t) ∧
      quadraticNodeJacobian (-Real.sqrt t) < 0 :=
  ⟨quadraticNodeJacobian_positive_branch t ht,
    quadraticNodeJacobian_negative_branch t ht⟩


/-- The quadratic normal-form family has a transverse zero
if and only if the parameter is nonnegative. -/
theorem quadraticNode_exists_iff_nonnegative (t : ℝ) :
    (∃ x y : ℝ, IsQuadraticNode t x y) ↔ 0 ≤ t := by
  constructor
  · rintro ⟨x, y, hnode⟩
    rcases hnode with ⟨hx, hy⟩
    have hxroot : x ^ 2 = t := by
      dsimp [quadraticNodeRealPart] at hx
      linarith
    nlinarith [sq_nonneg x]
  · intro ht
    rcases eq_or_lt_of_le ht with hzero | hpositive
    · have ht0 : t = 0 := hzero.symm
      subst t
      refine ⟨0, 0, ?_⟩
      simp [IsQuadraticNode, quadraticNodeRealPart,
        quadraticNodeImagPart]
    · refine ⟨Real.sqrt t, 0, ?_⟩
      constructor
      · dsimp [quadraticNodeRealPart]
        nlinarith [Real.sq_sqrt (le_of_lt hpositive)]
      · rfl


/-- Complete classification of every transverse zero of the
quadratic normal-form family. Before the critical parameter no zero
exists; at the critical parameter the zero is singular; afterwards
the only two zeros are the opposite square-root branches. -/
theorem quadraticNode_complete_classification
    (t x y : ℝ) (hnode : IsQuadraticNode t x y) :
    (t = 0 ∧ x = 0 ∧ y = 0) ∨
      (0 < t ∧
        (x = Real.sqrt t ∨ x = -Real.sqrt t) ∧ y = 0) := by
  rcases hnode with ⟨hx, hy⟩
  have hxroot : x ^ 2 = t := by
    dsimp [quadraticNodeRealPart] at hx
    linarith
  have hyzero : y = 0 := by
    simpa [quadraticNodeImagPart] using hy
  rcases lt_trichotomy t 0 with hneg | heq | hpos
  · have : x ^ 2 < 0 := by linarith
    nlinarith [sq_nonneg x]
  · left
    have hxzero : x = 0 := by
      have hxt : x ^ 2 = 0 := by simpa [heq] using hxroot
      nlinarith [sq_nonneg x]
    exact ⟨heq, hxzero, hyzero⟩
  · right
    exact ⟨hpos, quadraticNode_x_eq_pm_sqrt hpos hxroot, hyzero⟩


/-- The two regular branches created for t > 0 have cancelling
signed transverse Jacobians. This is the local algebraic
orientation-balance identity for the pair. -/
theorem quadraticNode_pair_jacobian_sum_zero
    (t : ℝ) :
    quadraticNodeJacobian (Real.sqrt t) +
      quadraticNodeJacobian (-Real.sqrt t) = 0 := by
  simp [quadraticNodeJacobian]

/-- The two regular branches have equal absolute transverse
Jacobian, while their signed Jacobians are opposite. -/
theorem quadraticNode_pair_jacobian_abs_equal
    (t : ℝ) :
    |quadraticNodeJacobian (Real.sqrt t)| =
      |quadraticNodeJacobian (-Real.sqrt t)| := by
  simp [quadraticNodeJacobian, abs_mul, abs_neg]


/-- A point in the three-dimensional normal-form zero set; the
longitudinal coordinate z is unrestricted. -/
def IsQuadraticNodalLinePoint (t x y z : ℝ) : Prop :=
  IsQuadraticNode t x y

/-- At t = 0 the singular transverse node extends along the complete
z-axis. -/
theorem quadraticNode_critical_line_point (z : ℝ) :
    IsQuadraticNodalLinePoint 0 0 0 z ∧
      quadraticNodeJacobian 0 = 0 := by
  constructor
  · simp [IsQuadraticNodalLinePoint, IsQuadraticNode,
      quadraticNodeRealPart, quadraticNodeImagPart]
  · simp [quadraticNodeJacobian]

/-- For t > 0, both distinct nodal branches extend along every
longitudinal coordinate z. -/
theorem quadraticNode_lines_for_positive_parameter
    (t z : ℝ) (ht : 0 < t) :
    IsQuadraticNodalLinePoint t (Real.sqrt t) 0 z ∧
      IsQuadraticNodalLinePoint t (-Real.sqrt t) 0 z ∧
      Real.sqrt t ≠ -Real.sqrt t := by
  simpa [IsQuadraticNodalLinePoint] using
    quadraticNode_two_branches t ht


/-- Complete three-dimensional classification of the zero set of the
normal-form field: the longitudinal coordinate is unrestricted, and
the transverse coordinates are exactly those in the two-dimensional
classification. -/
theorem quadraticNodalLinePoint_complete_classification
    (t x y z : ℝ) (hnode : IsQuadraticNodalLinePoint t x y z) :
    (t = 0 ∧ x = 0 ∧ y = 0) ∨
      (0 < t ∧
        (x = Real.sqrt t ∨ x = -Real.sqrt t) ∧ y = 0) := by
  change IsQuadraticNode t x y at hnode
  exact quadraticNode_complete_classification t x y hnode

/-- The transverse separation of the two positive-parameter branches. -/
theorem quadraticNode_branch_separation (t : ℝ) :
    Real.sqrt t - (-Real.sqrt t) = 2 * Real.sqrt t := by
  ring

/-- The product of the two transverse Jacobians is exactly -4t
after the critical parameter. -/
theorem quadraticNode_pair_jacobian_product
    (t : ℝ) (ht : 0 < t) :
    quadraticNodeJacobian (Real.sqrt t) *
      quadraticNodeJacobian (-Real.sqrt t) = -4 * t := by
  dsimp [quadraticNodeJacobian]
  nlinarith [Real.sq_sqrt (le_of_lt ht)]



/-- For t > 0, the square of the distance between the two
transverse branches is exactly 4t. -/
theorem quadraticNode_branch_separation_sq
    (t : ℝ) (ht : 0 < t) :
    (Real.sqrt t - (-Real.sqrt t)) ^ 2 = 4 * t := by
  rw [quadraticNode_branch_separation]
  nlinarith [Real.sq_sqrt (le_of_lt ht)]

/-- The squared separation of the two regular nodal branches has
an exact finite secant response: between any two distinct positive
control parameters, its change per unit parameter change is exactly
four. This makes the linear growth law independent of the chosen
pair of parameter values.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_branch_separation_sq_secant_constant
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((Real.sqrt t - (-Real.sqrt t)) ^ 2 -
      (Real.sqrt s - (-Real.sqrt s)) ^ 2) / (t - s) = 4 := by
  rw [quadraticNode_branch_separation_sq t ht,
    quadraticNode_branch_separation_sq s hs]
  field_simp [sub_ne_zero.mpr (Ne.symm hst)]
  ring


/-- On either regular branch, the absolute transverse Jacobian
equals twice the square-root scale. -/
theorem quadraticNode_branch_jacobian_abs
    (t : ℝ) (ht : 0 < t) :
    |quadraticNodeJacobian (Real.sqrt t)| = 2 * Real.sqrt t ∧
      |quadraticNodeJacobian (-Real.sqrt t)| = 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  constructor
  · change |2 * Real.sqrt t| = 2 * Real.sqrt t
    exact abs_of_pos (mul_pos (by norm_num) hs)
  · change |2 * (-Real.sqrt t)| = 2 * Real.sqrt t
    rw [show 2 * (-Real.sqrt t) = -(2 * Real.sqrt t) by ring,
      abs_neg]
    exact abs_of_pos (mul_pos (by norm_num) hs)

/-- The signed Jacobian product is the negative square of the
branch separation. This links local orientation cancellation
directly to the geometric separation scale. -/
theorem quadraticNode_pair_jacobian_eq_neg_separation_sq
    (t : ℝ) (ht : 0 < t) :
    quadraticNodeJacobian (Real.sqrt t) *
      quadraticNodeJacobian (-Real.sqrt t) =
        -((Real.sqrt t - (-Real.sqrt t)) ^ 2) := by
  rw [quadraticNode_pair_jacobian_product t ht,
    quadraticNode_branch_separation_sq t ht]
  ring



/-- For two positive parameter values, the positive nodal branch has
an exact secant-slope formula. This is the finite-difference identity
behind its local speed scale. -/
theorem quadraticNode_positive_branch_secant
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    (Real.sqrt t - Real.sqrt s) / (t - s) =
      1 / (Real.sqrt t + Real.sqrt s) := by
  have hden : Real.sqrt t + Real.sqrt s ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.2 ht) (Real.sqrt_pos.2 hs))
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  field_simp [hden, hts]
  nlinarith [Real.sq_sqrt (le_of_lt ht),
    Real.sq_sqrt (le_of_lt hs)]

/-- The negative nodal branch has the opposite secant slope to the
positive branch. Thus the two branches separate symmetrically as the
control parameter changes. -/
theorem quadraticNode_negative_branch_secant
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((-Real.sqrt t) - (-Real.sqrt s)) / (t - s) =
      -(1 / (Real.sqrt t + Real.sqrt s)) := by
  calc
    ((-Real.sqrt t) - (-Real.sqrt s)) / (t - s) =
        -((Real.sqrt t - Real.sqrt s) / (t - s)) := by ring
    _ = -(1 / (Real.sqrt t + Real.sqrt s)) := by
      rw [quadraticNode_positive_branch_secant hs ht hst]

/-- The separation of the two regular nodal branches has an exact
finite secant law: its change per unit change of the control parameter
is twice the reciprocal mean of the two square-root branch scales.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_branch_separation_secant
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((Real.sqrt t - (-Real.sqrt t)) -
      (Real.sqrt s - (-Real.sqrt s))) / (t - s) =
        2 / (Real.sqrt t + Real.sqrt s) := by
  rw [quadraticNode_branch_separation, quadraticNode_branch_separation]
  calc
    (2 * Real.sqrt t - 2 * Real.sqrt s) / (t - s) =
        2 * ((Real.sqrt t - Real.sqrt s) / (t - s)) := by ring
    _ = 2 / (Real.sqrt t + Real.sqrt s) := by
      rw [quadraticNode_positive_branch_secant hs ht hst]
      ring


/-- The two regular nodal branches have a rank-one finite secant
response: their secant slopes sum to zero, and the squared Euclidean
size of the paired response is exactly twice the reciprocal square
of the sum of the two square-root scales.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_pair_branch_secant_response_normSq
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((Real.sqrt t - Real.sqrt s) / (t - s) +
        ((-Real.sqrt t) - (-Real.sqrt s)) / (t - s) = 0) ∧
      (((Real.sqrt t - Real.sqrt s) / (t - s)) ^ 2 +
        (((-Real.sqrt t) - (-Real.sqrt s)) / (t - s)) ^ 2 =
          2 / (Real.sqrt t + Real.sqrt s) ^ 2) := by
  constructor
  · rw [quadraticNode_positive_branch_secant hs ht hst,
      quadraticNode_negative_branch_secant hs ht hst]
    ring
  · rw [quadraticNode_positive_branch_secant hs ht hst,
      quadraticNode_negative_branch_secant hs ht hst]
    simp only [neg_sq, div_pow, one_pow]
    ring


/-- The product of the absolute transverse Jacobians on the two
regular branches equals the squared branch separation. -/
theorem quadraticNode_abs_jacobian_product_eq_separation_sq
    (t : ℝ) (ht : 0 < t) :
    |quadraticNodeJacobian (Real.sqrt t)| *
      |quadraticNodeJacobian (-Real.sqrt t)| =
        (Real.sqrt t - (-Real.sqrt t)) ^ 2 := by
  rcases quadraticNode_branch_jacobian_abs t ht with ⟨hpos, hneg⟩
  rw [hpos, hneg, quadraticNode_branch_separation]
  nlinarith [Real.sq_sqrt (le_of_lt ht)]


/-- The signed transverse Jacobians on the two regular nodal branches
have an exact paired finite-secant response. Their changes per unit
control-parameter change are opposite, with magnitude twice the
reciprocal sum of the endpoint square-root scales; the squared norm
of the two-component response is therefore eight times the inverse
square of that scale sum.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_pair_jacobian_secant_response_normSq
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((quadraticNodeJacobian (Real.sqrt t) -
        quadraticNodeJacobian (Real.sqrt s)) / (t - s) =
      2 / (Real.sqrt t + Real.sqrt s)) ∧
    ((quadraticNodeJacobian (-Real.sqrt t) -
        quadraticNodeJacobian (-Real.sqrt s)) / (t - s) =
      -(2 / (Real.sqrt t + Real.sqrt s))) ∧
    (((quadraticNodeJacobian (Real.sqrt t) -
        quadraticNodeJacobian (Real.sqrt s)) / (t - s)) ^ 2 +
      ((quadraticNodeJacobian (-Real.sqrt t) -
        quadraticNodeJacobian (-Real.sqrt s)) / (t - s)) ^ 2 =
      8 / (Real.sqrt t + Real.sqrt s) ^ 2) := by
  have hpos :
      (quadraticNodeJacobian (Real.sqrt t) -
        quadraticNodeJacobian (Real.sqrt s)) / (t - s) =
          2 / (Real.sqrt t + Real.sqrt s) := by
    change (2 * Real.sqrt t - 2 * Real.sqrt s) / (t - s) =
      2 / (Real.sqrt t + Real.sqrt s)
    calc
      (2 * Real.sqrt t - 2 * Real.sqrt s) / (t - s) =
          2 * ((Real.sqrt t - Real.sqrt s) / (t - s)) := by ring
      _ = 2 / (Real.sqrt t + Real.sqrt s) := by
        rw [quadraticNode_positive_branch_secant hs ht hst]
        ring
  have hneg :
      (quadraticNodeJacobian (-Real.sqrt t) -
        quadraticNodeJacobian (-Real.sqrt s)) / (t - s) =
          -(2 / (Real.sqrt t + Real.sqrt s)) := by
    change (2 * (-Real.sqrt t) - 2 * (-Real.sqrt s)) / (t - s) =
      -(2 / (Real.sqrt t + Real.sqrt s))
    calc
      (2 * (-Real.sqrt t) - 2 * (-Real.sqrt s)) / (t - s) =
          -2 * ((Real.sqrt t - Real.sqrt s) / (t - s)) := by ring
      _ = -(2 / (Real.sqrt t + Real.sqrt s)) := by
        rw [quadraticNode_positive_branch_secant hs ht hst]
        ring
  refine ⟨hpos, hneg, ?_⟩
  rw [hpos, hneg]
  simp only [neg_sq, div_pow]
  ring


/-- The squared norm of the paired signed-Jacobian secant response is
exactly four times the squared norm of the paired branch-position
secant response. Thus the finite change in transverse orientation
has a parameter-independent factor-two amplitude relative to the
finite branch-separation response.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_pair_jacobian_secant_normSq_eq_four_branch_secant_normSq
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    (((quadraticNodeJacobian (Real.sqrt t) -
        quadraticNodeJacobian (Real.sqrt s)) / (t - s)) ^ 2 +
      ((quadraticNodeJacobian (-Real.sqrt t) -
        quadraticNodeJacobian (-Real.sqrt s)) / (t - s)) ^ 2) =
      4 *
        (((Real.sqrt t - Real.sqrt s) / (t - s)) ^ 2 +
          (((-Real.sqrt t) - (-Real.sqrt s)) / (t - s)) ^ 2) := by
  rcases quadraticNode_pair_jacobian_secant_response_normSq hs ht hst
    with ⟨_, _, hjac⟩
  rcases quadraticNode_pair_branch_secant_response_normSq hs ht hst
    with ⟨_, hbranch⟩
  rw [hjac, hbranch]
  ring


/-- The paired finite secant responses of branch position and signed
transverse Jacobian have an exact cross-Gram pairing. The two branch
contributions reinforce rather than cancel, and their inner product
is four times the inverse square of the sum of endpoint square-root
scales.

**Assumptions:** two distinct positive control parameters in the
finite quadratic-node normal form. -/
theorem quadraticNode_branch_jacobian_secant_cross_inner
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((quadraticNodeJacobian (Real.sqrt t) -
        quadraticNodeJacobian (Real.sqrt s)) / (t - s)) *
        ((Real.sqrt t - Real.sqrt s) / (t - s)) +
      ((quadraticNodeJacobian (-Real.sqrt t) -
        quadraticNodeJacobian (-Real.sqrt s)) / (t - s)) *
        (((-Real.sqrt t) - (-Real.sqrt s)) / (t - s)) =
      4 / (Real.sqrt t + Real.sqrt s) ^ 2 := by
  rcases quadraticNode_pair_jacobian_secant_response_normSq hs ht hst
    with ⟨hjp, hjn, _⟩
  have hbp := quadraticNode_positive_branch_secant hs ht hst
  have hbn := quadraticNode_negative_branch_secant hs ht hst
  rw [hjp, hjn, hbp, hbn]
  field_simp [ne_of_gt (add_pos (Real.sqrt_pos.2 ht) (Real.sqrt_pos.2 hs))]
  ring


/-- The paired finite responses of branch position and signed transverse
Jacobian have an exact weighted Gram law. For arbitrary real coefficients,
the squared norm of their linear combination depends only on the combined
amplitude α + 2β. In particular, the two response channels cancel exactly
when α + 2β = 0.

**Assumptions:** two distinct positive control parameters in the finite
quadratic-node normal form; arbitrary real channel coefficients. -/
theorem quadraticNode_branch_secant_weighted_gram
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t)
    (α β : ℝ) :
    (α * ((Real.sqrt t - Real.sqrt s) / (t - s)) +
        β * ((quadraticNodeJacobian (Real.sqrt t) -
          quadraticNodeJacobian (Real.sqrt s)) / (t - s)) ) ^ 2 +
      (α * (((-Real.sqrt t) - (-Real.sqrt s)) / (t - s)) +
        β * ((quadraticNodeJacobian (-Real.sqrt t) -
          quadraticNodeJacobian (-Real.sqrt s)) / (t - s)) ) ^ 2 =
      2 * (α + 2 * β) ^ 2 / (Real.sqrt t + Real.sqrt s) ^ 2 := by
  have hbp := quadraticNode_positive_branch_secant hs ht hst
  have hbn := quadraticNode_negative_branch_secant hs ht hst
  rcases quadraticNode_pair_jacobian_secant_response_normSq hs ht hst
    with ⟨hjp, hjn, _⟩
  rw [hbp, hbn, hjp, hjn]
  have hden : Real.sqrt t + Real.sqrt s ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.2 ht) (Real.sqrt_pos.2 hs))
  field_simp [hden] <;> ring

end CRPCRD.SpatialClosure
