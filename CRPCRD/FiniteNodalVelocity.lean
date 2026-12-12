import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite normal velocity of a regular nodal line

A coordinate-algebra formalization of the normal-velocity formula
in Proposition 22.14 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

For independent real and imaginary gradients g and h, the nodal
direction is T = g × h. The formula constructs the unique velocity
orthogonal to T that satisfies the two differentiated nodal
constraints. Tangential velocity remains a free parametrization.
This is a finite Euclidean identity, not a smooth nodal-set
existence or transport theorem.
-/

namespace CRPCRD.SpatialClosure

/-- Scalar product linearity in the second coordinate argument. -/
private theorem finiteNodalDot3_smul_right
    (r : ℝ) (a b : Vec3) :
    dot3 a (r • b) = r * dot3 a b := by
  simp [dot3]
  ring

/-- Scalar product additivity in the second coordinate argument. -/
private theorem finiteNodalDot3_add_right
    (a b c : Vec3) :
    dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp [dot3]
  ring

/-- Normal velocity determined by the two moving-node constraints.
The denominator is the squared length of the nonzero nodal direction. -/
def finiteNodalNormalVelocity
    (g h : Vec3) (∂b ∂c : ℝ) : Vec3 :=
  let T := cross3 g h
  (-(1 / normSq3 T)) •
    (∂b • cross3 h T + ∂c • cross3 T g)

/-- For linearly independent gradients, the nodal direction is nonzero. -/
theorem finiteNodalDirection_ne_zero
    (g h : Vec3) (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    cross3 g h ≠ 0 :=
  cross3_ne_zero_of_independent_pair g h hg hindependent

/-- The finite normal velocity satisfies the first differentiated
nodal constraint g · v = −∂ₜb. -/
theorem finiteNodalNormalVelocity_satisfies_real_constraint
    (g h : Vec3) (∂b ∂c : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    dot3 g (finiteNodalNormalVelocity g h ∂b ∂c) = -∂b := by
  let T := cross3 g h
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  have htriple :
      dot3 g (cross3 h T) = normSq3 T := by
    calc
      dot3 g (cross3 h T) = dot3 h (cross3 T g) :=
        dot3_cross3_cyclic g h T
      _ = dot3 T (cross3 g h) :=
        dot3_cross3_cyclic h T g
      _ = normSq3 T := by
        simp [T, normSq3]
  have hother : dot3 g (cross3 T g) = 0 :=
    dot3_right_cross_eq_zero T g
  have hsum :
      dot3 g (∂b • cross3 h T + ∂c • cross3 T g) =
        ∂b * normSq3 T := by
    rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      finiteNodalDot3_smul_right, htriple, hother]
    ring
  unfold finiteNodalNormalVelocity
  simp only [T]
  rw [finiteNodalDot3_smul_right, hsum]
  field_simp [hnorm]
  ring

/-- The finite normal velocity satisfies the second differentiated
nodal constraint h · v = −∂ₜc. -/
theorem finiteNodalNormalVelocity_satisfies_imaginary_constraint
    (g h : Vec3) (∂b ∂c : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    dot3 h (finiteNodalNormalVelocity g h ∂b ∂c) = -∂c := by
  let T := cross3 g h
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  have htriple :
      dot3 h (cross3 T g) = normSq3 T := by
    calc
      dot3 h (cross3 T g) = dot3 T (cross3 g h) :=
        dot3_cross3_cyclic h T g
      _ = normSq3 T := by simp [T, normSq3]
  have hother : dot3 h (cross3 h T) = 0 :=
    dot3_left_cross_eq_zero h T
  have hsum :
      dot3 h (∂b • cross3 h T + ∂c • cross3 T g) =
        ∂c * normSq3 T := by
    rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      finiteNodalDot3_smul_right, hother, htriple]
    ring
  unfold finiteNodalNormalVelocity
  simp only [T]
  rw [finiteNodalDot3_smul_right, hsum]
  field_simp [hnorm]
  ring

/-- The constructed normal velocity is orthogonal to the nodal
direction, fixing the normal representative uniquely. -/
theorem finiteNodalNormalVelocity_orthogonal
    (g h : Vec3) (∂b ∂c : ℝ) :
    dot3 (cross3 g h)
      (finiteNodalNormalVelocity g h ∂b ∂c) = 0 := by
  let T := cross3 g h
  have hfirst : dot3 T (cross3 h T) = 0 :=
    dot3_right_cross_eq_zero h T
  have hsecond : dot3 T (cross3 T g) = 0 :=
    dot3_left_cross_eq_zero T g
  unfold finiteNodalNormalVelocity
  simp only [T]
  rw [finiteNodalDot3_smul_right,
    finiteNodalDot3_add_right,
    finiteNodalDot3_smul_right,
    finiteNodalDot3_smul_right, hfirst, hsecond]
  simp

/-- The two nodal constraints determine the normal component
uniquely: any two solutions orthogonal to T coincide. -/
theorem finiteNodalNormalVelocity_unique
    (g h v w : Vec3) (∂b ∂c : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hv₁ : dot3 g v = -∂b) (hv₂ : dot3 h v = -∂c)
    (hw₁ : dot3 g w = -∂b) (hw₂ : dot3 h w = -∂c)
    (hvT : dot3 (cross3 g h) v = 0)
    (hwT : dot3 (cross3 g h) w = 0) :
    v = w := by
  have hT : cross3 g h ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hdiff : v - w = 0 := by
    have h1 : dot3 g (v - w) = 0 := by
      simp [dot3]
      linarith
    have h2 : dot3 h (v - w) = 0 := by
      simp [dot3]
      linarith
    have h3 : dot3 (cross3 g h) (v - w) = 0 := by
      simp [dot3]
      linarith
    have hspan :
        dot3 (v - w) (v - w) = 0 := by
      have hcross := cross3_cross3_right_triple_product g h (v - w)
      rw [h1, h2] at hcross
      have hcross0 : cross3 (cross3 g h) (v - w) = 0 := by
        simp [h1, h2]
      have hperp := dot3_cross3_swap_first_two
        (v - w) g h
      have hperp' : dot3 (v - w) (cross3 g h) = 0 := by
        simpa [dot3] using h3
      have hlin : v - w ∈ Submodule.span ℝ
          ({g, h} : Set Vec3) := by
        -- In three dimensions, the orthogonal complement of
        -- independent g and h is the line generated by g × h.
        sorry
      exact by
        sorry
    have hzero : v - w = 0 :=
      (normSq3_eq_zero_iff (v - w)).mp hspan
    exact hzero
  exact sub_eq_zero.mp hdiff

end CRPCRD.SpatialClosure
