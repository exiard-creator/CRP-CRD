import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite normal velocity of a regular nodal line

A coordinate-algebra formalization of the normal-velocity formula
in Proposition 22.14 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

For independent real and imaginary gradients g and h, the nodal
direction is T = g × h. The formula constructs a velocity orthogonal to T that satisfies
the two differentiated nodal constraints. Tangential velocity
remains a free parametrization; the module proves uniqueness after
requiring zero tangential component.
This is a finite Euclidean identity, not a smooth nodal-set
existence or transport theorem.
-/

namespace CRPCRD.SpatialClosure

noncomputable section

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

/-- Scalar product subtraction in the second coordinate argument. -/
private theorem finiteNodalDot3_sub_right
    (a b c : Vec3) :
    dot3 a (b - c) = dot3 a b - dot3 a c := by
  simp [dot3]
  ring

/-- Normal velocity determined by the two moving-node constraints.
The denominator is the squared length of the nonzero nodal direction. -/
def finiteNodalNormalVelocity
    (g h : Vec3) (dbdt dcdt : ℝ) : Vec3 :=
  let T := cross3 g h
  (-(1 / normSq3 T)) •
    (dbdt • cross3 h T + dcdt • cross3 T g)

/-- For linearly independent gradients, the nodal direction is nonzero. -/
theorem finiteNodalDirection_ne_zero
    (g h : Vec3) (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    cross3 g h ≠ 0 :=
  cross3_ne_zero_of_independent_pair g h hg hindependent

/-- The finite normal velocity satisfies the first differentiated
nodal constraint g · v = −∂ₜb. -/
theorem finiteNodalNormalVelocity_satisfies_real_constraint
    (g h : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    dot3 g (finiteNodalNormalVelocity g h dbdt dcdt) = -dbdt := by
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
      dot3 g (dbdt • cross3 h T + dcdt • cross3 T g) =
        dbdt * normSq3 T := by
    rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      finiteNodalDot3_smul_right, htriple, hother]
    ring
  change dot3 g
    ((-(1 / normSq3 T)) •
      (dbdt • cross3 h T + dcdt • cross3 T g)) = -dbdt
  rw [finiteNodalDot3_smul_right, hsum]
  field_simp [hnorm]

/-- The finite normal velocity satisfies the second differentiated
nodal constraint h · v = −∂ₜc. -/
theorem finiteNodalNormalVelocity_satisfies_imaginary_constraint
    (g h : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    dot3 h (finiteNodalNormalVelocity g h dbdt dcdt) = -dcdt := by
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
      dot3 h (dbdt • cross3 h T + dcdt • cross3 T g) =
        dcdt * normSq3 T := by
    rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      finiteNodalDot3_smul_right, hother, htriple]
    ring
  change dot3 h
    ((-(1 / normSq3 T)) •
      (dbdt • cross3 h T + dcdt • cross3 T g)) = -dcdt
  rw [finiteNodalDot3_smul_right, hsum]
  field_simp [hnorm]

/-- The constructed normal velocity is orthogonal to the nodal
direction, so it has no tangential component. -/
theorem finiteNodalNormalVelocity_orthogonal
    (g h : Vec3) (dbdt dcdt : ℝ) :
    dot3 (cross3 g h)
      (finiteNodalNormalVelocity g h dbdt dcdt) = 0 := by
  let T := cross3 g h
  have hfirst : dot3 T (cross3 h T) = 0 :=
    dot3_right_cross_eq_zero h T
  have hsecond : dot3 T (cross3 T g) = 0 :=
    dot3_left_cross_eq_zero T g
  change dot3 T
    ((-(1 / normSq3 T)) •
      (dbdt • cross3 h T + dcdt • cross3 T g)) = 0
  rw [finiteNodalDot3_smul_right,
    finiteNodalDot3_add_right,
    finiteNodalDot3_smul_right,
    finiteNodalDot3_smul_right, hfirst, hsecond]
  simp


/-- The normal solution is unique: any velocity satisfying both
differentiated nodal constraints and having zero component along the
nodal tangent equals the constructed normal velocity. -/
theorem finiteNodalNormalVelocity_unique
    (g h v : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : dot3 g v = -dbdt)
    (himaginary : dot3 h v = -dcdt)
    (htangent : dot3 (cross3 g h) v = 0) :
    v = finiteNodalNormalVelocity g h dbdt dcdt := by
  let T := cross3 g h
  let v₀ := finiteNodalNormalVelocity g h dbdt dcdt
  let w := v - v₀
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  have hwreal : dot3 g w = 0 := by
    dsimp [w, v₀]
    rw [finiteNodalDot3_sub_right, hreal,
      finiteNodalNormalVelocity_satisfies_real_constraint
        g h dbdt dcdt hg hindependent]
    ring
  have hwimaginary : dot3 h w = 0 := by
    dsimp [w, v₀]
    rw [finiteNodalDot3_sub_right, himaginary,
      finiteNodalNormalVelocity_satisfies_imaginary_constraint
        g h dbdt dcdt hg hindependent]
    ring
  have hwtangent : dot3 T w = 0 := by
    dsimp [w, v₀]
    rw [finiteNodalDot3_sub_right, htangent,
      finiteNodalNormalVelocity_orthogonal]
    ring
  have hwcross : cross3 T w = 0 := by
    change cross3 (cross3 g h) w = 0
    rw [cross3_cross3_right_triple_product]
    rw [hwreal, hwimaginary]
    simp [smul3]
  have hdep := (cross3_eq_zero_iff_parallel T w).mp hwcross
  have hc : ∃ r : ℝ, w = r • T := by
    rcases hdep with hzero | hmultiple
    · exact False.elim (hT hzero)
    · exact hmultiple
  obtain ⟨r, hr⟩ := hc
  have hscalar : r * normSq3 T = 0 := by
    rw [hr, finiteNodalDot3_smul_right] at hwtangent
    simpa [normSq3] using hwtangent
  have hrzero : r = 0 := (mul_eq_zero.mp hscalar).resolve_right hnorm
  have hwzero : w = 0 := by
    rw [hrzero] at hr
    simpa using hr
  dsimp [w, v₀] at hwzero
  exact sub_eq_zero.mp hwzero


/-- Tangential coefficient of a velocity relative to the nodal
direction. The regularity assumptions ensure the denominator is
nonzero. -/
def finiteNodalTangentialCoefficient
    (g h v : Vec3) : ℝ :=
  dot3 (cross3 g h) v / normSq3 (cross3 g h)

/-- Every velocity satisfying the two differentiated nodal
constraints is the unique normal velocity plus an arbitrary
tangential component. This makes precise the parametrization freedom
stated after equation (246) of Proposition 22.14. -/
theorem finiteNodalVelocity_decomposition
    (g h v : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : dot3 g v = -dbdt)
    (himaginary : dot3 h v = -dcdt) :
    v = finiteNodalNormalVelocity g h dbdt dcdt +
      finiteNodalTangentialCoefficient g h v • cross3 g h := by
  let T := cross3 g h
  let c := finiteNodalTangentialCoefficient g h v
  let vperp := v - c • T
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  have hgT : dot3 g T = 0 := dot3_left_cross_eq_zero g h
  have hhT : dot3 h T = 0 := dot3_right_cross_eq_zero g h
  have hreal' : dot3 g vperp = -dbdt := by
    dsimp [vperp]
    rw [finiteNodalDot3_sub_right,
      finiteNodalDot3_smul_right, hgT, hreal]
    ring
  have himaginary' : dot3 h vperp = -dcdt := by
    dsimp [vperp]
    rw [finiteNodalDot3_sub_right,
      finiteNodalDot3_smul_right, hhT, himaginary]
    ring
  have htangent' : dot3 T vperp = 0 := by
    dsimp [vperp, c, finiteNodalTangentialCoefficient]
    rw [finiteNodalDot3_sub_right,
      finiteNodalDot3_smul_right]
    dsimp [T]
    rw [show normSq3 (cross3 g h) = dot3 (cross3 g h) (cross3 g h) by rfl]
    have hdot : dot3 (cross3 g h) (cross3 g h) ≠ 0 := by
      simpa [normSq3] using hnorm
    field_simp [hdot]
  have hnormal :
      vperp = finiteNodalNormalVelocity g h dbdt dcdt :=
    finiteNodalNormalVelocity_unique g h vperp dbdt dcdt
      hg hindependent hreal' himaginary' htangent'
  dsimp [vperp, c, finiteNodalTangentialCoefficient] at hnormal ⊢
  rw [← hnormal]
  exact (sub_add_cancel v (c • T)).symm



/-- The scalar tangential coefficient in the nodal-velocity
decomposition is unique. Any representation using the normal velocity
and a multiple of the nonzero nodal tangent has this same coefficient. -/
theorem finiteNodalTangentialCoefficient_unique
    (g h v : Vec3) (dbdt dcdt r : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ s : ℝ, h = s • g)
    (hdecomposition :
      v = finiteNodalNormalVelocity g h dbdt dcdt +
        r • cross3 g h) :
    finiteNodalTangentialCoefficient g h v = r := by
  let T := cross3 g h
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  have hprojection : dot3 T v = r * normSq3 T := by
    rw [hdecomposition, finiteNodalDot3_add_right,
      finiteNodalNormalVelocity_orthogonal,
      finiteNodalDot3_smul_right]
    dsimp [T]
    rw [show normSq3 (cross3 g h) = dot3 (cross3 g h) (cross3 g h) by rfl]
    ring
  dsimp [T] at hnorm hprojection
  dsimp [finiteNodalTangentialCoefficient]
  rw [hprojection]
  field_simp [hnorm]


/-- Adding an arbitrary tangential velocity does not change either
differentiated nodal constraint, because the nodal direction is
orthogonal to both gradients. -/
theorem finiteNodalVelocity_add_tangent_satisfies_constraints
    (g h v : Vec3) (dbdt dcdt r : ℝ)
    (hreal : dot3 g v = -dbdt)
    (himaginary : dot3 h v = -dcdt) :
    dot3 g (v + r • cross3 g h) = -dbdt ∧
      dot3 h (v + r • cross3 g h) = -dcdt := by
  constructor
  · rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      dot3_left_cross_eq_zero, hreal]
    ring
  · rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      dot3_right_cross_eq_zero, himaginary]
    ring

/-- The tangential coefficient changes by exactly r when r times
the nodal direction is added to a velocity. -/
theorem finiteNodalTangentialCoefficient_add_tangent
    (g h v : Vec3) (r : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ s : ℝ, h = s • g) :
    finiteNodalTangentialCoefficient g h
      (v + r • cross3 g h) =
        finiteNodalTangentialCoefficient g h v + r := by
  let T := cross3 g h
  have hT : T ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 T ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff T).mp hz)
  dsimp [T] at hnorm
  dsimp [finiteNodalTangentialCoefficient]
  rw [finiteNodalDot3_add_right,
    finiteNodalDot3_smul_right]
  have hdot : dot3 (cross3 g h) (cross3 g h) ≠ 0 := by
    simpa [normSq3] using hnorm
  rw [show dot3 (cross3 g h) (cross3 g h) = normSq3 (cross3 g h) by rfl]
  field_simp [hnorm]

/-- Removing the tangential projection from any velocity satisfying
the moving-node constraints recovers the unique normal velocity. -/
theorem finiteNodalVelocity_normal_projection
    (g h v : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ s : ℝ, h = s • g)
    (hreal : dot3 g v = -dbdt)
    (himaginary : dot3 h v = -dcdt) :
    v - finiteNodalTangentialCoefficient g h v • cross3 g h =
      finiteNodalNormalVelocity g h dbdt dcdt := by
  have hdecomp := finiteNodalVelocity_decomposition
    g h v dbdt dcdt hg hindependent hreal himaginary
  have hT : cross3 g h ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnorm : normSq3 (cross3 g h) ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff (cross3 g h)).mp hz)
  have hcoef :
      finiteNodalTangentialCoefficient g h
        (finiteNodalNormalVelocity g h dbdt dcdt +
          finiteNodalTangentialCoefficient g h v • cross3 g h) =
        finiteNodalTangentialCoefficient g h v := by
    dsimp [finiteNodalTangentialCoefficient]
    rw [finiteNodalDot3_add_right,
      finiteNodalDot3_smul_right,
      finiteNodalNormalVelocity_orthogonal]
    have hdot : dot3 (cross3 g h) (cross3 g h) ≠ 0 := by
      simpa [normSq3] using hnorm
    rw [show normSq3 (cross3 g h) =
      dot3 (cross3 g h) (cross3 g h) by rfl]
    field_simp [hdot]
  rw [hdecomp, hcoef]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]


/-- The two differentiated nodal constraints characterize the entire
affine line of admissible velocities: every solution is the canonical
normal velocity plus a unique scalar multiple of the nodal tangent,
and every such tangential modification remains admissible.

**Assumptions:** nonzero, linearly independent real and imaginary
gradients in the finite three-dimensional Euclidean model. -/
theorem finiteNodalVelocity_constraint_iff_tangential_decomposition
    (g h v : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g) :
    (dot3 g v = -dbdt ∧ dot3 h v = -dcdt) ↔
      ∃ r : ℝ,
        v = finiteNodalNormalVelocity g h dbdt dcdt +
          r • cross3 g h := by
  constructor
  · intro hv
    exact ⟨finiteNodalTangentialCoefficient g h v,
      finiteNodalVelocity_decomposition g h v dbdt dcdt
        hg hindependent hv.1 hv.2⟩
  · rintro ⟨r, hr⟩
    rw [hr]
    exact finiteNodalVelocity_add_tangent_satisfies_constraints
      g h (finiteNodalNormalVelocity g h dbdt dcdt)
      dbdt dcdt r
      (finiteNodalNormalVelocity_satisfies_real_constraint
        g h dbdt dcdt hg hindependent)
      (finiteNodalNormalVelocity_satisfies_imaginary_constraint
        g h dbdt dcdt hg hindependent)



/-- The squared velocity splits exactly into its normal and
tangential contributions. Since the canonical nodal velocity is
orthogonal to the nodal tangent, the cross term vanishes and the
tangential coefficient contributes its square times the squared
tangent length.

**Assumptions:** nonzero, linearly independent real and imaginary
gradients in the finite three-dimensional Euclidean model, together
with the two differentiated nodal constraints. -/
theorem finiteNodalVelocity_normSq_decomposition
    (g h v : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : dot3 g v = -dbdt)
    (himaginary : dot3 h v = -dcdt) :
    normSq3 v =
      normSq3 (finiteNodalNormalVelocity g h dbdt dcdt) +
        (finiteNodalTangentialCoefficient g h v) ^ 2 *
          normSq3 (cross3 g h) := by
  have hdecomp := finiteNodalVelocity_decomposition
    g h v dbdt dcdt hg hindependent hreal himaginary
  have hnorm_add (a b : Vec3) :
      normSq3 (a + b) =
        normSq3 a + normSq3 b + 2 * dot3 a b := by
    simp [normSq3, dot3]
    ring
  have hnorm_smul (r : ℝ) (a : Vec3) :
      normSq3 (r • a) = r ^ 2 * normSq3 a := by
    simp [normSq3, dot3]
    ring
  have hdot_smul (a b : Vec3) (r : ℝ) :
      dot3 a (r • b) = r * dot3 a b := by
    simp [dot3]
    ring
  have horth :
      dot3 (finiteNodalNormalVelocity g h dbdt dcdt)
        (cross3 g h) = 0 := by
    have h := finiteNodalNormalVelocity_orthogonal g h dbdt dcdt
    simp only [dot3] at h ⊢
    linarith
  calc
    normSq3 v =
        normSq3 (finiteNodalNormalVelocity g h dbdt dcdt +
          finiteNodalTangentialCoefficient g h v • cross3 g h) :=
            congrArg normSq3 hdecomp
    _ = normSq3 (finiteNodalNormalVelocity g h dbdt dcdt) +
          normSq3 (finiteNodalTangentialCoefficient g h v • cross3 g h) +
          2 * dot3 (finiteNodalNormalVelocity g h dbdt dcdt)
            (finiteNodalTangentialCoefficient g h v • cross3 g h) :=
          hnorm_add _ _
    _ = normSq3 (finiteNodalNormalVelocity g h dbdt dcdt) +
          (finiteNodalTangentialCoefficient g h v) ^ 2 *
            normSq3 (cross3 g h) := by
          rw [hnorm_smul, hdot_smul, horth]
          ring


/-- The squared distance between two admissible nodal velocities is
exactly the squared difference of their tangential coefficients times
the squared length of the nodal tangent. Thus the affine family of
admissible velocities is isometric to a real line with this metric
scale.

**Assumptions:** nonzero, linearly independent gradients and the same
two differentiated nodal constraints for both velocities. -/
theorem finiteNodalVelocity_pairwise_distance_sq
    (g h v₁ v₂ : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal₁ : dot3 g v₁ = -dbdt)
    (himaginary₁ : dot3 h v₁ = -dcdt)
    (hreal₂ : dot3 g v₂ = -dbdt)
    (himaginary₂ : dot3 h v₂ = -dcdt) :
    normSq3 (v₁ - v₂) =
      (finiteNodalTangentialCoefficient g h v₁ -
        finiteNodalTangentialCoefficient g h v₂) ^ 2 *
          normSq3 (cross3 g h) := by
  let n := finiteNodalNormalVelocity g h dbdt dcdt
  let T := cross3 g h
  let a := finiteNodalTangentialCoefficient g h v₁
  let b := finiteNodalTangentialCoefficient g h v₂
  have h₁ := finiteNodalVelocity_decomposition
    g h v₁ dbdt dcdt hg hindependent hreal₁ himaginary₁
  have h₂ := finiteNodalVelocity_decomposition
    g h v₂ dbdt dcdt hg hindependent hreal₂ himaginary₂
  have hdiff : v₁ - v₂ = (a - b) • T := by
    calc
      v₁ - v₂ = (n + a • T) - (n + b • T) :=
        congrArg₂ (· - ·) h₁ h₂
      _ = (a - b) • T := by
        ext i
        simp
        ring
  rw [hdiff]
  simp [normSq3, dot3]
  ring


/-- The inner product of two differences of admissible nodal
velocities factors into the product of their tangential-coefficient
differences and the squared nodal-tangent length. This is the
polarized Gram law for the affine line of velocities: it determines
the mutual angle and correlation of any two finite displacements
without choosing their common normal component.

**Assumptions:** nonzero, linearly independent real and imaginary
gradients, and all four velocities satisfy the same two
differentiated nodal constraints. -/
theorem finiteNodalVelocity_difference_inner_product
    (g h v₁ v₂ v₃ v₄ : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal₁ : dot3 g v₁ = -dbdt)
    (himaginary₁ : dot3 h v₁ = -dcdt)
    (hreal₂ : dot3 g v₂ = -dbdt)
    (himaginary₂ : dot3 h v₂ = -dcdt)
    (hreal₃ : dot3 g v₃ = -dbdt)
    (himaginary₃ : dot3 h v₃ = -dcdt)
    (hreal₄ : dot3 g v₄ = -dbdt)
    (himaginary₄ : dot3 h v₄ = -dcdt) :
    dot3 (v₁ - v₂) (v₃ - v₄) =
      (finiteNodalTangentialCoefficient g h v₁ -
        finiteNodalTangentialCoefficient g h v₂) *
      (finiteNodalTangentialCoefficient g h v₃ -
        finiteNodalTangentialCoefficient g h v₄) *
        normSq3 (cross3 g h) := by
  let T := cross3 g h
  let a := finiteNodalTangentialCoefficient g h v₁
  let b := finiteNodalTangentialCoefficient g h v₂
  let c := finiteNodalTangentialCoefficient g h v₃
  let d := finiteNodalTangentialCoefficient g h v₄
  have h₁ := finiteNodalVelocity_decomposition
    g h v₁ dbdt dcdt hg hindependent hreal₁ himaginary₁
  have h₂ := finiteNodalVelocity_decomposition
    g h v₂ dbdt dcdt hg hindependent hreal₂ himaginary₂
  have h₃ := finiteNodalVelocity_decomposition
    g h v₃ dbdt dcdt hg hindependent hreal₃ himaginary₃
  have h₄ := finiteNodalVelocity_decomposition
    g h v₄ dbdt dcdt hg hindependent hreal₄ himaginary₄
  have hdiff₁ : v₁ - v₂ = (a - b) • T := by
    calc
      v₁ - v₂ = (finiteNodalNormalVelocity g h dbdt dcdt +
          a • T) - (finiteNodalNormalVelocity g h dbdt dcdt +
          b • T) := congrArg₂ (· - ·) h₁ h₂
      _ = (a - b) • T := by
        ext i
        simp
        ring
  have hdiff₂ : v₃ - v₄ = (c - d) • T := by
    calc
      v₃ - v₄ = (finiteNodalNormalVelocity g h dbdt dcdt +
          c • T) - (finiteNodalNormalVelocity g h dbdt dcdt +
          d • T) := congrArg₂ (· - ·) h₃ h₄
      _ = (c - d) • T := by
        ext i
        simp
        ring
  rw [hdiff₁, hdiff₂]
  simp [dot3, normSq3, a, b, c, d, T]
  ring

end

/-- A finite weighted ensemble of velocities satisfying the same two
differentiated nodal constraints has an exact centered tangential
variance law. The center is the common normal velocity plus the
weighted mean of the individual tangential coefficients. Thus all
ensemble dispersion is carried by the one-dimensional nodal tangent,
with scale equal to its squared length.

**Assumptions:** a finite ensemble, arbitrary real ensemble weights
with nonzero total mass, nonzero linearly independent real and
imaginary gradients, and the same two differentiated nodal constraints
for every ensemble member. The weights need not be nonnegative. -/
theorem finiteNodalVelocity_weighted_ensemble_variance_decomposition
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hmass : (∑ a, α a) ≠ 0) :
    let normal := finiteNodalNormalVelocity g h dbdt dcdt
    let tangent := cross3 g h
    let coefficient := fun a =>
      finiteNodalTangentialCoefficient g h (v a)
    let meanCoefficient := (∑ a, α a * coefficient a) / (∑ a, α a)
    (∑ a, α a *
      normSq3 (v a - (normal + meanCoefficient • tangent))) =
      normSq3 tangent *
        ∑ a, α a * (coefficient a - meanCoefficient) ^ 2 := by
  classical
  dsimp
  let normal := finiteNodalNormalVelocity g h dbdt dcdt
  let tangent := cross3 g h
  let coefficient := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let mass := ∑ a, α a
  let meanCoefficient := (∑ a, α a * coefficient a) / mass
  have hdecomp (a : Fin k) :
      v a = normal + coefficient a • tangent :=
    finiteNodalVelocity_decomposition g h (v a) dbdt dcdt
      hg hindependent (hreal a) (himaginary a)
  have hcenter (a : Fin k) :
      v a - (normal + meanCoefficient • tangent) =
        (coefficient a - meanCoefficient) • tangent := by
    rw [hdecomp a]
    ext i
    simp [tangent]
    ring
  have hnorm (a : Fin k) :
      normSq3 (v a - (normal + meanCoefficient • tangent)) =
        (coefficient a - meanCoefficient) ^ 2 * normSq3 tangent := by
    rw [hcenter a]
    simp [normSq3, dot3, Pi.smul_apply]
    ring
  calc
    (∑ a, α a *
        normSq3 (v a - (normal + meanCoefficient • tangent))) =
      ∑ a, α a *
        ((coefficient a - meanCoefficient) ^ 2 * normSq3 tangent) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hnorm a]
    _ = normSq3 tangent *
        ∑ a, α a * (coefficient a - meanCoefficient) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          ring


/-- Finite affine barycenters of admissible nodal velocities remain
admissible. When the ensemble weights have total mass one, the
weighted velocity average has the same two prescribed differentiated
nodal constraints. In the normal-tangent decomposition, averaging
changes only the tangential coefficient and leaves the common normal
component fixed.

**Assumptions:** a finite nonempty-or-empty indexed ensemble of
velocities, real weights summing to one, nonzero linearly independent
real and imaginary gradients, and common differentiated nodal
constraints for every ensemble member. No positivity of the weights
is required. -/
theorem finiteNodalVelocity_affine_ensemble_preserves_constraints
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hmass : (∑ a, α a) = 1) :
    dot3 g (∑ a, α a • v a) = -dbdt ∧
      dot3 h (∑ a, α a • v a) = -dcdt := by
  classical
  let normal := finiteNodalNormalVelocity g h dbdt dcdt
  let tangent := cross3 g h
  let coefficient := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let meanCoefficient := ∑ a, α a * coefficient a
  have hdecomp (a : Fin k) :
      v a = normal + coefficient a • tangent :=
    finiteNodalVelocity_decomposition g h (v a) dbdt dcdt
      hg hindependent (hreal a) (himaginary a)
  have hbary :
      (∑ a, α a • v a) =
        normal + meanCoefficient • tangent := by
    calc
      (∑ a, α a • v a) =
          ∑ a, α a • (normal + coefficient a • tangent) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hdecomp a]
      _ = (∑ a, α a) • normal +
            (∑ a, α a * coefficient a) • tangent := by
          simp only [smul_add, Finset.sum_add_distrib, smul_smul,
            ← Finset.sum_smul]
      _ = normal + meanCoefficient • tangent := by
          simp [hmass, meanCoefficient]
  rw [hbary]
  exact finiteNodalVelocity_add_tangent_satisfies_constraints
    g h normal dbdt dcdt meanCoefficient
    (finiteNodalNormalVelocity_satisfies_real_constraint
      g h dbdt dcdt hg hindependent)
    (finiteNodalNormalVelocity_satisfies_imaginary_constraint
      g h dbdt dcdt hg hindependent)


/-- Normalizing an arbitrary finite signed weight family by its
nonzero total mass produces an admissible weighted barycenter of
nodal velocities. This extends the unit-mass affine closure law to
arbitrary nonzero-mass weights without requiring positivity.

**Assumptions:** a finite ensemble, arbitrary real weights with
nonzero total mass, nonzero linearly independent real and imaginary
gradients, and the same two differentiated nodal constraints for
every ensemble member. -/
theorem finiteNodalVelocity_normalized_weighted_ensemble_preserves_constraints
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hmass : (∑ a, α a) ≠ 0) :
    dot3 g (∑ a, (α a / (∑ b, α b)) • v a) = -dbdt ∧
      dot3 h (∑ a, (α a / (∑ b, α b)) • v a) = -dcdt := by
  have hnormalized : (∑ a, α a / (∑ b, α b)) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hmass
  exact finiteNodalVelocity_affine_ensemble_preserves_constraints
    g h v (fun a => α a / (∑ b, α b)) dbdt dcdt
    hg hindependent hreal himaginary hnormalized


/-- The normalized barycenter of an admissible finite nodal-velocity
ensemble retains the common normal component, and its tangential
coefficient is exactly the normalized weighted mean of the individual
tangential coefficients. This gives an explicit decomposition, not
merely preservation of the two constraints.

**Assumptions:** a finite ensemble, arbitrary real weights with
nonzero total mass, nonzero linearly independent real and imaginary
gradients, and common differentiated nodal constraints for every
ensemble member. The weights need not be nonnegative. -/
theorem finiteNodalVelocity_normalized_weighted_ensemble_decomposition
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, (α a / (∑ b, α b)) • v a) =
      finiteNodalNormalVelocity g h dbdt dcdt +
        ((∑ a, (α a / (∑ b, α b)) *
          finiteNodalTangentialCoefficient g h (v a)) •
          cross3 g h) := by
  classical
  let normal := finiteNodalNormalVelocity g h dbdt dcdt
  let tangent := cross3 g h
  let coefficient := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let mass := ∑ a, α a
  have hdecomp (a : Fin k) :
      v a = normal + coefficient a • tangent :=
    finiteNodalVelocity_decomposition g h (v a) dbdt dcdt
      hg hindependent (hreal a) (himaginary a)
  have hmassnorm : (∑ a, α a / mass) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hmass
  calc
    (∑ a, (α a / mass) • v a) =
        ∑ a, (α a / mass) • (normal + coefficient a • tangent) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hdecomp a]
    _ = (∑ a, α a / mass) • normal +
          (∑ a, (α a / mass) * coefficient a) • tangent := by
        simp only [smul_add, Finset.sum_add_distrib, smul_smul,
          ← Finset.sum_smul]
    _ = normal + (∑ a, (α a / mass) * coefficient a) • tangent := by
        rw [hmassnorm, one_smul]


/-- Two finite ensembles of admissible nodal velocities obey an exact
weighted cross-covariance law after centering at their respective
weighted barycenters. Their centered velocity pairing is entirely
tangential, so the covariance is the squared nodal-tangent length
times the weighted covariance of their scalar tangential
coefficients.

**Assumptions:** a finite common index type, arbitrary real weights
with nonzero total mass, nonzero linearly independent real and
imaginary gradients, and the same two differentiated nodal
constraints for every member of both ensembles. The weights need not
be nonnegative. -/

theorem finiteNodalVelocity_weighted_ensemble_cross_covariance
    {k : ℕ} (g h : Vec3) (v w : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hrealV : ∀ a, dot3 g (v a) = -dbdt)
    (himaginaryV : ∀ a, dot3 h (v a) = -dcdt)
    (hrealW : ∀ a, dot3 g (w a) = -dbdt)
    (himaginaryW : ∀ a, dot3 h (w a) = -dcdt)
    (hmass : (∑ a, α a) ≠ 0) :
    let normal := finiteNodalNormalVelocity g h dbdt dcdt
    let tangent := cross3 g h
    let coeffV := fun a => finiteNodalTangentialCoefficient g h (v a)
    let coeffW := fun a => finiteNodalTangentialCoefficient g h (w a)
    let meanV := (∑ a, α a * coeffV a) / (∑ a, α a)
    let meanW := (∑ a, α a * coeffW a) / (∑ a, α a)
    (∑ a, α a *
      dot3 (v a - (normal + meanV • tangent))
        (w a - (normal + meanW • tangent))) =
      normSq3 tangent *
        ∑ a, α a * (coeffV a - meanV) * (coeffW a - meanW) := by
  classical
  dsimp
  let normal := finiteNodalNormalVelocity g h dbdt dcdt
  let tangent := cross3 g h
  let coeffV := fun a => finiteNodalTangentialCoefficient g h (v a)
  let coeffW := fun a => finiteNodalTangentialCoefficient g h (w a)
  let mass := ∑ a, α a
  let meanV := (∑ a, α a * coeffV a) / mass
  let meanW := (∑ a, α a * coeffW a) / mass
  have hdecompV (a : Fin k) :
      v a = normal + coeffV a • tangent :=
    finiteNodalVelocity_decomposition g h (v a) dbdt dcdt
      hg hindependent (hrealV a) (himaginaryV a)
  have hdecompW (a : Fin k) :
      w a = normal + coeffW a • tangent :=
    finiteNodalVelocity_decomposition g h (w a) dbdt dcdt
      hg hindependent (hrealW a) (himaginaryW a)
  have hcenterV (a : Fin k) :
      v a - (normal + meanV • tangent) =
        (coeffV a - meanV) • tangent := by
    rw [hdecompV a]
    ext i
    simp [tangent]
    ring
  have hcenterW (a : Fin k) :
      w a - (normal + meanW • tangent) =
        (coeffW a - meanW) • tangent := by
    rw [hdecompW a]
    ext i
    simp [tangent]
    ring
  have hpair (a : Fin k) :
      dot3 (v a - (normal + meanV • tangent))
        (w a - (normal + meanW • tangent)) =
      (coeffV a - meanV) * (coeffW a - meanW) *
        normSq3 tangent := by
    rw [hcenterV a, hcenterW a]
    simp [dot3, normSq3, Pi.smul_apply]
    ring
  calc
    (∑ a, α a *
        dot3 (v a - (normal + meanV • tangent))
          (w a - (normal + meanW • tangent))) =
      ∑ a, α a *
        ((coeffV a - meanV) * (coeffW a - meanW) *
          normSq3 tangent) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hpair a]
    _ = normSq3 tangent *
        ∑ a, α a * (coeffV a - meanV) * (coeffW a - meanW) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          ring


/-- The weighted dispersion of an admissible finite nodal-velocity
ensemble about its normalized barycenter is exactly the squared
length of the common nodal tangent times the weighted variance of
the individual tangential coefficients. This combines the explicit
barycenter decomposition with the ensemble variance law, expressing
the dispersion directly around the observable ensemble mean.

**Assumptions:** a finite ensemble, arbitrary signed real weights
with nonzero total mass, nonzero linearly independent real and
imaginary gradients, and common differentiated nodal constraints
for every ensemble member. -/
theorem finiteNodalVelocity_normalized_barycenter_variance_identity
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      normSq3 (v a - (∑ b, (α b / (∑ c, α c)) • v b))) =
      normSq3 (cross3 g h) *
        ∑ a, α a *
          (finiteNodalTangentialCoefficient g h (v a) -
            (∑ b, α b *
              finiteNodalTangentialCoefficient g h (v b)) /
              (∑ b, α b)) ^ 2 := by
  have hbary :=
    finiteNodalVelocity_normalized_weighted_ensemble_decomposition
      g h v α dbdt dcdt hg hindependent hreal himaginary hmass
  have hvariance :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h v α dbdt dcdt hg hindependent hreal himaginary hmass
  rw [hbary]
  have hmean :
      (∑ a, (α a / (∑ b, α b)) *
        finiteNodalTangentialCoefficient g h (v a)) =
      (∑ a, α a *
        finiteNodalTangentialCoefficient g h (v a)) /
        (∑ a, α a) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hmean]
  exact hvariance

/-- With strictly positive ensemble weights, the centered nodal
velocity variance vanishes exactly when every admissible velocity has
the same tangential coefficient. Since the normal component is common,
this is also the condition that the entire finite ensemble consists
of one identical velocity.

**Assumptions:** a finite ensemble, strictly positive real weights,
nonzero total weight, nonzero linearly independent real and imaginary
gradients, and common differentiated nodal constraints. -/
theorem finiteNodalVelocity_weighted_ensemble_variance_zero_iff_constant
    {k : ℕ} (g h : Vec3) (v : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal : ∀ a, dot3 g (v a) = -dbdt)
    (himaginary : ∀ a, dot3 h (v a) = -dcdt)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      normSq3 (v a -
        (finiteNodalNormalVelocity g h dbdt dcdt +
          ((∑ b, α b *
              finiteNodalTangentialCoefficient g h (v b)) /
            (∑ b, α b)) • cross3 g h))) = 0 ↔
      ∀ a, finiteNodalTangentialCoefficient g h (v a) =
        (∑ b, α b *
            finiteNodalTangentialCoefficient g h (v b)) /
          (∑ b, α b) := by
  classical
  let coefficient := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let mean := (∑ a, α a * coefficient a) / (∑ a, α a)
  let tangent := cross3 g h
  have hT : tangent ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnormT : normSq3 tangent ≠ 0 := by
    intro hz
    exact hT ((normSq3_eq_zero_iff tangent).mp hz)
  have hvariance :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h v α dbdt dcdt hg hindependent hreal himaginary hmass
  dsimp [coefficient, mean, tangent] at hvariance
  change (∑ a, α a *
      normSq3 (v a -
        (finiteNodalNormalVelocity g h dbdt dcdt +
          ((∑ b, α b *
              finiteNodalTangentialCoefficient g h (v b)) /
            (∑ b, α b)) • cross3 g h))) = 0 ↔
      ∀ a, coefficient a = mean
  rw [hvariance]
  constructor
  · intro hzero
    have hsum :
        (∑ a, α a * (coefficient a - mean) ^ 2) = 0 := by
      exact (mul_eq_zero.mp hzero).resolve_left hnormT
    have hterms : ∀ a, α a * (coefficient a - mean) ^ 2 = 0 := by
      have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ α a * (coefficient a - mean) ^ 2 := by
        intro a ha
        exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
      have hzeroTerms :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
      intro a
      exact hzeroTerms a (Finset.mem_univ a)
    intro a
    have hsq : (coefficient a - mean) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (hterms a) with hα | hsq
      · exact False.elim ((ne_of_gt (hpositive a)) hα)
      · exact hsq
    nlinarith [sq_eq_zero_iff.mp hsq]
  · intro hall
    have hsum : (∑ a, α a * (coefficient a - mean) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hall a]
    rw [hsum, mul_zero]


/-- Finite weighted cross-covariance is invariant under independent
constant translations of its two scalar profiles. The offsets may
differ, and the real weights may have either sign; only nonzero total
mass is required. This isolates the translation symmetry underlying
the centered tangential-coefficient covariance of admissible nodal
velocity ensembles.

**Assumptions:** a finite index type, arbitrary real profiles and
weights, two arbitrary real offsets, and nonzero total weight. -/
theorem finiteWeightedCrossCovariance_independent_translation_invariant
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((c a + r) -
        (∑ b, α b * (c b + r)) / (∑ b, α b)) *
      ((d a + s) -
        (∑ b, α b * (d b + s)) / (∑ b, α b))) =
    ∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) := by
  classical
  let mass := ∑ a, α a
  have hmeanC :
      (∑ a, α a * (c a + r)) / mass =
        (∑ a, α a * c a) / mass + r := by
    calc
      (∑ a, α a * (c a + r)) / mass =
          ((∑ a, α a * c a) + mass * r) / mass := by
            congr 1
            calc
              (∑ a, α a * (c a + r)) =
                  ∑ a, (α a * c a + α a * r) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = (∑ a, α a * c a) + mass * r := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ a, α a * c a) / mass + r := by
            field_simp [hmass]
            <;> ring
  have hmeanD :
      (∑ a, α a * (d a + s)) / mass =
        (∑ a, α a * d a) / mass + s := by
    calc
      (∑ a, α a * (d a + s)) / mass =
          ((∑ a, α a * d a) + mass * s) / mass := by
            congr 1
            calc
              (∑ a, α a * (d a + s)) =
                  ∑ a, (α a * d a + α a * s) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = (∑ a, α a * d a) + mass * s := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ a, α a * d a) / mass + s := by
            field_simp [hmass]
            <;> ring
  simp only [mass] at hmeanC hmeanD ⊢
  rw [hmeanC, hmeanD]
  apply Finset.sum_congr rfl
  intro a ha
  ring



/-- Weighted cross-covariance transforms by the product of the two
independent scale factors under separate affine changes of its scalar
profiles. Translation offsets disappear after centering, while each
profile's scale contributes linearly. The weights may have either
sign; only nonzero total mass is required.

**Assumptions:** a finite index type, arbitrary real profiles and
weights, independent real scale factors and translation offsets, and
nonzero total weight. -/
theorem finiteWeightedCrossCovariance_independent_affine_covariant
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((p * c a + r) -
        (∑ b, α b * (p * c b + r)) / (∑ b, α b)) *
      ((q * d a + s) -
        (∑ b, α b * (q * d b + s)) / (∑ b, α b))) =
      (p * q) *
        ∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (d a - (∑ b, α b * d b) / (∑ b, α b)) := by
  classical
  let mass := ∑ a, α a
  have hmeanC :
      (∑ a, α a * (p * c a + r)) / mass =
        p * ((∑ a, α a * c a) / mass) + r := by
    calc
      (∑ a, α a * (p * c a + r)) / mass =
          (p * (∑ a, α a * c a) + mass * r) / mass := by
            congr 1
            calc
              (∑ a, α a * (p * c a + r)) =
                  ∑ a, (p * (α a * c a) + α a * r) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = p * (∑ a, α a * c a) + mass * r := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                      ← Finset.sum_mul]
      _ = p * ((∑ a, α a * c a) / mass) + r := by
            field_simp [hmass]
            <;> ring
  have hmeanD :
      (∑ a, α a * (q * d a + s)) / mass =
        q * ((∑ a, α a * d a) / mass) + s := by
    calc
      (∑ a, α a * (q * d a + s)) / mass =
          (q * (∑ a, α a * d a) + mass * s) / mass := by
            congr 1
            calc
              (∑ a, α a * (q * d a + s)) =
                  ∑ a, (q * (α a * d a) + α a * s) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = q * (∑ a, α a * d a) + mass * s := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                      ← Finset.sum_mul]
      _ = q * ((∑ a, α a * d a) / mass) + s := by
            field_simp [hmass]
            <;> ring
  simp only [mass] at hmeanC hmeanD ⊢
  rw [hmeanC, hmeanD]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring


/-- The centered finite weighted cross-covariance equals the raw
weighted mixed moment minus the product of the two weighted means,
scaled by the total mass. This identity converts between centered
ensemble statistics and directly accumulated finite moments, and
holds for signed weights as well as positive weights.

**Assumptions:** a finite index type, arbitrary real profiles and
weights, and nonzero total weight. No positivity assumption is needed.
-/
theorem finiteWeightedCrossCovariance_centered_eq_raw_moment
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) =
      (∑ a, α a * c a * d a) -
        ((∑ a, α a * c a) * (∑ a, α a * d a)) /
          (∑ a, α a) := by
  classical
  let mass : ℝ := ∑ a, α a
  let meanC : ℝ := (∑ a, α a * c a) / mass
  let meanD : ℝ := (∑ a, α a * d a) / mass
  have hmassC : (∑ a, α a * c a) = mass * meanC := by
    dsimp [meanC]
    field_simp [hmass]
  have hmassD : (∑ a, α a * d a) = mass * meanD := by
    dsimp [meanD]
    field_simp [hmass]
  have hcenterC :
      (∑ a, α a * (c a - meanC)) = 0 := by
    calc
      (∑ a, α a * (c a - meanC)) =
          (∑ a, α a * c a) - mass * meanC := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_mul]
      _ = 0 := by rw [hmassC]; ring
  have hcenterD :
      (∑ a, α a * (d a - meanD)) = 0 := by
    calc
      (∑ a, α a * (d a - meanD)) =
          (∑ a, α a * d a) - mass * meanD := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_mul]
      _ = 0 := by rw [hmassD]; ring
  have hexpanded :
      (∑ a, α a * (c a - meanC) * (d a - meanD)) =
        (∑ a, α a * c a * d a) -
          meanD * (∑ a, α a * c a) -
          meanC * (∑ a, α a * d a) +
          meanC * meanD * mass := by
    calc
      (∑ a, α a * (c a - meanC) * (d a - meanD)) =
          ∑ a, (α a * c a * d a -
            (α a * c a) * meanD -
            (α a * meanC) * d a +
            (α a * meanC) * meanD) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = (∑ a, α a * c a * d a) -
            meanD * (∑ a, α a * c a) -
            meanC * (∑ a, α a * d a) +
            meanC * meanD * mass := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have h0 : (∑ x, α x * c x * meanD) =
                  meanD * (∑ a, α a * c a) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro a ha
                ring
              have h1 : (∑ x, α x * meanC * d x) =
                  meanC * (∑ a, α a * d a) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro a ha
                ring
              have h2 : (∑ x, α x * meanC * meanD) =
                  meanC * meanD * mass := by
                simp_rw [show ∀ x, α x * meanC * meanD =
                    α x * (meanC * meanD) from fun x => by ring]
                rw [← Finset.sum_mul]
                dsimp only [mass]
                ring
              rw [h0, h1, h2]
  dsimp [mass, meanC, meanD] at hmassC hmassD hcenterC hcenterD hexpanded ⊢
  rw [hexpanded, hmassC, hmassD]
  field_simp [hmass]
  <;> ring


/-- Finite weighted cross-covariance is additive in its first profile.
The identity holds for arbitrary real weights, including signed
weights, provided the total mass is nonzero. It is the first-variable
linearity law for the centered finite ensemble pairing.

**Assumptions:** a finite index type, three arbitrary real profiles,
arbitrary real weights, and nonzero total weight. -/
theorem finiteWeightedCrossCovariance_additive_left
    {k : ℕ} (c e d : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((c a + e a) -
        (∑ b, α b * (c b + e b)) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) =
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) +
      (∑ a, α a *
        (e a - (∑ b, α b * e b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) := by
  classical
  rw [finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := fun a => c a + e a) (d := d) (α := α) hmass,
    finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := c) (d := d) (α := α) hmass,
    finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := e) (d := d) (α := α) hmass]
  field_simp [hmass]
  have h1 : (∑ a, α a * (c a + e a) * d a) =
      (∑ a, α a * c a * d a) + (∑ a, α a * e a * d a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have h2 : (∑ a, α a * (c a + e a)) =
      (∑ a, α a * c a) + (∑ a, α a * e a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [h1, h2]
  ring



/-- The finite weighted cross-covariance is symmetric in its two
scalar profiles. This symmetry holds for arbitrary signed real weights;
the only nondegeneracy condition is nonzero total mass.

**Assumptions:** a finite index type, two arbitrary real profiles,
arbitrary real weights, and nonzero total weight. -/
theorem finiteWeightedCrossCovariance_symmetric
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) =
    (∑ a, α a *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) *
      (c a - (∑ b, α b * c b) / (∑ b, α b))) := by
  classical
  rw [finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := c) (d := d) (α := α) hmass,
    finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := d) (d := c) (α := α) hmass]
  have hsum : (∑ a, α a * c a * d a) = (∑ a, α a * d a * c a) := by
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsum]
  ring



/-- The self cross-covariance of a finite real profile is nonnegative
when every ensemble weight is strictly positive. In particular, the
centered weighted quadratic moment is positive semidefinite even
without any restriction on the profile values.

**Assumptions:** a finite index type, an arbitrary real profile,
strictly positive real weights, and nonzero total weight. -/
theorem finiteWeightedCrossCovariance_self_nonnegative
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    0 ≤ ∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) := by
  classical
  apply Finset.sum_nonneg
  intro a ha
  have h := mul_nonneg (le_of_lt (hpositive a))
    (sq_nonneg (c a - (∑ b, α b * c b) / (∑ b, α b)))
  convert h using 1
  ring



/-- A finite weighted Cauchy--Schwarz inequality for a strictly
positive ensemble measure. The determinant of the weighted zeroth
and second moments dominates the square of the weighted first moment.

**Assumptions:** a finite index type, an arbitrary real profile,
strictly positive real weights, and nonzero total weight. -/
theorem finiteWeightedCauchySchwarz_of_positive_weights
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    0 ≤ (∑ a, α a) * (∑ a, α a * c a * c a) -
      (∑ a, α a * c a) ^ 2 := by
  classical
  have hmass_nonneg : 0 ≤ ∑ a, α a := by
    apply Finset.sum_nonneg
    intro a ha
    exact le_of_lt (hpositive a)
  have hmass_pos : 0 < ∑ a, α a :=
    lt_of_le_of_ne hmass_nonneg (Ne.symm hmass)
  have hcov :
      0 ≤ ∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) :=
    finiteWeightedCrossCovariance_self_nonnegative
      (c := c) (α := α) hpositive hmass
  rw [finiteWeightedCrossCovariance_centered_eq_raw_moment
    (c := c) (d := c) (α := α) hmass] at hcov
  have hscaled := mul_nonneg (le_of_lt hmass_pos) hcov
  convert hscaled using 1
  field_simp [hmass]
  <;> ring



/-- Equality in the finite positive-weight Cauchy--Schwarz moment
inequality holds exactly for constant profiles. Thus the weighted
moment Gram determinant detects whether the ensemble has any
variation.

**Assumptions:** a finite index type, a real profile, strictly
positive real weights, and nonzero total weight. -/
theorem finiteWeightedCauchySchwarz_equality_iff_constant
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a) * (∑ a, α a * c a * c a) -
        (∑ a, α a * c a) ^ 2 = 0 ↔
      ∀ a, c a = (∑ b, α b * c b) / (∑ b, α b) := by
  classical
  let mass : ℝ := ∑ a, α a
  let mean : ℝ := (∑ a, α a * c a) / mass
  let variance : ℝ := ∑ a, α a * (c a - mean) ^ 2
  have hmass_pos : 0 < mass := by
    dsimp [mass]
    apply lt_of_le_of_ne
    · apply Finset.sum_nonneg
      intro a ha
      exact le_of_lt (hpositive a)
    · exact Ne.symm hmass
  have hvariance :
      variance =
        (∑ a, α a * c a * c a) -
          (∑ a, α a * c a) * (∑ a, α a * c a) / mass := by
    dsimp [variance, mean, mass]
    rw [show (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) =
        ∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) from
      Finset.sum_congr rfl (fun a _ => by ring),
      finiteWeightedCrossCovariance_centered_eq_raw_moment
        (c := c) (d := c) (α := α) hmass]
  have hdet :
      mass * variance =
        mass * (∑ a, α a * c a * c a) -
          (∑ a, α a * c a) ^ 2 := by
    rw [hvariance]
    dsimp [mass]
    field_simp [hmass]
    <;> ring
  constructor
  · intro hz
    have hv : variance = 0 := by
      have hm : mass * variance = 0 := by
        rw [hdet]
        exact hz
      exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hmass_pos)
    have hterms :
        ∀ a, α a * (c a - mean) ^ 2 = 0 := by
      have hnonneg :
          ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ α a * (c a - mean) ^ 2 := by
        intro a ha
        exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hv
      intro a
      exact hzero a (Finset.mem_univ a)
    intro a
    have hsq : (c a - mean) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (hterms a) with hα | hsq
      · exact False.elim ((ne_of_gt (hpositive a)) hα)
      · exact hsq
    have heq : c a - mean = 0 := (sq_eq_zero_iff.mp hsq)
    dsimp [mean, mass] at heq ⊢
    linarith
  · intro hall
    have hv : variance = 0 := by
      dsimp [variance]
      apply Finset.sum_eq_zero
      intro a ha
      simp [mean, mass, hall a]
    have hz : mass * variance = 0 := by rw [hv, mul_zero]
    rw [hdet] at hz
    exact hz



/-- Cauchy--Schwarz inequality for the centered finite weighted
cross-covariance of two independent scalar profiles. The square of
their covariance is bounded by the product of their two weighted
variances. This is the positive-semidefiniteness condition for the
full two-profile covariance Gram matrix, rather than only its
one-profile diagonal case.

**Assumptions:** a finite index type, arbitrary real profiles, and
strictly positive real weights. -/
theorem finiteWeightedCrossCovariance_cauchy_schwarz
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 ≤
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
    (∑ a, α a *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) := by
  classical
  let x : Fin k → ℝ :=
    fun a => c a - (∑ b, α b * c b) / (∑ b, α b)
  let y : Fin k → ℝ :=
    fun a => d a - (∑ b, α b * d b) / (∑ b, α b)
  let A : ℝ := ∑ a, α a * (x a) ^ 2
  let B : ℝ := ∑ a, α a * x a * y a
  let C : ℝ := ∑ a, α a * (y a) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg (x a))
  have hC : 0 ≤ C := by
    dsimp [C]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg (y a))
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hsum : 0 ≤ ∑ a, α a * (x a + t * y a) ^ 2 := by
      apply Finset.sum_nonneg
      intro a ha
      exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
    have hexpand :
        (∑ a, α a * (x a + t * y a) ^ 2) =
          A + 2 * t * B + t ^ 2 * C := by
      dsimp [A, B, C]
      calc
        (∑ a, α a * (x a + t * y a) ^ 2) =
            ∑ a, (α a * x a ^ 2 +
              2 * t * (α a * x a * y a) +
              t ^ 2 * (α a * y a ^ 2)) := by
                apply Finset.sum_congr rfl
                intro a ha
                ring
        _ = (∑ a, α a * x a ^ 2) +
              2 * t * (∑ a, α a * x a * y a) +
              t ^ 2 * (∑ a, α a * y a ^ 2) := by
                simp only [Finset.sum_add_distrib]
                rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand] at hsum
    exact hsum
  have hBC : B ^ 2 ≤ A * C := by
    by_cases hCpos : 0 < C
    · have htest := hquad (-B / C)
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hscaled : 0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
        mul_nonneg htest (le_of_lt hCpos)
      have heq : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C =
          A * C - B ^ 2 := by
        field_simp
        ring
      rw [heq] at hscaled
      linarith
    · have hCzero : C = 0 :=
        le_antisymm (le_of_not_gt hCpos) hC
      have hterms : ∀ a, α a * (y a) ^ 2 = 0 := by
        have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ α a * (y a) ^ 2 := by
          intro a ha
          exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg (y a))
        have hzero :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hCzero
        intro a
        exact hzero a (Finset.mem_univ a)
      have hyzero : ∀ a, y a = 0 := by
        intro a
        rcases mul_eq_zero.mp (hterms a) with ha | hsq
        · exact False.elim ((ne_of_gt (hpositive a)) ha)
        · exact (sq_eq_zero_iff.mp hsq)
      have hBzero : B = 0 := by
        dsimp [B]
        apply Finset.sum_eq_zero
        intro a ha
        simp [hyzero a]
      rw [hBzero, hCzero]
      simp
  change B ^ 2 ≤ A * C
  exact hBC



/-- Equality in the finite positive-weight covariance Cauchy--Schwarz
inequality occurs exactly when the two centered profiles are linearly
dependent. This includes either profile being identically zero and
characterizes degeneracy of the two-profile weighted covariance Gram
matrix.

**Assumptions:** a finite index type, two arbitrary real profiles,
and strictly positive real weights. -/
theorem finiteWeightedCrossCovariance_cauchy_schwarz_eq_iff_dependent
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 =
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
    (∑ a, α a *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) ↔
    (∃ r : ℝ, ∀ a,
      c a - (∑ b, α b * c b) / (∑ b, α b) =
        r * (d a - (∑ b, α b * d b) / (∑ b, α b))) ∨
    (∃ r : ℝ, ∀ a,
      d a - (∑ b, α b * d b) / (∑ b, α b) =
        r * (c a - (∑ b, α b * c b) / (∑ b, α b))) := by
  classical
  let x : Fin k → ℝ := fun a =>
    c a - (∑ b, α b * c b) / (∑ b, α b)
  let y : Fin k → ℝ := fun a =>
    d a - (∑ b, α b * d b) / (∑ b, α b)
  let A : ℝ := ∑ a, α a * (x a) ^ 2
  let B : ℝ := ∑ a, α a * x a * y a
  let C : ℝ := ∑ a, α a * (y a) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg (x a))
  have hC : 0 ≤ C := by
    dsimp [C]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg (y a))
  constructor
  · intro heq
    have hdet : B ^ 2 = A * C := by
      simpa [A, B, C, x, y] using heq
    by_cases hAzero : A = 0
    · left
      have hterms : ∀ a, α a * (x a) ^ 2 = 0 := by
        have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ α a * (x a) ^ 2 := by
          intro a ha
          exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
        intro a
        exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hAzero a (Finset.mem_univ a)
      refine ⟨0, ?_⟩
      intro a
      have hs : (x a) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (hterms a) with hα | hs
        · exact False.elim ((ne_of_gt (hpositive a)) hα)
        · exact hs
      have hx : x a = 0 := sq_eq_zero_iff.mp hs
      dsimp [x] at hx
      simp [hx]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
      by_cases hCzero : C = 0
      · right
        have hterms : ∀ a, α a * (y a) ^ 2 = 0 := by
          have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
              0 ≤ α a * (y a) ^ 2 := by
            intro a ha
            exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
          intro a
          exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hCzero a (Finset.mem_univ a)
        refine ⟨0, ?_⟩
        intro a
        have hs : (y a) ^ 2 = 0 := by
          rcases mul_eq_zero.mp (hterms a) with hα | hs
          · exact False.elim ((ne_of_gt (hpositive a)) hα)
          · exact hs
        have hy : y a = 0 := sq_eq_zero_iff.mp hs
        dsimp [y] at hy
        simp [hy]
      · left
        have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCzero)
        let t : ℝ := -B / C
        have hpoly : A + 2 * t * B + t ^ 2 * C = 0 := by
          dsimp [t]
          field_simp [ne_of_gt hCpos]
          nlinarith [hdet]
        have hexpand :
            (∑ a, α a * (x a + t * y a) ^ 2) =
              A + 2 * t * B + t ^ 2 * C := by
          dsimp [A, B, C]
          calc
            (∑ a, α a * (x a + t * y a) ^ 2) =
                ∑ a, (α a * x a ^ 2 +
                  2 * t * (α a * x a * y a) +
                  t ^ 2 * (α a * y a ^ 2)) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
            _ = (∑ a, α a * x a ^ 2) +
                  2 * t * (∑ a, α a * x a * y a) +
                  t ^ 2 * (∑ a, α a * y a ^ 2) := by
                    simp only [Finset.sum_add_distrib]
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsumzero : ∑ a, α a * (x a + t * y a) ^ 2 = 0 := by
          calc
            _ = A + 2 * t * B + t ^ 2 * C := hexpand
            _ = 0 := hpoly
        have hterms : ∀ a, α a * (x a + t * y a) ^ 2 = 0 := by
          have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
              0 ≤ α a * (x a + t * y a) ^ 2 := by
            intro a ha
            exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)
          intro a
          exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsumzero a (Finset.mem_univ a)
        refine ⟨-t, ?_⟩
        intro a
        have hs : (x a + t * y a) ^ 2 = 0 := by
          rcases mul_eq_zero.mp (hterms a) with hα | hs
          · exact False.elim ((ne_of_gt (hpositive a)) hα)
          · exact hs
        have hz : x a + t * y a = 0 := sq_eq_zero_iff.mp hs
        dsimp [x, y] at hz
        linarith
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · change B ^ 2 = A * C
      have hx : ∀ a, x a = r * y a := hr
      have hAeq : A = r ^ 2 * C := by
        dsimp [A, C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hx a]
        ring
      have hBeq : B = r * C := by
        dsimp [B, C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hx a]
        ring
      rw [hAeq, hBeq]
      ring
    · change B ^ 2 = A * C
      have hy : ∀ a, y a = r * x a := hr
      have hBeq : B = r * A := by
        dsimp [A, B]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hy a]
        ring
      have hCeq : C = r ^ 2 * A := by
        dsimp [C, A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hy a]
        ring
      rw [hBeq, hCeq]
      ring


/-- The weighted covariance of two independently mixed finite
profiles is the corresponding bilinear combination of the four
entries of their covariance matrix. This is the finite two-profile
covariance congruence law: arbitrary real mixing coefficients act on
the covariance matrix from its two sides.

**Assumptions:** a finite index type, two real profiles, arbitrary
real weights with nonzero total mass, and four real mixing
coefficients. -/
theorem finiteWeightedCrossCovariance_two_profile_mixing
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((p * c a + q * d a) -
        (∑ b, α b * (p * c b + q * d b)) / (∑ b, α b)) *
      ((r * c a + s * d a) -
        (∑ b, α b * (r * c b + s * d b)) / (∑ b, α b))) =
      p * r *
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (c a - (∑ b, α b * c b) / (∑ b, α b))) +
      p * s *
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (d a - (∑ b, α b * d b) / (∑ b, α b))) +
      q * r *
        (∑ a, α a *
          (d a - (∑ b, α b * d b) / (∑ b, α b)) *
          (c a - (∑ b, α b * c b) / (∑ b, α b))) +
      q * s *
        (∑ a, α a *
          (d a - (∑ b, α b * d b) / (∑ b, α b)) *
          (d a - (∑ b, α b * d b) / (∑ b, α b))) := by
  classical
  let mass : ℝ := ∑ a, α a
  have hmean₁ :
      (∑ a, α a * (p * c a + q * d a)) / mass =
        p * ((∑ a, α a * c a) / mass) +
          q * ((∑ a, α a * d a) / mass) := by
    calc
      (∑ a, α a * (p * c a + q * d a)) / mass =
          (p * (∑ a, α a * c a) +
            q * (∑ a, α a * d a)) / mass := by
              congr 1
              calc
                (∑ a, α a * (p * c a + q * d a)) =
                    ∑ a, (p * (α a * c a) + q * (α a * d a)) := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      ring
                _ = p * (∑ a, α a * c a) +
                      q * (∑ a, α a * d a) := by
                        rw [Finset.sum_add_distrib,
                          ← Finset.mul_sum, ← Finset.mul_sum]
      _ = p * ((∑ a, α a * c a) / mass) +
            q * ((∑ a, α a * d a) / mass) := by
              field_simp [hmass]
              <;> ring
  have hmean₂ :
      (∑ a, α a * (r * c a + s * d a)) / mass =
        r * ((∑ a, α a * c a) / mass) +
          s * ((∑ a, α a * d a) / mass) := by
    calc
      (∑ a, α a * (r * c a + s * d a)) / mass =
          (r * (∑ a, α a * c a) +
            s * (∑ a, α a * d a)) / mass := by
              congr 1
              calc
                (∑ a, α a * (r * c a + s * d a)) =
                    ∑ a, (r * (α a * c a) + s * (α a * d a)) := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      ring
                _ = r * (∑ a, α a * c a) +
                      s * (∑ a, α a * d a) := by
                        rw [Finset.sum_add_distrib,
                          ← Finset.mul_sum, ← Finset.mul_sum]
      _ = r * ((∑ a, α a * c a) / mass) +
            s * ((∑ a, α a * d a) / mass) := by
              field_simp [hmass]
              <;> ring
  simp only [mass] at hmean₁ hmean₂ ⊢
  rw [hmean₁, hmean₂]
  calc
    (∑ a, α a *
        (p * c a + q * d a -
          (p * ((∑ b, α b * c b) / (∑ b, α b)) +
            q * ((∑ b, α b * d b) / (∑ b, α b))) ) *
        (r * c a + s * d a -
          (r * ((∑ b, α b * c b) / (∑ b, α b)) +
            s * ((∑ b, α b * d b) / (∑ b, α b))))) =
      ∑ a, (p * r *
          (α a *
            (c a - (∑ b, α b * c b) / (∑ b, α b)) *
            (c a - (∑ b, α b * c b) / (∑ b, α b))) +
        p * s *
          (α a *
            (c a - (∑ b, α b * c b) / (∑ b, α b)) *
            (d a - (∑ b, α b * d b) / (∑ b, α b))) +
        q * r *
          (α a *
            (d a - (∑ b, α b * d b) / (∑ b, α b)) *
            (c a - (∑ b, α b * c b) / (∑ b, α b))) +
        q * s *
          (α a *
            (d a - (∑ b, α b * d b) / (∑ b, α b)) *
            (d a - (∑ b, α b * d b) / (∑ b, α b)))) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
    _ = (∑ a, p * r *
            (α a *
              (c a - (∑ b, α b * c b) / (∑ b, α b)) *
              (c a - (∑ b, α b * c b) / (∑ b, α b)))) +
        (∑ a, p * s *
            (α a *
              (c a - (∑ b, α b * c b) / (∑ b, α b)) *
              (d a - (∑ b, α b * d b) / (∑ b, α b)))) +
        (∑ a, q * r *
            (α a *
              (d a - (∑ b, α b * d b) / (∑ b, α b)) *
              (c a - (∑ b, α b * c b) / (∑ b, α b)))) +
        (∑ a, q * s *
            (α a *
              (d a - (∑ b, α b * d b) / (∑ b, α b)) *
              (d a - (∑ b, α b * d b) / (∑ b, α b)))) := by
                simp only [Finset.sum_add_distrib]
    _ = p * r *
          (∑ a, α a *
            (c a - (∑ b, α b * c b) / (∑ b, α b)) *
            (c a - (∑ b, α b * c b) / (∑ b, α b))) +
        p * s *
          (∑ a, α a *
            (c a - (∑ b, α b * c b) / (∑ b, α b)) *
            (d a - (∑ b, α b * d b) / (∑ b, α b))) +
        q * r *
          (∑ a, α a *
            (d a - (∑ b, α b * d b) / (∑ b, α b)) *
            (c a - (∑ b, α b * c b) / (∑ b, α b))) +
        q * s *
          (∑ a, α a *
            (d a - (∑ b, α b * d b) / (∑ b, α b)) *
            (d a - (∑ b, α b * d b) / (∑ b, α b))) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum]



/-- The determinant of the two-profile weighted covariance Gram
matrix scales by the square of the determinant of an arbitrary
two-dimensional linear mixing. Thus invertible mixing preserves
whether the centered profile pair is covariance-degenerate, while
the magnitude of its Gram determinant changes by the exact area
scaling factor.

**Assumptions:** a finite index type, two real profiles, arbitrary
real weights with nonzero total mass, and four arbitrary real mixing
coefficients. No positivity assumption is needed. -/
theorem finiteWeightedCrossCovariance_mixing_determinant_scaling
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     cov (fun a => p * c a + q * d a) (fun a => p * c a + q * d a) *
       cov (fun a => r * c a + s * d a) (fun a => r * c a + s * d a) -
       cov (fun a => p * c a + q * d a) (fun a => r * c a + s * d a) *
       cov (fun a => r * c a + s * d a) (fun a => p * c a + q * d a) =
     (p * s - q * r) ^ 2 *
       (cov c c * cov d d - cov c d * cov d c)) := by
  classical
  intro cov
  have h11 := finiteWeightedCrossCovariance_two_profile_mixing
    c d α p q p q hmass
  have h12 := finiteWeightedCrossCovariance_two_profile_mixing
    c d α p q r s hmass
  have h22 := finiteWeightedCrossCovariance_two_profile_mixing
    c d α r s r s hmass
  have h21 := finiteWeightedCrossCovariance_two_profile_mixing
    c d α r s p q hmass
  have hdc : cov d c = cov c d := by
    dsimp [cov]
    exact finiteWeightedCrossCovariance_symmetric d c α hmass
  have h11' : cov (fun a => p * c a + q * d a)
      (fun a => p * c a + q * d a) =
      p * p * cov c c + p * q * cov c d +
        q * p * cov d c + q * q * cov d d := by
    simpa [cov] using h11
  have h12' : cov (fun a => p * c a + q * d a)
      (fun a => r * c a + s * d a) =
      p * r * cov c c + p * s * cov c d +
        q * r * cov d c + q * s * cov d d := by
    simpa [cov] using h12
  have h21' : cov (fun a => r * c a + s * d a)
      (fun a => p * c a + q * d a) =
      r * p * cov c c + r * q * cov c d +
        s * p * cov d c + s * q * cov d d := by
    simpa [cov] using h21
  have h22' : cov (fun a => r * c a + s * d a)
      (fun a => r * c a + s * d a) =
      r * r * cov c c + r * s * cov c d +
        s * r * cov d c + s * s * cov d d := by
    simpa [cov] using h22
  rw [h11', h12', h21', h22', hdc]
  ring


/--
The determinant of the weighted covariance Gram matrix is covariant
under independent affine transformations of the two finite profiles.
The translation offsets disappear after centering, and the two
independent scale factors contribute their product squared. This
extends the linear-mixing determinant law to the full independent
affine action on the two profile coordinates.

**Assumptions:** a finite index type, two arbitrary real profiles,
arbitrary real weights with nonzero total mass, and independent real
scale factors and translation offsets. No positivity assumption on
the weights is required.
-/
theorem finiteWeightedCrossCovariance_independent_affine_determinant_scaling
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     cov (fun a => p * c a + r) (fun a => p * c a + r) *
       cov (fun a => q * d a + s) (fun a => q * d a + s) -
       cov (fun a => p * c a + r) (fun a => q * d a + s) *
       cov (fun a => q * d a + s) (fun a => p * c a + r) =
     (p * q) ^ 2 * (cov c c * cov d d - cov c d * cov d c)) := by
  classical
  intro cov
  have hcc := finiteWeightedCrossCovariance_independent_affine_covariant
    c c α p p r r hmass
  have hdd := finiteWeightedCrossCovariance_independent_affine_covariant
    d d α q q s s hmass
  have hcd := finiteWeightedCrossCovariance_independent_affine_covariant
    c d α p q r s hmass
  have hdc := finiteWeightedCrossCovariance_independent_affine_covariant
    d c α q p s r hmass
  have hcc' : cov (fun a => p * c a + r) (fun a => p * c a + r) =
      (p * p) * cov c c := by
    simpa [cov] using hcc
  have hdd' : cov (fun a => q * d a + s) (fun a => q * d a + s) =
      (q * q) * cov d d := by
    simpa [cov] using hdd
  have hcd' : cov (fun a => p * c a + r) (fun a => q * d a + s) =
      (p * q) * cov c d := by
    simpa [cov] using hcd
  have hdc' : cov (fun a => q * d a + s) (fun a => p * c a + r) =
      (q * p) * cov d c := by
    simpa [cov] using hdc
  rw [hcc', hdd', hcd', hdc']
  ring


/-- The weighted covariance Gram determinant is strictly positive
exactly when the two centered finite profiles are linearly independent.
Together with the finite Cauchy--Schwarz inequality, this gives a
nondegeneracy criterion for the two-profile covariance matrix: its
determinant vanishes precisely when one centered profile is a scalar
multiple of the other (including the zero-profile cases).

**Assumptions:** a finite index type, two arbitrary real profiles,
and strictly positive real weights. -/
theorem finiteWeightedCrossCovariance_gram_determinant_pos_iff_centered_independent
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hpositive : ∀ a, 0 < α a) :
    (let x : Fin k → ℝ := fun a =>
      c a - (∑ b, α b * c b) / (∑ b, α b)
     let y : Fin k → ℝ := fun a =>
      d a - (∑ b, α b * d b) / (∑ b, α b)
     0 < (∑ a, α a * (x a) ^ 2) *
         (∑ a, α a * (y a) ^ 2) -
       (∑ a, α a * x a * y a) ^ 2) ↔
    (let x : Fin k → ℝ := fun a =>
      c a - (∑ b, α b * c b) / (∑ b, α b)
     let y : Fin k → ℝ := fun a =>
      d a - (∑ b, α b * d b) / (∑ b, α b)
     ¬ ((∃ r : ℝ, ∀ a, x a = r * y a) ∨
        (∃ r : ℝ, ∀ a, y a = r * x a))) := by
  classical
  dsimp only
  have hcs := finiteWeightedCrossCovariance_cauchy_schwarz
    c d α hpositive
  have heq := finiteWeightedCrossCovariance_cauchy_schwarz_eq_iff_dependent
    c d α hpositive
  constructor
  · intro h hdep
    have heq' := heq.mpr hdep
    linarith
  · intro hnot
    have hne :
        (∑ a, α a * (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
          (∑ a, α a * (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) -
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 ≠ 0 := by
      intro hz
      apply hnot
      apply heq.mp
      nlinarith [hz]
    exact lt_of_le_of_ne (by linarith [hcs]) (Ne.symm hne)


/-- An invertible two-profile mixing preserves strict positivity of
the weighted covariance Gram determinant, and a singular mixing
destroys it. Thus, when the original centered profiles are
nondegenerate, the mixed pair is nondegenerate exactly when the
two-dimensional mixing matrix is invertible.

**Assumptions:** a finite index type, two real profiles, real weights
with nonzero total mass, and a strictly positive original covariance
Gram determinant. -/
theorem finiteWeightedCrossCovariance_mixing_preserves_nonzero_gram_iff
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s : ℝ) (hmass : (∑ a, α a) ≠ 0)
    (hbase :
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
      (∑ a, α a *
        (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) -
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) *
      (∑ a, α a *
        (d a - (∑ b, α b * d b) / (∑ b, α b)) *
        (c a - (∑ b, α b * c b) / (∑ b, α b))) > 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     cov (fun a => p * c a + q * d a)
       (fun a => p * c a + q * d a) *
       cov (fun a => r * c a + s * d a)
       (fun a => r * c a + s * d a) -
       cov (fun a => p * c a + q * d a)
       (fun a => r * c a + s * d a) *
       cov (fun a => r * c a + s * d a)
       (fun a => p * c a + q * d a) > 0) ↔
      p * s - q * r ≠ 0 := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ a, α a *
      (x a - (∑ b, α b * x b) / (∑ b, α b)) *
      (y a - (∑ b, α b * y b) / (∑ b, α b))
  show (cov (fun a => p * c a + q * d a)
        (fun a => p * c a + q * d a) *
      cov (fun a => r * c a + s * d a)
        (fun a => r * c a + s * d a) -
      cov (fun a => p * c a + q * d a)
        (fun a => r * c a + s * d a) *
      cov (fun a => r * c a + s * d a)
        (fun a => p * c a + q * d a) > 0) ↔
    p * s - q * r ≠ 0
  have hbase' :
      cov c c * cov d d - cov c d * cov d c > 0 := by
    have hcc : cov c c =
        ∑ a, α a * (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2 := by
      dsimp [cov]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    have hdd : cov d d =
        ∑ a, α a * (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2 := by
      dsimp [cov]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hcc, hdd]
    exact hbase
  have hscale := finiteWeightedCrossCovariance_mixing_determinant_scaling
    c d α p q r s hmass
  rw [hscale]
  constructor
  · intro h hz
    simp [hz] at h
  · intro hdet
    exact mul_pos (sq_pos_of_ne_zero hdet) hbase'



/-- The weighted covariance Gram determinant obeys the full affine
two-profile mixing law: arbitrary linear mixing of the two profiles,
followed by independent translations of the resulting coordinates,
changes the determinant only by the square of the mixing determinant.
This combines the linear mixing law with translation invariance and
covers every affine transformation of the two-dimensional profile
pair.

**Assumptions:** a finite index type, two arbitrary real profiles,
arbitrary real weights with nonzero total mass, four arbitrary real
mixing coefficients, and two arbitrary translation offsets. No
positivity assumption on the weights is required. -/
theorem finiteWeightedCrossCovariance_affine_mixing_determinant_scaling
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     cov (fun a => p * c a + q * d a + u)
       (fun a => p * c a + q * d a + u) *
       cov (fun a => r * c a + s * d a + v)
       (fun a => r * c a + s * d a + v) -
       cov (fun a => p * c a + q * d a + u)
       (fun a => r * c a + s * d a + v) *
       cov (fun a => r * c a + s * d a + v)
       (fun a => p * c a + q * d a + u) =
     (p * s - q * r) ^ 2 *
       (cov c c * cov d d - cov c d * cov d c)) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ a, α a *
      (x a - (∑ b, α b * x b) / (∑ b, α b)) *
      (y a - (∑ b, α b * y b) / (∑ b, α b))
  let x : Fin k → ℝ := fun a => p * c a + q * d a
  let y : Fin k → ℝ := fun a => r * c a + s * d a
  have hshift (f g : Fin k → ℝ) (a b : ℝ) :
      cov (fun t => f t + a) (fun t => g t + b) = cov f g := by
    have h := finiteWeightedCrossCovariance_independent_affine_covariant
      f g α 1 1 a b hmass
    simpa [cov] using h
  have hxx := hshift x x u u
  have hyy := hshift y y v v
  have hxy := hshift x y u v
  have hyx := hshift y x v u
  have hmix := finiteWeightedCrossCovariance_mixing_determinant_scaling
    c d α p q r s hmass
  have hmix' :
      cov x x * cov y y - cov x y * cov y x =
        (p * s - q * r) ^ 2 *
          (cov c c * cov d d - cov c d * cov d c) := by
    simpa [cov, x, y] using hmix
  change cov (fun a => x a + u) (fun a => x a + u) *
      cov (fun a => y a + v) (fun a => y a + v) -
      cov (fun a => x a + u) (fun a => y a + v) *
      cov (fun a => y a + v) (fun a => x a + u) =
      (p * s - q * r) ^ 2 *
        (cov c c * cov d d - cov c d * cov d c)
  rw [hxx, hyy, hxy, hyx, hmix']


/-- Strict nondegeneracy criterion for an arbitrary affine mixing of
two finite weighted profiles. Under a strictly positive original
covariance Gram determinant, the independently translated mixed
profiles have positive Gram determinant exactly when the linear
mixing matrix is invertible. The translation offsets do not affect
this criterion.

**Assumptions:** a finite index type, two real profiles, real weights
with nonzero total mass, four real mixing coefficients, two real
translation offsets, and a strictly positive original covariance
Gram determinant. No positivity assumption on the individual weights
is required. -/
theorem finiteWeightedCrossCovariance_affine_mixing_preserves_nonzero_gram_iff
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℝ) (hmass : (∑ a, α a) ≠ 0)
    (hbase :
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
      (∑ a, α a *
        (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) -
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) *
      (∑ a, α a *
        (d a - (∑ b, α b * d b) / (∑ b, α b)) *
        (c a - (∑ b, α b * c b) / (∑ b, α b))) > 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     cov (fun a => p * c a + q * d a + u)
       (fun a => p * c a + q * d a + u) *
       cov (fun a => r * c a + s * d a + v)
       (fun a => r * c a + s * d a + v) -
       cov (fun a => p * c a + q * d a + u)
       (fun a => r * c a + s * d a + v) *
       cov (fun a => r * c a + s * d a + v)
       (fun a => p * c a + q * d a + u) > 0) ↔
      p * s - q * r ≠ 0 := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ a, α a *
      (x a - (∑ b, α b * x b) / (∑ b, α b)) *
      (y a - (∑ b, α b * y b) / (∑ b, α b))
  have hbase' :
      cov c c * cov d d - cov c d * cov d c > 0 := by
    have hcc : cov c c =
        ∑ a, α a * (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2 := by
      dsimp [cov]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    have hdd : cov d d =
        ∑ a, α a * (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2 := by
      dsimp [cov]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hcc, hdd]
    exact hbase
  have hscale :=
    finiteWeightedCrossCovariance_affine_mixing_determinant_scaling
      c d α p q r s u v hmass
  change cov (fun a => p * c a + q * d a + u)
      (fun a => p * c a + q * d a + u) *
      cov (fun a => r * c a + s * d a + v)
        (fun a => r * c a + s * d a + v) -
      cov (fun a => p * c a + q * d a + u)
        (fun a => r * c a + s * d a + v) *
      cov (fun a => r * c a + s * d a + v)
        (fun a => p * c a + q * d a + u) > 0 ↔
      p * s - q * r ≠ 0
  rw [hscale]
  constructor
  · intro h hz
    simp [hz] at h
  · intro hdet
    exact mul_pos (sq_pos_of_ne_zero hdet) hbase'


/-- Two successive affine mixings of a finite weighted profile pair
multiply the covariance Gram determinant by the product of the two
squared mixing determinants. Each stage may use independent mixing
coefficients and independent translation offsets; the offsets vanish
after centering, while the two area-scaling factors compose
multiplicatively.

**Assumptions:** a finite profile index type, two real profiles,
arbitrary real weights with nonzero total mass, and two unrestricted
real affine transformations of the profile pair. No positivity
assumption on the weights or invertibility assumption on either
mixing matrix is required. -/
theorem finiteWeightedCrossCovariance_two_stage_affine_mixing_determinant_scaling
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p₁ q₁ r₁ s₁ u₁ v₁ : ℝ)
    (p₂ q₂ r₂ s₂ u₂ v₂ : ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
      ∑ a, α a *
        (x a - (∑ b, α b * x b) / (∑ b, α b)) *
        (y a - (∑ b, α b * y b) / (∑ b, α b))
     let x₁ : Fin k → ℝ := fun a => p₁ * c a + q₁ * d a + u₁
     let y₁ : Fin k → ℝ := fun a => r₁ * c a + s₁ * d a + v₁
     let x₂ : Fin k → ℝ := fun a => p₂ * x₁ a + q₂ * y₁ a + u₂
     let y₂ : Fin k → ℝ := fun a => r₂ * x₁ a + s₂ * y₁ a + v₂
     cov x₂ x₂ * cov y₂ y₂ - cov x₂ y₂ * cov y₂ x₂ =
       (p₁ * s₁ - q₁ * r₁) ^ 2 *
         (p₂ * s₂ - q₂ * r₂) ^ 2 *
         (cov c c * cov d d - cov c d * cov d c)) := by
  classical
  intro cov
  let x₁ : Fin k → ℝ := fun a => p₁ * c a + q₁ * d a + u₁
  let y₁ : Fin k → ℝ := fun a => r₁ * c a + s₁ * d a + v₁
  let x₂ : Fin k → ℝ := fun a => p₂ * x₁ a + q₂ * y₁ a + u₂
  let y₂ : Fin k → ℝ := fun a => r₂ * x₁ a + s₂ * y₁ a + v₂
  have hsecond :=
    finiteWeightedCrossCovariance_affine_mixing_determinant_scaling
      x₁ y₁ α p₂ q₂ r₂ s₂ u₂ v₂ hmass
  have hfirst :=
    finiteWeightedCrossCovariance_affine_mixing_determinant_scaling
      c d α p₁ q₁ r₁ s₁ u₁ v₁ hmass
  have hsecond' :
      cov x₂ x₂ * cov y₂ y₂ - cov x₂ y₂ * cov y₂ x₂ =
        (p₂ * s₂ - q₂ * r₂) ^ 2 *
          (cov x₁ x₁ * cov y₁ y₁ - cov x₁ y₁ * cov y₁ x₁) := by
    simpa [cov, x₁, y₁, x₂, y₂] using hsecond
  have hfirst' :
      cov x₁ x₁ * cov y₁ y₁ - cov x₁ y₁ * cov y₁ x₁ =
        (p₁ * s₁ - q₁ * r₁) ^ 2 *
          (cov c c * cov d d - cov c d * cov d c) := by
    simpa [cov, x₁, y₁] using hfirst
  change cov x₂ x₂ * cov y₂ y₂ - cov x₂ y₂ * cov y₂ x₂ =
    (p₁ * s₁ - q₁ * r₁) ^ 2 *
      (p₂ * s₂ - q₂ * r₂) ^ 2 *
      (cov c c * cov d d - cov c d * cov d c)
  rw [hsecond', hfirst']
  ring


/-- Any two displacements between velocities satisfying the same
differentiated nodal constraints are parallel to the nodal tangent.
Consequently, every finite collection of admissible velocities lies
on one affine line, independently of the chosen tangential
coefficients.

**Assumptions:** nonzero, linearly independent real and imaginary
gradients, and the same two differentiated nodal constraints for
each of the four velocities. -/
theorem finiteNodalVelocity_admissible_displacements_collinear
    (g h v₁ v₂ v₃ v₄ : Vec3) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hreal₁ : dot3 g v₁ = -dbdt)
    (himaginary₁ : dot3 h v₁ = -dcdt)
    (hreal₂ : dot3 g v₂ = -dbdt)
    (himaginary₂ : dot3 h v₂ = -dcdt)
    (hreal₃ : dot3 g v₃ = -dbdt)
    (himaginary₃ : dot3 h v₃ = -dcdt)
    (hreal₄ : dot3 g v₄ = -dbdt)
    (himaginary₄ : dot3 h v₄ = -dcdt) :
    cross3 (v₁ - v₂) (v₃ - v₄) = 0 := by
  let T := cross3 g h
  let a := finiteNodalTangentialCoefficient g h v₁
  let b := finiteNodalTangentialCoefficient g h v₂
  let c := finiteNodalTangentialCoefficient g h v₃
  let d := finiteNodalTangentialCoefficient g h v₄
  have h₁ := finiteNodalVelocity_decomposition
    g h v₁ dbdt dcdt hg hindependent hreal₁ himaginary₁
  have h₂ := finiteNodalVelocity_decomposition
    g h v₂ dbdt dcdt hg hindependent hreal₂ himaginary₂
  have h₃ := finiteNodalVelocity_decomposition
    g h v₃ dbdt dcdt hg hindependent hreal₃ himaginary₃
  have h₄ := finiteNodalVelocity_decomposition
    g h v₄ dbdt dcdt hg hindependent hreal₄ himaginary₄
  have hdiff₁ : v₁ - v₂ = (a - b) • T := by
    calc
      v₁ - v₂ =
          (finiteNodalNormalVelocity g h dbdt dcdt + a • T) -
            (finiteNodalNormalVelocity g h dbdt dcdt + b • T) := by
              rw [h₁, h₂]
      _ = (a - b) • T := by
        ext i
        simp
        ring
  have hdiff₂ : v₃ - v₄ = (c - d) • T := by
    calc
      v₃ - v₄ =
          (finiteNodalNormalVelocity g h dbdt dcdt + c • T) -
            (finiteNodalNormalVelocity g h dbdt dcdt + d • T) := by
              rw [h₃, h₄]
      _ = (c - d) • T := by
        ext i
        simp
        ring
  rw [hdiff₁, hdiff₂, cross3_smul_left, cross3_smul_right,
    cross3_self]
  simp



/-- The centered velocity covariance of two finite admissible nodal
velocity ensembles satisfies a weighted Cauchy--Schwarz inequality.
The common normal component cancels, so the vector-valued inequality
reduces exactly to the scalar weighted Cauchy--Schwarz inequality for
the two tangential-coefficient profiles.

**Assumptions:** a finite common ensemble, strictly positive real
weights, nonzero linearly independent real and imaginary gradients,
and the same two differentiated nodal constraints for every member
of both ensembles. -/
theorem finiteNodalVelocity_weighted_ensemble_cauchy_schwarz
    {k : ℕ} (g h : Vec3) (v w : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hrealV : ∀ a, dot3 g (v a) = -dbdt)
    (himaginaryV : ∀ a, dot3 h (v a) = -dcdt)
    (hrealW : ∀ a, dot3 g (w a) = -dbdt)
    (himaginaryW : ∀ a, dot3 h (w a) = -dcdt)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      dot3
        (v a - (finiteNodalNormalVelocity g h dbdt dcdt +
          ((∑ b, α b *
              finiteNodalTangentialCoefficient g h (v b)) /
            (∑ b, α b)) • cross3 g h))
        (w a - (finiteNodalNormalVelocity g h dbdt dcdt +
          ((∑ b, α b *
              finiteNodalTangentialCoefficient g h (w b)) /
            (∑ b, α b)) • cross3 g h))) ^ 2 ≤
      (∑ a, α a *
        normSq3
          (v a - (finiteNodalNormalVelocity g h dbdt dcdt +
            ((∑ b, α b *
                finiteNodalTangentialCoefficient g h (v b)) /
              (∑ b, α b)) • cross3 g h))) *
      (∑ a, α a *
        normSq3
          (w a - (finiteNodalNormalVelocity g h dbdt dcdt +
            ((∑ b, α b *
                finiteNodalTangentialCoefficient g h (w b)) /
              (∑ b, α b)) • cross3 g h))) := by
  classical
  let coeffV : Fin k → ℝ := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let coeffW : Fin k → ℝ := fun a =>
    finiteNodalTangentialCoefficient g h (w a)
  let mass : ℝ := ∑ a, α a
  let meanV : ℝ := (∑ a, α a * coeffV a) / mass
  let meanW : ℝ := (∑ a, α a * coeffW a) / mass
  let tangent : Vec3 := cross3 g h
  have hmass' : mass ≠ 0 := by
    simpa [mass] using hmass
  have hcross :=
    finiteNodalVelocity_weighted_ensemble_cross_covariance
      g h v w α dbdt dcdt hg hindependent
      hrealV himaginaryV hrealW himaginaryW hmass'
  have hvarV :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h v α dbdt dcdt hg hindependent hrealV himaginaryV hmass'
  have hvarW :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h w α dbdt dcdt hg hindependent hrealW himaginaryW hmass'
  have hscalar :=
    finiteWeightedCrossCovariance_cauchy_schwarz coeffV coeffW α hpositive
  dsimp only [coeffV, coeffW, mass, meanV, meanW, tangent] at hcross hvarV hvarW hscalar
  have hscaled :=
    mul_le_mul_of_nonneg_left hscalar
      (sq_nonneg (normSq3 (cross3 g h)))
  rw [hcross, hvarV, hvarW]
  nlinarith [hscaled]



/-- Equality in the weighted Cauchy--Schwarz inequality for two
finite admissible nodal velocity ensembles occurs exactly when their
centered tangential-coefficient profiles are linearly dependent.
Because every centered velocity is a scalar multiple of the same
nonzero nodal tangent, this gives an exact equality criterion for the
vector-valued ensemble covariance, including the zero-variance cases.

**Assumptions:** a finite common ensemble, strictly positive real
weights with nonzero total mass, nonzero linearly independent real
and imaginary gradients, and the same two differentiated nodal
constraints for every member of both ensembles. -/
theorem finiteNodalVelocity_weighted_ensemble_cauchy_schwarz_eq_iff_tangential_dependence
    {k : ℕ} (g h : Vec3) (v w : Fin k → Vec3)
    (α : Fin k → ℝ) (dbdt dcdt : ℝ)
    (hg : g ≠ 0)
    (hindependent : ¬ ∃ r : ℝ, h = r • g)
    (hrealV : ∀ a, dot3 g (v a) = -dbdt)
    (himaginaryV : ∀ a, dot3 h (v a) = -dcdt)
    (hrealW : ∀ a, dot3 g (w a) = -dbdt)
    (himaginaryW : ∀ a, dot3 h (w a) = -dcdt)
    (hpositive : ∀ a, 0 < α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (let normal := finiteNodalNormalVelocity g h dbdt dcdt
     let tangent := cross3 g h
     let coeffV := fun a => finiteNodalTangentialCoefficient g h (v a)
     let coeffW := fun a => finiteNodalTangentialCoefficient g h (w a)
     let meanV := (∑ a, α a * coeffV a) / (∑ a, α a)
     let meanW := (∑ a, α a * coeffW a) / (∑ a, α a)
     (∑ a, α a *
       dot3 (v a - (normal + meanV • tangent))
         (w a - (normal + meanW • tangent))) ^ 2 =
       (∑ a, α a * normSq3 (v a - (normal + meanV • tangent))) *
       (∑ a, α a * normSq3 (w a - (normal + meanW • tangent)))) ↔
      (let coeffV := fun a => finiteNodalTangentialCoefficient g h (v a)
       let coeffW := fun a => finiteNodalTangentialCoefficient g h (w a)
       let meanV := (∑ a, α a * coeffV a) / (∑ a, α a)
       let meanW := (∑ a, α a * coeffW a) / (∑ a, α a)
       (∃ r : ℝ, ∀ a, coeffV a - meanV = r * (coeffW a - meanW)) ∨
       (∃ r : ℝ, ∀ a, coeffW a - meanW = r * (coeffV a - meanV))) := by
  classical
  let normal := finiteNodalNormalVelocity g h dbdt dcdt
  let tangent := cross3 g h
  let coeffV : Fin k → ℝ := fun a =>
    finiteNodalTangentialCoefficient g h (v a)
  let coeffW : Fin k → ℝ := fun a =>
    finiteNodalTangentialCoefficient g h (w a)
  let meanV : ℝ := (∑ a, α a * coeffV a) / (∑ a, α a)
  let meanW : ℝ := (∑ a, α a * coeffW a) / (∑ a, α a)
  let scalarCross : ℝ :=
    ∑ a, α a * (coeffV a - meanV) * (coeffW a - meanW)
  let scalarVarV : ℝ :=
    ∑ a, α a * (coeffV a - meanV) ^ 2
  let scalarVarW : ℝ :=
    ∑ a, α a * (coeffW a - meanW) ^ 2
  have htangent : tangent ≠ 0 :=
    finiteNodalDirection_ne_zero g h hg hindependent
  have hnormT : normSq3 tangent ≠ 0 := by
    intro hz
    exact htangent ((normSq3_eq_zero_iff tangent).mp hz)
  have hcross :=
    finiteNodalVelocity_weighted_ensemble_cross_covariance
      g h v w α dbdt dcdt hg hindependent
      hrealV himaginaryV hrealW himaginaryW hmass
  have hvarV :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h v α dbdt dcdt hg hindependent hrealV himaginaryV hmass
  have hvarW :=
    finiteNodalVelocity_weighted_ensemble_variance_decomposition
      g h w α dbdt dcdt hg hindependent hrealW himaginaryW hmass
  have hscalar :=
    finiteWeightedCrossCovariance_cauchy_schwarz_eq_iff_dependent
      coeffV coeffW α hpositive
  dsimp only [normal, tangent, coeffV, coeffW, meanV, meanW, scalarCross, scalarVarV, scalarVarW] at hcross hvarV hvarW hscalar
  change
    ((∑ a, α a *
      dot3 (v a - (finiteNodalNormalVelocity g h dbdt dcdt +
        ((∑ b, α b * finiteNodalTangentialCoefficient g h (v b)) /
          (∑ b, α b)) • cross3 g h))
        (w a - (finiteNodalNormalVelocity g h dbdt dcdt +
        ((∑ b, α b * finiteNodalTangentialCoefficient g h (w b)) /
          (∑ b, α b)) • cross3 g h))) ^ 2 =
     (∑ a, α a * normSq3 (v a -
       (finiteNodalNormalVelocity g h dbdt dcdt +
        ((∑ b, α b * finiteNodalTangentialCoefficient g h (v b)) /
          (∑ b, α b)) • cross3 g h))) *
     (∑ a, α a * normSq3 (w a -
       (finiteNodalNormalVelocity g h dbdt dcdt +
        ((∑ b, α b * finiteNodalTangentialCoefficient g h (w b)) /
          (∑ b, α b)) • cross3 g h)))) ↔
    ((∃ r : ℝ, ∀ a,
       coeffV a - meanV = r * (coeffW a - meanW)) ∨
     (∃ r : ℝ, ∀ a,
       coeffW a - meanW = r * (coeffV a - meanV)))
  constructor
  · intro heq
    have hscaled : normSq3 tangent ^ 2 * scalarCross ^ 2 =
        normSq3 tangent ^ 2 * (scalarVarV * scalarVarW) := by
      rw [hcross, hvarV, hvarW] at heq
      dsimp only [scalarCross, scalarVarV, scalarVarW, tangent, coeffV, coeffW, meanV, meanW]
      linear_combination heq
    have hcoeff : scalarCross ^ 2 = scalarVarV * scalarVarW := by
      exact (mul_left_cancel₀ (pow_ne_zero 2 hnormT)) hscaled
    exact hscalar.mp hcoeff
  · intro hdependent
    have hcoeff : scalarCross ^ 2 = scalarVarV * scalarVarW :=
      hscalar.mpr hdependent
    rw [hcross, hvarV, hvarW]
    dsimp only [scalarCross, scalarVarV, scalarVarW, tangent, coeffV, coeffW, meanV, meanW] at hcoeff
    linear_combination (normSq3 (cross3 g h)) ^ 2 * hcoeff


/--
A finite sequence of independently varying affine mixings of a
two-profile weighted ensemble scales its covariance Gram determinant
by the product of the squared determinants of all stage matrices.
Each stage may use arbitrary real coefficients and independent
translations; no stage needs to be invertible and the ensemble weights
need only have nonzero total mass. This gives the exact finite-horizon
composition law for the covariance-area response.

**Assumptions:** a finite profile index type, arbitrary real ensemble
weights with nonzero total mass, two initial real profiles, six
arbitrary real coefficient histories, and two profile histories
satisfying the stated affine update at every step. No positivity
assumption on the weights or invertibility assumption on any mixing
matrix is required.
-/
theorem finiteWeightedCrossCovariance_finite_affine_schedule_determinant_scaling
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ a, α a) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t a,
      x (t + 1) a = p t * x t a + q t * y t a + u t)
    (hystep : ∀ t a,
      y (t + 1) a = r t * x t a + s t * y t a + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b))
     cov (x N) (x N) * cov (y N) (y N) -
       cov (x N) (y N) * cov (y N) (x N) =
       (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
         (cov c c * cov d d - cov c d * cov d c)) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    cov f f * cov g g - cov f g * cov g f
  have hstepDet (t : ℕ) :
      gramDet (x (t + 1)) (y (t + 1)) =
        (p t * s t - q t * r t) ^ 2 *
          gramDet (x t) (y t) := by
    have hx : x (t + 1) =
        fun a => p t * x t a + q t * y t a + u t := by
      funext a
      exact hxstep t a
    have hy : y (t + 1) =
        fun a => r t * x t a + s t * y t a + v t := by
      funext a
      exact hystep t a
    simpa [gramDet, cov, hx, hy] using
      (finiteWeightedCrossCovariance_affine_mixing_determinant_scaling
        (x t) (y t) α (p t) (q t) (r t) (s t) (u t) (v t) hmass)
  change gramDet (x N) (y N) =
    (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
      gramDet c d
  induction N with
  | zero =>
      simp [gramDet, hx0, hy0]
  | succ N ih =>
      calc
        gramDet (x (N + 1)) (y (N + 1)) =
            (p N * s N - q N * r N) ^ 2 *
              gramDet (x N) (y N) := hstepDet N
        _ = (p N * s N - q N * r N) ^ 2 *
              ((∏ t ∈ Finset.range N,
                (p t * s t - q t * r t) ^ 2) * gramDet c d) := by
              rw [ih]
        _ = (∏ t ∈ Finset.range (N + 1),
              (p t * s t - q t * r t) ^ 2) * gramDet c d := by
              rw [Finset.prod_range_succ]
              ring


/-- A finite affine mixing schedule cannot reverse the sign of the
weighted covariance Gram determinant: the product of its initial
and final Gram determinants is always nonnegative. This remains true
for arbitrary signed weights and allows singular stages, in which
case the final determinant may vanish.

**Assumptions:** a finite profile index type, arbitrary real ensemble
weights with nonzero total mass, two initial real profiles, and two
profile histories satisfying the stated affine update at every step.
No positivity assumption on the weights or invertibility assumption
on any stage matrix is required. -/
theorem finiteWeightedCrossCovariance_finite_affine_schedule_initial_final_gram_sign_coherence
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ a, α a) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t a,
      x (t + 1) a = p t * x t a + q t * y t a + u t)
    (hystep : ∀ t a,
      y (t + 1) a = r t * x t a + s t * y t a + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b));
     (cov (x N) (x N) * cov (y N) (y N) -
       cov (x N) (y N) * cov (y N) (x N)) *
     (cov c c * cov d d - cov c d * cov d c) ≥ 0) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  have hscale :
      gramDet (x N) (y N) =
        (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
          gramDet c d := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_schedule_determinant_scaling
        c d α p q r s u v x y N hmass hx0 hy0 hxstep hystep)
  have hfactor :
      0 ≤ ∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2 := by
    apply Finset.prod_nonneg
    intro t ht
    exact sq_nonneg (p t * s t - q t * r t)
  change gramDet (x N) (y N) * gramDet c d ≥ 0
  rw [hscale]
  have hrewrite :
      (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
          gramDet c d * gramDet c d =
        (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
          (gramDet c d) ^ 2 := by
    ring
  rw [hrewrite]
  exact mul_nonneg hfactor (sq_nonneg (gramDet c d))


/-- A finite affine mixing schedule preserves strict positivity of the
weighted covariance Gram determinant exactly when its cumulative
determinant scale factor is nonzero. In particular, starting from a
nondegenerate centered profile pair, the schedule cannot create or
remove degeneracy except through a singular stage.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, a strictly positive initial covariance Gram
determinant, and two profile histories satisfying the stated affine
update at every step. No positivity assumption on the weights or
invertibility assumption on individual stages is imposed. -/
theorem finiteWeightedCrossCovariance_finite_affine_schedule_preserves_nonzero_gram_iff
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ a, α a) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t a,
      x (t + 1) a = p t * x t a + q t * y t a + u t)
    (hystep : ∀ t a,
      y (t + 1) a = r t * x t a + s t * y t a + v t)
    (hbase :
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ a, α a *
          (f a - (∑ b, α b * f b) / (∑ b, α b)) *
          (g a - (∑ b, α b * g b) / (∑ b, α b));
        cov c c * cov d d - cov c d * cov d c > 0)) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b));
     cov (x N) (x N) * cov (y N) (y N) -
       cov (x N) (y N) * cov (y N) (x N) > 0) ↔
      (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) ≠ 0 := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  have hbase' : gramDet c d > 0 := by
    simpa [gramDet, cov] using hbase
  have hscale :
      gramDet (x N) (y N) =
        (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
          gramDet c d := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_schedule_determinant_scaling
        c d α p q r s u v x y N hmass hx0 hy0 hxstep hystep)
  change 0 < gramDet (x N) (y N) ↔
    (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) ≠ 0
  rw [hscale]
  have hfactor_nonneg :
      0 ≤ ∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2 := by
    apply Finset.prod_nonneg
    intro t ht
    exact sq_nonneg (p t * s t - q t * r t)
  constructor
  · intro hpositive hzero
    rw [hzero] at hpositive
    norm_num at hpositive
  · intro hnonzero
    have hfactor_pos :
        0 < ∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2 :=
      lt_of_le_of_ne hfactor_nonneg (Ne.symm hnonzero)
    exact mul_pos hfactor_pos hbase'



/-- A finite affine schedule preserves strict positivity of the
weighted covariance Gram determinant exactly when every stage matrix
has nonzero determinant. This is the stage-by-stage nonsingularity
criterion corresponding to the cumulative squared-determinant law.

**Assumptions:** a finite profile index type, arbitrary real ensemble
weights with nonzero total mass, a strictly positive initial covariance
Gram determinant, and two profile histories satisfying the stated
affine update at every step. No positivity assumption on the weights
is imposed. -/
theorem finiteWeightedCrossCovariance_finite_affine_schedule_stagewise_nonsingular_iff
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ a, α a) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t a,
      x (t + 1) a = p t * x t a + q t * y t a + u t)
    (hystep : ∀ t a,
      y (t + 1) a = r t * x t a + s t * y t a + v t)
    (hbase :
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ a, α a *
          (f a - (∑ b, α b * f b) / (∑ b, α b)) *
          (g a - (∑ b, α b * g b) / (∑ b, α b));
        cov c c * cov d d - cov c d * cov d c > 0)) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b));
     cov (x N) (x N) * cov (y N) (y N) -
       cov (x N) (y N) * cov (y N) (x N) > 0) ↔
      ∀ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2 ≠ 0 := by
  classical
  rw [finiteWeightedCrossCovariance_finite_affine_schedule_preserves_nonzero_gram_iff
    c d α p q r s u v x y N hmass hx0 hy0 hxstep hystep hbase]
  exact Finset.prod_ne_zero_iff


/--
A finite affine mixing schedule has a nonzero weighted covariance
Gram determinant at the final time exactly when the initial Gram
determinant is nonzero and every stage matrix is nonsingular. Unlike
the positive-Gram criterion, this statement also covers arbitrary
signed ensemble weights and initial Gram determinants of either sign.

**Assumptions:** a finite profile index type, arbitrary real ensemble
weights with nonzero total mass, two initial real profiles, and two
profile histories satisfying the stated affine update at every step.
No positivity assumption on the weights or initial Gram determinant
is required.
-/
theorem finiteWeightedCrossCovariance_finite_affine_schedule_nonzero_gram_iff_initial_and_stagewise_nonsingular
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ a, α a) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t a,
      x (t + 1) a = p t * x t a + q t * y t a + u t)
    (hystep : ∀ t a,
      y (t + 1) a = r t * x t a + s t * y t a + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b));
     cov (x N) (x N) * cov (y N) (y N) -
       cov (x N) (y N) * cov (y N) (x N) ≠ 0) ↔
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ a, α a *
          (f a - (∑ b, α b * f b) / (∑ b, α b)) *
          (g a - (∑ b, α b * g b) / (∑ b, α b));
       cov c c * cov d d - cov c d * cov d c ≠ 0) ∧
      (∀ t ∈ Finset.range N, p t * s t - q t * r t ≠ 0) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  have hscale :
      gramDet (x N) (y N) =
        (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) *
          gramDet c d := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_schedule_determinant_scaling
        c d α p q r s u v x y N hmass hx0 hy0 hxstep hystep)
  change gramDet (x N) (y N) ≠ 0 ↔
    gramDet c d ≠ 0 ∧
      (∀ t ∈ Finset.range N, p t * s t - q t * r t ≠ 0)
  rw [hscale]
  constructor
  · intro h
    have hproduct :
        (∏ t ∈ Finset.range N, (p t * s t - q t * r t) ^ 2) ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hbase : gramDet c d ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    refine ⟨hbase, ?_⟩
    intro t ht hzero
    apply hproduct
    exact Finset.prod_eq_zero ht (by simp [hzero])
  · rintro ⟨hbase, hstages⟩
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      exact pow_ne_zero 2 (hstages t ht)
    · exact hbase


/--
The covariance Gram determinant scales over any finite time interval,
not only an interval starting at zero. The affine translations remain
irrelevant, while the squared determinant factors are accumulated
only over stages in the chosen interval.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, arbitrary real coefficient and translation
histories, and affine profile updates at every natural-number step.
No positivity of weights or nonsingularity of the stage matrices is
required.
-/
theorem finiteWeightedCrossCovariance_finite_affine_interval_determinant_scaling
    {k : ℕ} (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i,
      x (t + 1) i = p t * x t i + q t * y t i + u t)
    (hystep : ∀ t i,
      y (t + 1) i = r t * x t i + s t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j));
     cov (x b) (x b) * cov (y b) (y b) -
       cov (x b) (y b) * cov (y b) (x b)) =
    (∏ t ∈ Finset.range (b - a),
      (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) *
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j));
     cov (x a) (x a) * cov (y a) (y a) -
       cov (x a) (y a) * cov (y a) (x a)) := by
  classical
  let X : ℕ → Fin k → ℝ := fun n => x (a + n)
  let Y : ℕ → Fin k → ℝ := fun n => y (a + n)
  have hX0 : X 0 = x a := by simp [X]
  have hY0 : Y 0 = y a := by simp [Y]
  have hXstep : ∀ n i,
      X (n + 1) i =
        p (a + n) * X n i + q (a + n) * Y n i + u (a + n) := by
    intro n i
    simpa [X, Nat.add_assoc] using hxstep (a + n) i
  have hYstep : ∀ n i,
      Y (n + 1) i =
        r (a + n) * X n i + s (a + n) * Y n i + v (a + n) := by
    intro n i
    simpa [Y, Nat.add_assoc] using hystep (a + n) i
  have hinterval :=
    finiteWeightedCrossCovariance_finite_affine_schedule_determinant_scaling
      (X 0) (Y 0) α
      (fun n => p (a + n)) (fun n => q (a + n))
      (fun n => r (a + n)) (fun n => s (a + n))
      (fun n => u (a + n)) (fun n => v (a + n))
      X Y (b - a) hmass hX0 hY0 hXstep hYstep
  have hXend : X (b - a) = x b := by
    simp [X, Nat.add_sub_of_le hab]
  have hYend : Y (b - a) = y b := by
    simp [Y, Nat.add_sub_of_le hab]
  simpa [X, Y, hXend, hYend] using hinterval



/--
A weighted covariance Gram determinant is nonzero at the end of an
arbitrary finite affine time interval exactly when it was nonzero at
the interval's initial time and every affine mixing matrix within the
interval is nonsingular. This is the interval-local nondegeneracy
criterion, allowing signed weights and arbitrary affine translations.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, arbitrary real coefficient and translation
histories, two real profile histories satisfying the affine updates,
and an ordered finite interval. No positivity assumption is imposed.
-/
theorem finiteWeightedCrossCovariance_finite_affine_interval_nonzero_gram_iff_initial_and_stagewise_nonsingular
    {k : ℕ} (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i,
      x (t + 1) i = p t * x t i + q t * y t i + u t)
    (hystep : ∀ t i,
      y (t + 1) i = r t * x t i + s t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j));
     cov (x b) (x b) * cov (y b) (y b) -
       cov (x b) (y b) * cov (y b) (x b) ≠ 0) ↔
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ i, α i *
          (f i - (∑ j, α j * f j) / (∑ j, α j)) *
          (g i - (∑ j, α j * g j) / (∑ j, α j));
       cov (x a) (x a) * cov (y a) (y a) -
         cov (x a) (y a) * cov (y a) (x a) ≠ 0) ∧
      (∀ t ∈ Finset.range (b - a),
        p (a + t) * s (a + t) - q (a + t) * r (a + t) ≠ 0) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  have hscale :
      gramDet (x b) (y b) =
        (∏ t ∈ Finset.range (b - a),
          (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) *
          gramDet (x a) (y a) := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_interval_determinant_scaling
        α p q r s u v x y a b hmass hab hxstep hystep)
  change gramDet (x b) (y b) ≠ 0 ↔
    gramDet (x a) (y a) ≠ 0 ∧
      (∀ t ∈ Finset.range (b - a),
        p (a + t) * s (a + t) - q (a + t) * r (a + t) ≠ 0)
  rw [hscale]
  constructor
  · intro h
    have hproduct :
        (∏ t ∈ Finset.range (b - a),
          (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hbase : gramDet (x a) (y a) ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    refine ⟨hbase, ?_⟩
    intro t ht hzero
    apply hproduct
    exact Finset.prod_eq_zero ht (by simp [hzero])
  · rintro ⟨hbase, hstages⟩
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      exact pow_ne_zero 2 (hstages t ht)
    · exact hbase



/--
The weighted covariance Gram determinant composes multiplicatively
across two adjacent finite affine time intervals. Each interval
contributes its own product of squared stage determinants, so the
two-stage transport factors exactly into the prefix and suffix
contributions.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, two profile histories satisfying the stated
affine updates, and ordered times a ≤ b ≤ c. No positivity of weights
or nonsingularity of any stage matrix is required.
-/
theorem finiteWeightedCrossCovariance_finite_affine_interval_determinant_compose
    {k : ℕ} (α : Fin k → ℝ)
    (p q r s u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b c : ℕ)
    (hmass : (∑ i, α i) ≠ 0)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hxstep : ∀ t i,
      x (t + 1) i = p t * x t i + q t * y t i + u t)
    (hystep : ∀ t i,
      y (t + 1) i = r t * x t i + s t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j));
     cov (x c) (x c) * cov (y c) (y c) -
       cov (x c) (y c) * cov (y c) (x c)) =
      (∏ t ∈ Finset.range (c - b),
        (p (b + t) * s (b + t) - q (b + t) * r (b + t)) ^ 2) *
      ((∏ t ∈ Finset.range (b - a),
        (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) *
       (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
         ∑ i, α i *
           (f i - (∑ j, α j * f j) / (∑ j, α j)) *
           (g i - (∑ j, α j * g j) / (∑ j, α j));
        cov (x a) (x a) * cov (y a) (y a) -
          cov (x a) (y a) * cov (y a) (x a))) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  have hbcDet :
      gramDet (x c) (y c) =
        (∏ t ∈ Finset.range (c - b),
          (p (b + t) * s (b + t) - q (b + t) * r (b + t)) ^ 2) *
          gramDet (x b) (y b) := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_interval_determinant_scaling
        α p q r s u v x y b c hmass hbc hxstep hystep)
  have habDet :
      gramDet (x b) (y b) =
        (∏ t ∈ Finset.range (b - a),
          (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) *
          gramDet (x a) (y a) := by
    simpa [gramDet, cov] using
      (finiteWeightedCrossCovariance_finite_affine_interval_determinant_scaling
        α p q r s u v x y a b hmass hab hxstep hystep)
  change gramDet (x c) (y c) =
    (∏ t ∈ Finset.range (c - b),
      (p (b + t) * s (b + t) - q (b + t) * r (b + t)) ^ 2) *
    ((∏ t ∈ Finset.range (b - a),
      (p (a + t) * s (a + t) - q (a + t) * r (a + t)) ^ 2) *
     gramDet (x a) (y a))
  rw [hbcDet, habDet]




/--
The weighted cross-covariance of two finite profile ensembles
transforms by the product of their cumulative scale factors under
independent time-varying affine updates. The translation of either
profile disappears at every stage, while the two independent scale
histories contribute multiplicatively. Signed weights are allowed.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, two profile histories with prescribed
independent affine updates, and arbitrary real stage scales and
translations. -/
theorem finiteWeightedCrossCovariance_finite_independent_affine_schedule_covariant
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ i, α i) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (∑ i, α i *
      (x N i - (∑ j, α j * x N j) / (∑ j, α j)) *
      (y N i - (∑ j, α j * y N j) / (∑ j, α j))) =
    (∏ t ∈ Finset.range N, p t) *
      (∏ t ∈ Finset.range N, q t) *
      (∑ i, α i *
        (c i - (∑ j, α j * c j) / (∑ j, α j)) *
        (d i - (∑ j, α j * d j) / (∑ j, α j))) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  have hstep : ∀ t,
      cov (x (t + 1)) (y (t + 1)) =
        (p t * q t) * cov (x t) (y t) := by
    intro t
    simpa [cov, hxstep t, hystep t] using
      (finiteWeightedCrossCovariance_independent_affine_covariant
        (c := x t) (d := y t) (α := α)
        (p := p t) (q := q t) (r := u t) (s := v t) hmass)
  have htransport : ∀ n,
      cov (x n) (y n) =
        (∏ t ∈ Finset.range n, p t) *
          (∏ t ∈ Finset.range n, q t) * cov c d := by
    intro n
    induction n with
    | zero =>
        simp [cov, hx0, hy0]
    | succ n ih =>
        rw [hstep n, ih, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
  simpa [cov] using htransport N




/--
The finite cross-covariance is unchanged by two independent
time-varying affine schedules exactly when either the product of
their cumulative scale factors is one or the initial cross-covariance
vanishes. This distinguishes genuine covariance-preserving transport
from the degenerate zero-covariance case, without requiring any
individual stage scale to be nonzero.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, two profile histories satisfying independent
affine updates, and arbitrary real stage scales and translations.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_schedule_invariant_iff_unit_scale_or_zero
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (N : ℕ)
    (hmass : (∑ i, α i) ≠ 0)
    (hx0 : x 0 = c) (hy0 : y 0 = d)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (∑ i, α i *
      (x N i - (∑ j, α j * x N j) / (∑ j, α j)) *
      (y N i - (∑ j, α j * y N j) / (∑ j, α j))) =
      (∑ i, α i *
        (c i - (∑ j, α j * c j) / (∑ j, α j)) *
        (d i - (∑ j, α j * d j) / (∑ j, α j))) ↔
      (∏ t ∈ Finset.range N, p t) *
        (∏ t ∈ Finset.range N, q t) = 1 ∨
      (∑ i, α i *
        (c i - (∑ j, α j * c j) / (∑ j, α j)) *
        (d i - (∑ j, α j * d j) / (∑ j, α j))) = 0 := by
  classical
  let initial : ℝ :=
    ∑ i, α i *
      (c i - (∑ j, α j * c j) / (∑ j, α j)) *
      (d i - (∑ j, α j * d j) / (∑ j, α j))
  let scale : ℝ :=
    (∏ t ∈ Finset.range N, p t) *
      (∏ t ∈ Finset.range N, q t)
  have htransport :
      (∑ i, α i *
        (x N i - (∑ j, α j * x N j) / (∑ j, α j)) *
        (y N i - (∑ j, α j * y N j) / (∑ j, α j))) =
        scale * initial := by
    simpa [scale, initial] using
      finiteWeightedCrossCovariance_finite_independent_affine_schedule_covariant
        c d α p q u v x y N hmass hx0 hy0 hxstep hystep
  rw [htransport]
  change scale * initial = initial ↔ scale = 1 ∨ initial = 0
  constructor
  · intro h
    have hzero : (scale - 1) * initial = 0 := by nlinarith
    rcases mul_eq_zero.mp hzero with hs | hi
    · left
      linarith
    · exact Or.inr hi
  · rintro (hs | hi)
    · rw [hs, one_mul]
    · rw [hi]
      ring


/--
The weighted cross-covariance of two finite profile ensembles
transforms over an arbitrary finite time interval by the product of
the two cumulative scale factors restricted to that interval.
Independent affine translations again disappear, and the starting
profiles need not be specified at time zero.

**Assumptions:** a finite profile index type, arbitrary real weights
with nonzero total mass, two profile histories satisfying independent
time-varying affine updates, and an ordered interval of natural times.
No sign or nonzero condition is imposed on the stage scales.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (∑ i, α i *
      (x b i - (∑ j, α j * x b j) / (∑ j, α j)) *
      (y b i - (∑ j, α j * y b j) / (∑ j, α j))) =
      (∏ t ∈ Finset.range (b - a), p (a + t)) *
        (∏ t ∈ Finset.range (b - a), q (a + t)) *
      (∑ i, α i *
        (x a i - (∑ j, α j * x a j) / (∑ j, α j)) *
        (y a i - (∑ j, α j * y a j) / (∑ j, α j))) := by
  classical
  let X : ℕ → Fin k → ℝ := fun n => x (a + n)
  let Y : ℕ → Fin k → ℝ := fun n => y (a + n)
  have hX0 : X 0 = x a := by simp [X]
  have hY0 : Y 0 = y a := by simp [Y]
  have hXstep : ∀ n i,
      X (n + 1) i = p (a + n) * X n i + u (a + n) := by
    intro n i
    simpa [X, Nat.add_assoc] using hxstep (a + n) i
  have hYstep : ∀ n i,
      Y (n + 1) i = q (a + n) * Y n i + v (a + n) := by
    intro n i
    simpa [Y, Nat.add_assoc] using hystep (a + n) i
  have htransport :=
    finiteWeightedCrossCovariance_finite_independent_affine_schedule_covariant
      (X 0) (Y 0) α
      (fun n => p (a + n)) (fun n => q (a + n))
      (fun n => u (a + n)) (fun n => v (a + n))
      X Y (b - a) hmass hX0 hY0 hXstep hYstep
  have hXend : X (b - a) = x b := by
    simp [X, Nat.add_sub_of_le hab]
  have hYend : Y (b - a) = y b := by
    simp [Y, Nat.add_sub_of_le hab]
  simpa [X, Y, hXend, hYend] using htransport


/--
The weighted cross-covariance is preserved across an arbitrary finite
time interval exactly when the product of the two interval scale
factors is one, or the initial interval cross-covariance is zero.
This gives a necessary-and-sufficient interval criterion even when
individual stage scales vanish or change sign.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent affine updates, and an ordered interval of natural times.
No positivity or stagewise nonzero assumption is required.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_invariant_iff_unit_scale_or_zero
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (∑ i, α i *
      (x b i - (∑ j, α j * x b j) / (∑ j, α j)) *
      (y b i - (∑ j, α j * y b j) / (∑ j, α j))) =
    (∑ i, α i *
      (x a i - (∑ j, α j * x a j) / (∑ j, α j)) *
      (y a i - (∑ j, α j * y a j) / (∑ j, α j))) ↔
      (∏ t ∈ Finset.range (b - a), p (a + t)) *
        (∏ t ∈ Finset.range (b - a), q (a + t)) = 1 ∨
      (∑ i, α i *
        (x a i - (∑ j, α j * x a j) / (∑ j, α j)) *
        (y a i - (∑ j, α j * y a j) / (∑ j, α j))) = 0 := by
  classical
  let initial : ℝ :=
    ∑ i, α i *
      (x a i - (∑ j, α j * x a j) / (∑ j, α j)) *
      (y a i - (∑ j, α j * y a j) / (∑ j, α j))
  let scale : ℝ :=
    (∏ t ∈ Finset.range (b - a), p (a + t)) *
      (∏ t ∈ Finset.range (b - a), q (a + t))
  have htransport :
      (∑ i, α i *
        (x b i - (∑ j, α j * x b j) / (∑ j, α j)) *
        (y b i - (∑ j, α j * y b j) / (∑ j, α j))) =
        scale * initial := by
    simpa [scale, initial] using
      finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
        α p q u v x y a b hmass hab hxstep hystep
  rw [htransport]
  change scale * initial = initial ↔ scale = 1 ∨ initial = 0
  constructor
  · intro h
    have hzero : (scale - 1) * initial = 0 := by nlinarith
    rcases mul_eq_zero.mp hzero with hs | hi
    · left
      linarith
    · exact Or.inr hi
  · rintro (hs | hi)
    · rw [hs, one_mul]
    · rw [hi]
      ring


/--
Finite weighted cross-covariance is additive in its second profile.
Together with first-variable additivity and symmetry, this establishes
the two-variable additive structure of the centered ensemble pairing.
Arbitrary signed weights are allowed; only nonzero total mass is
required.

**Assumptions:** a finite index type, three arbitrary real profiles,
arbitrary real weights, and nonzero total weight.
-/
theorem finiteWeightedCrossCovariance_additive_right
    {k : ℕ} (c d e : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      ((d a + e a) -
        (∑ b, α b * (d b + e b)) / (∑ b, α b))) =
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) +
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (e a - (∑ b, α b * e b) / (∑ b, α b)) ) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  change cov c (d + e) = cov c d + cov c e
  have hsymLeft := finiteWeightedCrossCovariance_symmetric
    (c := c) (d := d + e) (α := α) hmass
  have hadd := finiteWeightedCrossCovariance_additive_left
    (c := d) (e := e) (d := c) (α := α) hmass
  have hsymD := finiteWeightedCrossCovariance_symmetric
    (c := d) (d := c) (α := α) hmass
  have hsymE := finiteWeightedCrossCovariance_symmetric
    (c := e) (d := c) (α := α) hmass
  calc
    cov c (d + e) = cov (d + e) c := by
      simpa [cov] using hsymLeft
    _ = cov d c + cov e c := by
      simpa [cov] using hadd
    _ = cov c d + cov c e := by
      rw [show cov d c = cov c d by simpa [cov] using hsymD,
        show cov e c = cov c e by simpa [cov] using hsymE]


/--
Finite weighted cross-covariance is homogeneous in both profile
arguments: independently scaling the first and second profiles scales
the covariance by the product of the two real factors. Signed weights
are permitted, provided their total mass is nonzero.

**Assumptions:** a finite index type, arbitrary real profiles and
weights, arbitrary real scaling factors, and nonzero total weight.
-/
theorem finiteWeightedCrossCovariance_biscalar_homogeneous
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (r * c a - (∑ b, α b * (r * c b)) / (∑ b, α b)) *
      (s * d a - (∑ b, α b * (s * d b)) / (∑ b, α b))) =
    r * s *
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) := by
  classical
  rw [finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := fun a => r * c a) (d := fun a => s * d a)
      (α := α) hmass,
    finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := c) (d := d) (α := α) hmass]
  have hfirst :
      (∑ a, α a * (r * c a)) =
        r * (∑ a, α a * c a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hsecond :
      (∑ a, α a * (s * d a)) =
        s * (∑ a, α a * d a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hcross :
      (∑ a, α a * (r * c a) * (s * d a)) =
        (r * s) * (∑ a, α a * c a * d a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hfirst, hsecond, hcross]
  field_simp [hmass]
  <;> ring


/--
The weighted cross-covariance is bilinear across four independent
finite profiles: mixing the first argument from two profiles and the
second argument from two other profiles expands into the four
corresponding cross-covariances. This is the full finite four-profile
bilinear composition law, not restricted to a shared pair of source
profiles.

**Assumptions:** a finite index type, four arbitrary real profiles,
arbitrary signed real weights with nonzero total mass, and four
arbitrary real mixing coefficients. No positivity assumption on the
weights is required.
-/
theorem finiteWeightedCrossCovariance_four_profile_bilinear_expansion
    {k : ℕ} (c d e f : Fin k → ℝ) (α : Fin k → ℝ)
    (r s u v : ℝ) (hmass : (∑ i, α i) ≠ 0) :
    (∑ i, α i *
      ((r * c i + s * d i) -
        (∑ j, α j * (r * c j + s * d j)) / (∑ j, α j)) *
      ((u * e i + v * f i) -
        (∑ j, α j * (u * e j + v * f j)) / (∑ j, α j))) =
      r * u *
        (∑ i, α i *
          (c i - (∑ j, α j * c j) / (∑ j, α j)) *
          (e i - (∑ j, α j * e j) / (∑ j, α j))) +
      r * v *
        (∑ i, α i *
          (c i - (∑ j, α j * c j) / (∑ j, α j)) *
          (f i - (∑ j, α j * f j) / (∑ j, α j))) +
      s * u *
        (∑ i, α i *
          (d i - (∑ j, α j * d j) / (∑ j, α j)) *
          (e i - (∑ j, α j * e j) / (∑ j, α j))) +
      s * v *
        (∑ i, α i *
          (d i - (∑ j, α j * d j) / (∑ j, α j)) *
          (f i - (∑ j, α j * f j) / (∑ j, α j))) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ i, α i *
      (x i - (∑ j, α j * x j) / (∑ j, α j)) *
      (y i - (∑ j, α j * y j) / (∑ j, α j))
  have hfirst :
      cov (fun i => r * c i + s * d i)
        (fun i => u * e i + v * f i) =
      cov (fun i => r * c i) (fun i => u * e i + v * f i) +
        cov (fun i => s * d i) (fun i => u * e i + v * f i) := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_additive_left
        (c := fun i => r * c i) (e := fun i => s * d i)
        (d := fun i => u * e i + v * f i) (α := α) hmass)
  have hsecond₁ :
      cov (fun i => r * c i) (fun i => u * e i + v * f i) =
        cov (fun i => r * c i) (fun i => u * e i) +
          cov (fun i => r * c i) (fun i => v * f i) := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_additive_right
        (c := fun i => r * c i) (d := fun i => u * e i)
        (e := fun i => v * f i) (α := α) hmass)
  have hsecond₂ :
      cov (fun i => s * d i) (fun i => u * e i + v * f i) =
        cov (fun i => s * d i) (fun i => u * e i) +
          cov (fun i => s * d i) (fun i => v * f i) := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_additive_right
        (c := fun i => s * d i) (d := fun i => u * e i)
        (e := fun i => v * f i) (α := α) hmass)
  have hru :
      cov (fun i => r * c i) (fun i => u * e i) =
        (r * u) * cov c e := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_independent_affine_covariant
        (c := c) (d := e) (α := α) (p := r) (q := u)
        (r := 0) (s := 0) hmass)
  have hrv :
      cov (fun i => r * c i) (fun i => v * f i) =
        (r * v) * cov c f := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_independent_affine_covariant
        (c := c) (d := f) (α := α) (p := r) (q := v)
        (r := 0) (s := 0) hmass)
  have hsu :
      cov (fun i => s * d i) (fun i => u * e i) =
        (s * u) * cov d e := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_independent_affine_covariant
        (c := d) (d := e) (α := α) (p := s) (q := u)
        (r := 0) (s := 0) hmass)
  have hsv :
      cov (fun i => s * d i) (fun i => v * f i) =
        (s * v) * cov d f := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_independent_affine_covariant
        (c := d) (d := f) (α := α) (p := s) (q := v)
        (r := 0) (s := 0) hmass)
  change cov (fun i => r * c i + s * d i)
      (fun i => u * e i + v * f i) =
    r * u * cov c e + r * v * cov c f +
      s * u * cov d e + s * v * cov d f
  rw [hfirst, hsecond₁, hsecond₂, hru, hrv, hsu, hsv]
  ring


/--
The self cross-covariance of the sum of two finite profiles obeys
the exact quadratic polarization identity: it is the sum of the two
self-covariances plus twice their mixed cross-covariance. This
recovers the mixed term from the change in ensemble variance and
connects the bilinear pairing to its associated quadratic form.

**Assumptions:** a finite index type, two arbitrary real profiles,
arbitrary signed real weights, and nonzero total weight. No positivity
assumption on the weights is required.
-/
theorem finiteWeightedCrossCovariance_quadratic_polarization
    {k : ℕ} (c e : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b))
     cov (c + e) (c + e) =
       cov c c + 2 * cov c e + cov e e) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  change cov (c + e) (c + e) =
    cov c c + 2 * cov c e + cov e e
  have hleft :=
    finiteWeightedCrossCovariance_additive_left
      (c := c) (e := e) (d := c + e) (α := α) hmass
  have hrightC :=
    finiteWeightedCrossCovariance_additive_right
      (c := c) (d := c) (e := e) (α := α) hmass
  have hrightE :=
    finiteWeightedCrossCovariance_additive_right
      (c := e) (d := c) (e := e) (α := α) hmass
  have hsym :=
    finiteWeightedCrossCovariance_symmetric
      (c := e) (d := c) (α := α) hmass
  calc
    cov (c + e) (c + e) =
        cov c (c + e) + cov e (c + e) := by
          simpa [cov] using hleft
    _ = (cov c c + cov c e) + (cov e c + cov e e) := by
          rw [show cov c (c + e) = cov c c + cov c e by
                simpa [cov] using hrightC,
              show cov e (c + e) = cov e c + cov e e by
                simpa [cov] using hrightE]
    _ = cov c c + 2 * cov c e + cov e e := by
          rw [show cov e c = cov c e by simpa [cov] using hsym]
          ring



/--
The finite weighted covariance quadratic form satisfies the
parallelogram identity: the sum of its values on the profile sum and
difference is twice the sum of the two individual self-covariances.
This is an exact finite polarization law and remains valid for signed
weights whenever their total mass is nonzero.

**Assumptions:** a finite index type, two arbitrary real profiles,
arbitrary signed real weights, and nonzero total weight.
-/
theorem finiteWeightedCrossCovariance_parallelogram_identity
    {k : ℕ} (c e : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ a, α a *
        (f a - (∑ b, α b * f b) / (∑ b, α b)) *
        (g a - (∑ b, α b * g b) / (∑ b, α b))
     cov (c + e) (c + e) +
       cov (c + fun a => -e a) (c + fun a => -e a) =
       2 * cov c c + 2 * cov e e) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ a, α a *
      (f a - (∑ b, α b * f b) / (∑ b, α b)) *
      (g a - (∑ b, α b * g b) / (∑ b, α b))
  change cov (c + e) (c + e) +
      cov (c + fun a => -e a) (c + fun a => -e a) =
    2 * cov c c + 2 * cov e e
  have hplus :=
    finiteWeightedCrossCovariance_quadratic_polarization
      (c := c) (e := e) (α := α) hmass
  have hminus :=
    finiteWeightedCrossCovariance_quadratic_polarization
      (c := c) (e := fun a => -e a) (α := α) hmass
  have hself :
      cov (fun a => -e a) (fun a => -e a) = cov e e := by
    simpa [cov] using
      finiteWeightedCrossCovariance_biscalar_homogeneous
        (c := e) (d := e) (α := α) (-1) (-1) hmass
  have hmixed :
      cov c (fun a => -e a) = - cov c e := by
    simpa [cov] using
      finiteWeightedCrossCovariance_biscalar_homogeneous
        (c := c) (d := e) (α := α) 1 (-1) hmass
  have hplus' :
      cov (c + e) (c + e) =
        cov c c + 2 * cov c e + cov e e := by
    simpa [cov] using hplus
  have hminus' :
      cov (c + fun a => -e a) (c + fun a => -e a) =
        cov c c + 2 * cov c (fun a => -e a) +
          cov (fun a => -e a) (fun a => -e a) := by
    simpa [cov] using hminus
  rw [hplus', hminus', hmixed, hself]
  ring


/--
The finite weighted covariance Gram matrix is positive semidefinite:
every real linear combination of two centered profiles has
nonnegative weighted squared norm. This is the quadratic-form
positivity statement underlying the covariance Cauchy--Schwarz and
Gram-determinant inequalities.

**Assumptions:** a finite index type, two arbitrary real profiles,
strictly positive real weights, and arbitrary real coefficients.
-/
theorem finiteWeightedCrossCovariance_gram_quadratic_form_nonnegative
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hpositive : ∀ a, 0 < α a) :
    0 ≤
      ∑ a, α a *
        (r * (c a - (∑ b, α b * c b) / (∑ b, α b)) +
          s * (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 := by
  apply Finset.sum_nonneg
  intro a ha
  exact mul_nonneg (le_of_lt (hpositive a)) (sq_nonneg _)




/--
A finite linear superposition in the first profile of the weighted
cross-covariance expands into the corresponding finite sum of
individual cross-covariances. This extends two-profile bilinearity to
an arbitrary finite family and makes finite ensemble composition
independent of how many source profiles are combined.

**Assumptions:** a finite coordinate ensemble, an arbitrary finite
index set of source profiles, arbitrary real source coefficients,
arbitrary real weights with nonzero total mass, and one arbitrary
second profile. The weights and source coefficients may have either
sign.
-/
theorem finiteWeightedCrossCovariance_finite_sum_left_expansion
    {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin k → ℝ) (r : ι → ℝ)
    (d : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((∑ j ∈ s, r j * f j a) -
        (∑ b, α b * (∑ j ∈ s, r j * f j b)) /
          (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) =
      ∑ j ∈ s, r j *
        (∑ a, α a *
          (f j a - (∑ b, α b * f j b) / (∑ b, α b)) *
          (d a - (∑ b, α b * d b) / (∑ b, α b))) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ a, α a *
      (x a - (∑ b, α b * x b) / (∑ b, α b)) *
      (y a - (∑ b, α b * y b) / (∑ b, α b))
  change cov (fun a => ∑ j ∈ s, r j * f j a) d =
    ∑ j ∈ s, r j * cov (f j) d
  have hscale (j : ι) :
      cov (fun a => r j * f j a) d =
        r j * cov (f j) d := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_biscalar_homogeneous
        (c := f j) (d := d) (α := α) (r := r j) (s := 1) hmass)
  induction s using Finset.induction_on with
  | empty =>
      simp [cov]
  | @insert j s hj ih =>
      have hadd :
          cov (fun a => r j * f j a +
            (∑ b ∈ s, r b * f b a)) d =
          cov (fun a => r j * f j a) d +
            cov (fun a => ∑ b ∈ s, r b * f b a) d := by
        simpa [cov] using
          (finiteWeightedCrossCovariance_additive_left
            (c := fun a => r j * f j a)
            (e := fun a => ∑ b ∈ s, r b * f b a)
            (d := d) (α := α) hmass)
      calc
        cov (fun a => ∑ b ∈ insert j s, r b * f b a) d =
            cov (fun a => r j * f j a +
              (∑ b ∈ s, r b * f b a)) d := by
                congr 1
                funext a
                simp [Finset.sum_insert, hj]
        _ = cov (fun a => r j * f j a) d +
              cov (fun a => ∑ b ∈ s, r b * f b a) d := hadd
        _ = r j * cov (f j) d +
              ∑ b ∈ s, r b * cov (f b) d := by
                rw [hscale j, ih]
        _ = ∑ b ∈ insert j s, r b * cov (f b) d := by
              simp [Finset.sum_insert, hj]


/--
A weighted cross-covariance of two independently superposed finite
families expands into the corresponding finite double sum of pairwise
cross-covariances. This is the two-sided finite composition law,
allowing arbitrary signed coefficients in both families.

**Assumptions:** a finite coordinate ensemble, two arbitrary finite
source index sets, arbitrary real profile families and coefficients,
arbitrary real coordinate weights, and nonzero total coordinate mass.
No positivity assumption is imposed on either family of coefficients
or on the coordinate weights.
-/
theorem finiteWeightedCrossCovariance_finite_sum_both_expansion
    {k : ℕ} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ)
    (f : ι → Fin k → ℝ) (g : κ → Fin k → ℝ)
    (r : ι → ℝ) (q : κ → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((∑ i ∈ s, r i * f i a) -
        (∑ b, α b * (∑ i ∈ s, r i * f i b)) /
          (∑ b, α b)) *
      ((∑ j ∈ t, q j * g j a) -
        (∑ b, α b * (∑ j ∈ t, q j * g j b)) /
          (∑ b, α b))) =
      ∑ i ∈ s, ∑ j ∈ t, (r i * q j) *
        (∑ a, α a *
          (f i a - (∑ b, α b * f i b) / (∑ b, α b)) *
          (g j a - (∑ b, α b * g j b) / (∑ b, α b))) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y =>
    ∑ a, α a *
      (x a - (∑ b, α b * x b) / (∑ b, α b)) *
      (y a - (∑ b, α b * y b) / (∑ b, α b))
  change
    cov (fun a => ∑ i ∈ s, r i * f i a)
      (fun a => ∑ j ∈ t, q j * g j a) =
    ∑ i ∈ s, ∑ j ∈ t, (r i * q j) * cov (f i) (g j)
  have hleft :
      cov (fun a => ∑ i ∈ s, r i * f i a)
        (fun a => ∑ j ∈ t, q j * g j a) =
      ∑ i ∈ s, r i * cov (f i)
        (fun a => ∑ j ∈ t, q j * g j a) := by
    simpa [cov] using
      (finiteWeightedCrossCovariance_finite_sum_left_expansion
        (s := s) (f := f) (r := r)
        (d := fun a => ∑ j ∈ t, q j * g j a)
        (α := α) hmass)
  have hright (i : ι) :
      cov (f i) (fun a => ∑ j ∈ t, q j * g j a) =
        ∑ j ∈ t, q j * cov (f i) (g j) := by
    calc
      cov (f i) (fun a => ∑ j ∈ t, q j * g j a) =
          cov (fun a => ∑ j ∈ t, q j * g j a) (f i) := by
            exact finiteWeightedCrossCovariance_symmetric
              (c := f i)
              (d := fun a => ∑ j ∈ t, q j * g j a)
              (α := α) hmass
      _ = ∑ j ∈ t, q j * cov (g j) (f i) := by
            simpa [cov] using
              (finiteWeightedCrossCovariance_finite_sum_left_expansion
                (s := t) (f := g) (r := q) (d := f i)
                (α := α) hmass)
      _ = ∑ j ∈ t, q j * cov (f i) (g j) := by
            apply Finset.sum_congr rfl
            intro j hj
            congr 1
            exact finiteWeightedCrossCovariance_symmetric
              (c := g j) (d := f i) (α := α) hmass
  rw [hleft]
  calc
    (∑ i ∈ s, r i * cov (f i)
        (fun a => ∑ j ∈ t, q j * g j a)) =
      ∑ i ∈ s, ∑ j ∈ t, r i * (q j * cov (f i) (g j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hright i, Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ t, (r i * q j) * cov (f i) (g j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring


/--
Cauchy--Schwarz inequality for the centered finite weighted
cross-covariance when ensemble weights are merely nonnegative. Unlike
the strictly positive-weight version, coordinates with zero weight
are allowed and impose no constraint on either profile. The total
weight must remain nonzero so that the weighted centers are defined.

**Assumptions:** a finite index type, two arbitrary real profiles,
nonnegative real weights, and nonzero total weight.
-/
theorem finiteWeightedCrossCovariance_cauchy_schwarz_of_nonnegative_weights
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 ≤
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
    (∑ a, α a *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) := by
  classical
  let x : Fin k → ℝ :=
    fun a => c a - (∑ b, α b * c b) / (∑ b, α b)
  let y : Fin k → ℝ :=
    fun a => d a - (∑ b, α b * d b) / (∑ b, α b)
  let A : ℝ := ∑ a, α a * (x a) ^ 2
  let B : ℝ := ∑ a, α a * x a * y a
  let C : ℝ := ∑ a, α a * (y a) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg (x a))
  have hC : 0 ≤ C := by
    dsimp [C]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg (y a))
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hsum : 0 ≤ ∑ a, α a * (x a + t * y a) ^ 2 := by
      apply Finset.sum_nonneg
      intro a ha
      exact mul_nonneg (hnonnegative a) (sq_nonneg _)
    have hexpand :
        (∑ a, α a * (x a + t * y a) ^ 2) =
          A + 2 * t * B + t ^ 2 * C := by
      dsimp [A, B, C]
      calc
        (∑ a, α a * (x a + t * y a) ^ 2) =
            ∑ a, (α a * x a ^ 2 +
              2 * t * (α a * x a * y a) +
              t ^ 2 * (α a * y a ^ 2)) := by
                apply Finset.sum_congr rfl
                intro a ha
                ring
        _ = (∑ a, α a * x a ^ 2) +
              2 * t * (∑ a, α a * x a * y a) +
              t ^ 2 * (∑ a, α a * y a ^ 2) := by
                simp only [Finset.sum_add_distrib]
                rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand] at hsum
    exact hsum
  have hBC : B ^ 2 ≤ A * C := by
    by_cases hCpos : 0 < C
    · have htest := hquad (-B / C)
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hscaled :
          0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
        mul_nonneg htest (le_of_lt hCpos)
      have heq :
          (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C =
            A * C - B ^ 2 := by
        field_simp
        ring
      rw [heq] at hscaled
      linarith
    · have hCzero : C = 0 :=
        le_antisymm (le_of_not_gt hCpos) hC
      have hterms : ∀ a, α a * (y a) ^ 2 = 0 := by
        have hnonnegTerms :
            ∀ a ∈ (Finset.univ : Finset (Fin k)),
              0 ≤ α a * (y a) ^ 2 := by
          intro a ha
          exact mul_nonneg (hnonnegative a) (sq_nonneg (y a))
        have hzero :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonnegTerms).mp hCzero
        intro a
        exact hzero a (Finset.mem_univ a)
      have hweightedY : ∀ a, α a * y a = 0 := by
        intro a
        rcases mul_eq_zero.mp (hterms a) with ha | hy
        · simp [ha]
        · have hyzero : y a = 0 := (sq_eq_zero_iff.mp hy)
          simp [hyzero]
      have hBzero : B = 0 := by
        dsimp [B]
        apply Finset.sum_eq_zero
        intro a ha
        calc
          α a * x a * y a = x a * (α a * y a) := by ring
          _ = 0 := by rw [hweightedY a]; ring
      rw [hBzero, hCzero]
      simp
  change B ^ 2 ≤ A * C
  exact hBC



/--
For nonnegative ensemble weights, the weighted moment Gram determinant
vanishes exactly when the profile is constant on the support of the
weights. Coordinates carrying zero weight are unconstrained, while
every positively weighted coordinate must equal the weighted mean.
This is the sharp degeneracy criterion when the sampling measure is
allowed to have inactive coordinates.

**Assumptions:** a finite index type, an arbitrary real profile,
nonnegative real weights, and nonzero total weight.
-/
theorem finiteWeightedCauchySchwarz_nonnegative_weights_equality_iff_constant_on_support
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a) * (∑ a, α a * c a * c a) -
        (∑ a, α a * c a) ^ 2 = 0 ↔
      ∀ a, α a ≠ 0 →
        c a = (∑ b, α b * c b) / (∑ b, α b) := by
  classical
  let mass : ℝ := ∑ a, α a
  let mean : ℝ := (∑ a, α a * c a) / mass
  let variance : ℝ := ∑ a, α a * (c a - mean) ^ 2
  have hmass_pos : 0 < mass := by
    dsimp [mass]
    apply lt_of_le_of_ne
    · apply Finset.sum_nonneg
      intro a ha
      exact hnonnegative a
    · exact Ne.symm hmass
  have hvariance :
      variance =
        (∑ a, α a * c a * c a) -
          (∑ a, α a * c a) * (∑ a, α a * c a) / mass := by
    dsimp [variance, mean, mass]
    rw [show (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) =
        ∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) from
      Finset.sum_congr rfl (fun a _ => by ring),
      finiteWeightedCrossCovariance_centered_eq_raw_moment
        (c := c) (d := c) (α := α) hmass]
  have hdet :
      mass * variance =
        mass * (∑ a, α a * c a * c a) -
          (∑ a, α a * c a) ^ 2 := by
    rw [hvariance]
    dsimp [mass]
    field_simp [hmass]
    <;> ring
  constructor
  · intro hz
    have hv : variance = 0 := by
      have hm : mass * variance = 0 := by
        rw [hdet]
        exact hz
      exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hmass_pos)
    have hterms : ∀ a, α a * (c a - mean) ^ 2 = 0 := by
      have hnonnegTerms :
          ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ α a * (c a - mean) ^ 2 := by
        intro a ha
        exact mul_nonneg (hnonnegative a) (sq_nonneg _)
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonnegTerms).mp hv
      intro a
      exact hzero a (Finset.mem_univ a)
    intro a ha
    have hsq : (c a - mean) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (hterms a) with hα | hsq
      · exact False.elim (ha hα)
      · exact hsq
    have heq : c a - mean = 0 := (sq_eq_zero_iff.mp hsq)
    dsimp [mean, mass] at heq ⊢
    linarith
  · intro hall
    have hv : variance = 0 := by
      dsimp [variance]
      apply Finset.sum_eq_zero
      intro a ha
      by_cases hα : α a = 0
      · simp [hα]
      · have hc := hall a hα
        simp [mean, mass, hc]
    have hz : mass * variance = 0 := by rw [hv, mul_zero]
    rw [hdet] at hz
    exact hz


/--
For nonnegative finite weights, equality in the centered covariance
Cauchy--Schwarz inequality is equivalent to linear dependence of the
two centered profiles on the support of the weights. Coordinates with
zero weight are unrestricted, so this criterion covers degenerate
sampling measures without imposing strict positivity.

**Assumptions:** a finite index type, two arbitrary real profiles,
nonnegative real weights with nonzero total mass. No restriction is
placed on profile values at zero-weight coordinates.
-/
theorem finiteWeightedCrossCovariance_cauchy_schwarz_eq_iff_dependent_on_support
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) *
      (d a - (∑ b, α b * d b) / (∑ b, α b))) ^ 2 =
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) *
    (∑ a, α a *
      (d a - (∑ b, α b * d b) / (∑ b, α b)) ^ 2) ↔
    (∃ r : ℝ, ∀ a, α a ≠ 0 →
      c a - (∑ b, α b * c b) / (∑ b, α b) =
        r * (d a - (∑ b, α b * d b) / (∑ b, α b))) ∨
    (∃ r : ℝ, ∀ a, α a ≠ 0 →
      d a - (∑ b, α b * d b) / (∑ b, α b) =
        r * (c a - (∑ b, α b * c b) / (∑ b, α b))) := by
  classical
  let x : Fin k → ℝ := fun a =>
    c a - (∑ b, α b * c b) / (∑ b, α b)
  let y : Fin k → ℝ := fun a =>
    d a - (∑ b, α b * d b) / (∑ b, α b)
  let A : ℝ := ∑ a, α a * (x a) ^ 2
  let B : ℝ := ∑ a, α a * x a * y a
  let C : ℝ := ∑ a, α a * (y a) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg (x a))
  have hC : 0 ≤ C := by
    dsimp [C]
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg (y a))
  constructor
  · intro heq
    have hdet : B ^ 2 = A * C := by
      simpa [A, B, C, x, y] using heq
    by_cases hAzero : A = 0
    · left
      refine ⟨0, ?_⟩
      have hterms : ∀ a, α a * (x a) ^ 2 = 0 := by
        have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ α a * (x a) ^ 2 := by
          intro a ha
          exact mul_nonneg (hnonnegative a) (sq_nonneg _)
        intro a
        exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hAzero a
          (Finset.mem_univ a)
      intro a ha
      have hs : (x a) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (hterms a) with hα | hs
        · exact False.elim (ha hα)
        · exact hs
      have hx : x a = 0 := sq_eq_zero_iff.mp hs
      simp [x, hx]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
      by_cases hCzero : C = 0
      · right
        refine ⟨0, ?_⟩
        have hterms : ∀ a, α a * (y a) ^ 2 = 0 := by
          have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
              0 ≤ α a * (y a) ^ 2 := by
            intro a ha
            exact mul_nonneg (hnonnegative a) (sq_nonneg _)
          intro a
          exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hCzero a
            (Finset.mem_univ a)
        intro a ha
        have hs : (y a) ^ 2 = 0 := by
          rcases mul_eq_zero.mp (hterms a) with hα | hs
          · exact False.elim (ha hα)
          · exact hs
        have hy : y a = 0 := sq_eq_zero_iff.mp hs
        simp [y, hy]
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCzero)
        let t : ℝ := -B / C
        have hpoly : A + 2 * t * B + t ^ 2 * C = 0 := by
          dsimp [t]
          field_simp [ne_of_gt hCpos]
          nlinarith [hdet]
        have hexpand :
            (∑ a, α a * (x a + t * y a) ^ 2) =
              A + 2 * t * B + t ^ 2 * C := by
          dsimp [A, B, C]
          calc
            (∑ a, α a * (x a + t * y a) ^ 2) =
                ∑ a, (α a * x a ^ 2 +
                  2 * t * (α a * x a * y a) +
                  t ^ 2 * (α a * y a ^ 2)) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
            _ = (∑ a, α a * x a ^ 2) +
                  2 * t * (∑ a, α a * x a * y a) +
                  t ^ 2 * (∑ a, α a * y a ^ 2) := by
                    simp only [Finset.sum_add_distrib]
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsumzero : ∑ a, α a * (x a + t * y a) ^ 2 = 0 := by
          calc
            _ = A + 2 * t * B + t ^ 2 * C := hexpand
            _ = 0 := hpoly
        have hterms : ∀ a, α a * (x a + t * y a) ^ 2 = 0 := by
          have hn : ∀ a ∈ (Finset.univ : Finset (Fin k)),
              0 ≤ α a * (x a + t * y a) ^ 2 := by
            intro a ha
            exact mul_nonneg (hnonnegative a) (sq_nonneg _)
          intro a
          exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsumzero a
            (Finset.mem_univ a)
        left
        refine ⟨-t, ?_⟩
        intro a ha
        have hs : (x a + t * y a) ^ 2 = 0 := by
          rcases mul_eq_zero.mp (hterms a) with hα | hs
          · exact False.elim (ha hα)
          · exact hs
        have hz : x a + t * y a = 0 := sq_eq_zero_iff.mp hs
        dsimp [x, y] at hz ⊢
        linarith
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · change B ^ 2 = A * C
      have hAeq : A = r ^ 2 * C := by
        dsimp [A, C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hα : α a = 0
        · simp [hα]
        · have hxy : x a = r * y a := hr a hα
          rw [hxy]
          ring
      have hBeq : B = r * C := by
        dsimp [B, C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hα : α a = 0
        · simp [hα]
        · have hxy : x a = r * y a := hr a hα
          rw [hxy]
          ring
      rw [hAeq, hBeq]
      ring
    · change B ^ 2 = A * C
      have hBeq : B = r * A := by
        dsimp [A, B]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hα : α a = 0
        · simp [hα]
        · have hyx : y a = r * x a := hr a hα
          rw [hyx]
          ring
      have hCeq : C = r ^ 2 * A := by
        dsimp [C, A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hα : α a = 0
        · simp [hα]
        · have hyx : y a = r * x a := hr a hα
          rw [hyx]
          ring
      rw [hBeq, hCeq]
      ring


/--
The weighted centered variance of a finite real profile is exactly
one half of the normalized pairwise squared-difference sum. This
expresses ensemble dispersion without choosing a reference
coordinate and remains algebraically valid for signed weights.

**Assumptions:** a finite coordinate type, an arbitrary real profile,
arbitrary signed real weights, and nonzero total weight. No
positivity assumption on individual weights is required.
-/
theorem finiteWeightedVariance_pairwise_difference_identity
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a) *
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) =
      (1 / 2 : ℝ) *
        (∑ a, ∑ b, α a * α b * (c a - c b) ^ 2) := by
  classical
  let mass : ℝ := ∑ a, α a
  let first : ℝ := ∑ a, α a * c a
  let moment : ℝ := ∑ a, α a * c a ^ 2
  have hfirst :
      (∑ a, ∑ b, α a * α b * c a ^ 2) =
        mass * moment := by
    calc
      (∑ a, ∑ b, α a * α b * c a ^ 2) =
          ∑ a, ∑ b, α b * (α a * c a ^ 2) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = ∑ a, (∑ b, α b) * (α a * c a ^ 2) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul]
      _ = mass * moment := by
            simp [mass, moment, Finset.mul_sum]
  have hsecond :
      (∑ a, ∑ b, α a * α b * c b ^ 2) =
        mass * moment := by
    calc
      (∑ a, ∑ b, α a * α b * c b ^ 2) =
          ∑ a, α a * (∑ b, α b * c b ^ 2) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = mass * moment := by
            simp [mass, moment, ← Finset.sum_mul]
  have hcross :
      (∑ a, ∑ b, (α a * c a) * (α b * c b)) =
        first ^ 2 := by
    calc
      (∑ a, ∑ b, (α a * c a) * (α b * c b)) =
          (∑ a, α a * c a) * (∑ b, α b * c b) := by
            rw [Finset.sum_mul_sum]
      _ = first ^ 2 := by
            simp [first, pow_two]
  have hpair :
      (∑ a, ∑ b, α a * α b * (c a - c b) ^ 2) =
        2 * mass * moment - 2 * first ^ 2 := by
    calc
      (∑ a, ∑ b, α a * α b * (c a - c b) ^ 2) =
          (∑ a, ∑ b, α a * α b * c a ^ 2) +
            (∑ a, ∑ b, α a * α b * c b ^ 2) -
            2 * (∑ a, ∑ b, (α a * c a) * (α b * c b)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro b _
              ring
      _ = 2 * mass * moment - 2 * first ^ 2 := by
            rw [hfirst, hsecond, hcross]
            ring
  have hvariance :
      (∑ a, α a *
        (c a - first / mass) ^ 2) =
        moment - first * first / mass := by
    calc
      (∑ a, α a * (c a - first / mass) ^ 2) =
          ∑ a, α a * (c a - first / mass) *
            (c a - first / mass) := by
              apply Finset.sum_congr rfl
              intro a _
              ring
      _ = moment - first * first / mass := by
            simpa [mass, first, moment, pow_two, mul_assoc] using
              (finiteWeightedCrossCovariance_centered_eq_raw_moment
                (c := c) (d := c) (α := α) hmass)
  change mass *
      (∑ a, α a * (c a - first / mass) ^ 2) =
      (1 / 2 : ℝ) *
        (∑ a, ∑ b, α a * α b * (c a - c b) ^ 2)
  rw [hvariance, hpair]
  field_simp [show mass ≠ 0 by simpa [mass] using hmass]
  <;> ring


/--
The total mass times the centered finite weighted cross-covariance is
one half of the weighted double sum of pairwise profile differences.
This gives a reference-free pairwise representation of covariance,
generalizing the pairwise variance identity to two distinct profiles.

**Assumptions:** a finite coordinate type, two arbitrary real profiles,
arbitrary signed real weights, and nonzero total weight. No
positivity assumption on individual weights is required.
-/
theorem finiteWeightedCrossCovariance_pairwise_difference_identity
    {k : ℕ} (c d : Fin k → ℝ) (α : Fin k → ℝ)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a) *
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) *
        (d a - (∑ b, α b * d b) / (∑ b, α b))) =
      (1 / 2 : ℝ) *
        (∑ a, ∑ b, α a * α b * (c a - c b) * (d a - d b)) := by
  classical
  let mass : ℝ := ∑ a, α a
  let firstC : ℝ := ∑ a, α a * c a
  let firstD : ℝ := ∑ a, α a * d a
  let moment : ℝ := ∑ a, α a * c a * d a
  have hcc :
      (∑ a, ∑ b, α a * α b * (c a * d a)) =
        mass * moment := by
    calc
      (∑ a, ∑ b, α a * α b * (c a * d a)) =
          ∑ a, ∑ b, α b * (α a * (c a * d a)) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = ∑ a, (∑ b, α b) * (α a * (c a * d a)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul]
      _ = mass * moment := by
            simp [mass, moment, Finset.mul_sum, mul_assoc]
  have hdd :
      (∑ a, ∑ b, α a * α b * (c b * d b)) =
        mass * moment := by
    calc
      (∑ a, ∑ b, α a * α b * (c b * d b)) =
          ∑ a, α a * (∑ b, α b * (c b * d b)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = mass * moment := by
            simp [mass, moment, ← Finset.sum_mul, mul_assoc]
  have hcross :
      (∑ a, ∑ b, (α a * c a) * (α b * d b)) =
        firstC * firstD := by
    rw [Finset.sum_mul_sum]
  have hcross1 :
      (∑ a, ∑ b, α a * α b * (c a * d b)) =
        firstC * firstD := by
    rw [← hcross]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hcross2 :
      (∑ a, ∑ b, α a * α b * (c b * d a)) =
        firstC * firstD := by
    rw [Finset.sum_comm, ← hcross1]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hpair :
      (∑ a, ∑ b, α a * α b * (c a - c b) * (d a - d b)) =
        2 * mass * moment - 2 * firstC * firstD := by
    calc
      (∑ a, ∑ b, α a * α b * (c a - c b) * (d a - d b)) =
          (∑ a, ∑ b, α a * α b * (c a * d a)) +
          (∑ a, ∑ b, α a * α b * (c b * d b)) -
          (∑ a, ∑ b, α a * α b * (c a * d b)) -
          (∑ a, ∑ b, α a * α b * (c b * d a)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = 2 * mass * moment - 2 * firstC * firstD := by
            rw [hcc, hdd, hcross1, hcross2]
            ring
  have hraw :=
    finiteWeightedCrossCovariance_centered_eq_raw_moment
      (c := c) (d := d) (α := α) hmass
  change mass * _ = _
  rw [hraw, hpair]
  dsimp [mass, firstC, firstD, moment]
  field_simp [hmass]
  <;> ring


/--
For a finite signed weight family with positive total mass, the
centered weighted variance is nonnegative for every real profile if
and only if every coordinate weight is nonnegative. Thus positivity
of the total mass alone does not conceal negative coordinate weights.

**Assumptions:** a finite coordinate type and strictly positive total
weight. The profile is arbitrary; no coordinatewise sign condition is
assumed in the forward implication.
-/
theorem finiteWeightedVariance_nonnegative_for_all_profiles_iff_weights_nonnegative
    {k : ℕ} (α : Fin k → ℝ)
    (hmass : 0 < ∑ a, α a) :
    (∀ c : Fin k → ℝ,
      0 ≤ ∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) ↔
      ∀ a, 0 ≤ α a := by
  classical
  constructor
  · intro hall a
    by_contra hnot
    have hneg : α a < 0 := lt_of_not_ge hnot
    let e : Fin k → ℝ := fun b => if b = a then 1 else 0
    have hfirst : (∑ b, α b * e b) = α a := by
      simp [e]
    have hsecond : (∑ b, α b * e b * e b) = α a := by
      simp [e]
    have hsecond' : (∑ b, α b * (e b * e b)) = α a := by
      simpa [mul_assoc] using hsecond
    have hraw :=
      finiteWeightedCrossCovariance_centered_eq_raw_moment
        (c := e) (d := e) (α := α) (ne_of_gt hmass)
    have hvariance :
        (∑ b, α b *
          (e b - (∑ x, α x * e x) / (∑ x, α x)) ^ 2) =
          α a - α a * α a / (∑ x, α x) := by
      simpa [pow_two, hfirst, hsecond', mul_assoc] using hraw
    have hvariance_nonneg := hall e
    have hfactor :
        α a * ((∑ b, α b) - α a) < 0 :=
      mul_neg_of_neg_of_pos hneg (by linarith [hmass])
    have hformula :
        α a - α a * α a / (∑ b, α b) =
          (α a * ((∑ b, α b) - α a)) / (∑ b, α b) := by
      field_simp [ne_of_gt hmass]
      <;> ring
    have hvariance_neg :
        α a - α a * α a / (∑ b, α b) < 0 := by
      rw [hformula]
      exact div_neg_of_neg_of_pos hfactor hmass
    rw [hvariance] at hvariance_nonneg
    linarith
  · intro hnonnegative c
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg _)


/--
The centered weighted variance of a finite real profile vanishes
exactly when the profile is constant at its weighted mean on the
support of the weights. Coordinates with zero weight are unrestricted.

**Assumptions:** a finite coordinate type, nonnegative real weights,
and nonzero total weight.
-/
theorem finiteWeightedVariance_zero_iff_constant_on_support
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) = 0 ↔
      ∀ a, α a ≠ 0 →
        c a = (∑ b, α b * c b) / (∑ b, α b) := by
  classical
  let mean : ℝ := (∑ b, α b * c b) / (∑ b, α b)
  have hterms_nonnegative :
      ∀ a ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ α a * (c a - mean) ^ 2 := by
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg _)
  constructor
  · intro hzero a ha
    have hterm : α a * (c a - mean) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterms_nonnegative).mp hzero
        a (Finset.mem_univ a)
    have hsq : (c a - mean) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left ha
    have hcenter : c a - mean = 0 := (sq_eq_zero_iff.mp hsq)
    dsimp [mean] at hcenter ⊢
    linarith
  · intro hconstant
    apply Finset.sum_eq_zero
    intro a ha
    by_cases hα : α a = 0
    · simp [hα]
    · have hcenter : c a - mean = 0 := by
        rw [hconstant a hα]
        dsimp [mean]
        ring
      dsimp [mean] at hcenter
      simp [hcenter]



/--
A finite nonnegative weighted variance vanishes exactly when all
coordinates in the support carry the same profile value. This is a
pairwise, reference-free characterization: zero-weight coordinates
remain unrestricted.

**Assumptions:** a finite coordinate type, an arbitrary real profile,
nonnegative real weights, and nonzero total weight.
-/
theorem finiteWeightedVariance_zero_iff_pairwise_equal_on_support
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) = 0 ↔
      ∀ a b, α a ≠ 0 → α b ≠ 0 → c a = c b := by
  classical
  have hsupport :=
    finiteWeightedVariance_zero_iff_constant_on_support
      (c := c) (α := α) hnonnegative hmass
  constructor
  · intro hzero a b ha hb
    have hmean := hsupport.mp hzero
    rw [hmean a ha, hmean b hb]
  · intro hpairs
    apply hsupport.mpr
    obtain ⟨a₀, ha₀⟩ : ∃ a, α a ≠ 0 := by
      by_contra hnone
      have hall : ∀ a, α a = 0 := by
        intro a
        by_contra ha
        exact hnone ⟨a, ha⟩
      apply hmass
      calc
        (∑ a, α a) = ∑ a, (0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro a _
          exact hall a
        _ = 0 := by simp
    intro a ha
    have hconst : ∀ b, α b ≠ 0 → c b = c a₀ := by
      intro b hb
      exact hpairs b a₀ hb ha₀
    have hnum :
        (∑ b, α b * c b) = c a₀ * (∑ b, α b) := by
      calc
        (∑ b, α b * c b) =
            ∑ b, α b * c a₀ := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : α b = 0
              · simp [hb]
              · rw [hconst b hb]
        _ = c a₀ * (∑ b, α b) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    have hden : (∑ b, α b) ≠ 0 := hmass
    have hmean : (∑ b, α b * c b) / (∑ b, α b) = c a₀ := by
      rw [hnum]
      field_simp
    rw [hmean]
    exact hpairs a a₀ ha ha₀


/--
A finite weighted variance with nonnegative weights and positive
total mass is strictly positive exactly when two positively weighted
coordinates carry different profile values. This gives a strict
nondegeneracy criterion complementary to the zero-variance support
characterization.

**Assumptions:** a finite coordinate type, a real profile,
coordinatewise nonnegative real weights, and strictly positive total
weight.
-/
theorem finiteWeightedVariance_positive_iff_two_positive_weight_coordinates_differ
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (hnonnegative : ∀ a, 0 ≤ α a)
    (hmass : 0 < ∑ a, α a) :
    0 < ∑ a, α a *
      (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2 ↔
    ∃ a b, 0 < α a ∧ 0 < α b ∧ c a ≠ c b := by
  have hzero :=
    finiteWeightedVariance_zero_iff_pairwise_equal_on_support
      (c := c) (α := α) hnonnegative (ne_of_gt hmass)
  have hvariance_nonnegative :
      0 ≤ ∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2 := by
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hnonnegative a) (sq_nonneg _)
  constructor
  · intro hpositive
    by_contra hnone
    have hvanishes :
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) = 0 :=
      hzero.mpr (by
        intro a b ha hb
        by_contra hneq
        apply hnone
        exact ⟨a, b,
          lt_of_le_of_ne (hnonnegative a) (Ne.symm ha),
          lt_of_le_of_ne (hnonnegative b) (Ne.symm hb),
          hneq⟩)
    linarith
  · rintro ⟨a, b, ha, hb, hneq⟩
    by_contra hnot
    have hvanishes :
        (∑ j, α j *
          (c j - (∑ x, α x * c x) / (∑ x, α x)) ^ 2) = 0 :=
      le_antisymm (le_of_not_gt hnot) hvariance_nonnegative
    have hequal := hzero.mp hvanishes a b (ne_of_gt ha) (ne_of_gt hb)
    exact hneq hequal





/--
The centered finite weighted variance is covariant under affine
changes of the profile: translation does not affect it, while
multiplication by a real scale multiplies it by the square of that
scale.

**Assumptions:** a finite coordinate type, arbitrary real weights
with nonzero total mass, and arbitrary real affine parameters. The
weights need not be nonnegative.
-/
theorem finiteWeightedVariance_affine_covariant
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((r * c a + s) -
        (∑ b, α b * (r * c b + s)) / (∑ b, α b)) ^ 2) =
      r ^ 2 *
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) := by
  classical
  let mass : ℝ := ∑ a, α a
  let mean : ℝ := (∑ a, α a * c a) / mass
  have hmean :
      (∑ a, α a * (r * c a + s)) / mass = r * mean + s := by
    have hnum :
        (∑ a, α a * (r * c a + s)) =
          r * (∑ a, α a * c a) + s * mass := by
      calc
        (∑ a, α a * (r * c a + s)) =
            ∑ a, (r * (α a * c a) + α a * s) := by
              apply Finset.sum_congr rfl
              intro a _
              ring
        _ = r * (∑ a, α a * c a) + s * mass := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul]
              ring
    dsimp [mean]
    rw [hnum]
    field_simp [mass, hmass]
    <;> ring
  calc
    (∑ a, α a *
      ((r * c a + s) -
        (∑ b, α b * (r * c b + s)) / (∑ b, α b)) ^ 2) =
        ∑ a, α a * (r * (c a - mean)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hmean]
          dsimp [mean]
          ring
    _ = ∑ a, r ^ 2 * (α a * (c a - mean) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = r ^ 2 *
        (∑ a, α a * (c a - mean) ^ 2) := by
          rw [Finset.mul_sum]
    _ = r ^ 2 *
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) := by
          rfl


/--
An affine change of a finite profile preserves its centered weighted
variance exactly when its scale has unit square or the original
centered variance is zero. This separates genuine variance-preserving
affine maps from the degenerate zero-variance case.

**Assumptions:** a finite coordinate type, arbitrary real profile and
signed real weights with nonzero total mass, and arbitrary real
affine scale and translation parameters.
-/
theorem finiteWeightedVariance_affine_invariant_iff_unit_scale_or_zero
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hmass : (∑ a, α a) ≠ 0) :
    (∑ a, α a *
      ((r * c a + s) -
        (∑ b, α b * (r * c b + s)) / (∑ b, α b)) ^ 2) =
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) ↔
      r ^ 2 = 1 ∨
        (∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) = 0 := by
  have hcov := finiteWeightedVariance_affine_covariant
    (c := c) (α := α) (r := r) (s := s) hmass
  constructor
  · intro hinvariant
    rw [hcov] at hinvariant
    have hproduct :
        (r ^ 2 - 1) *
          (∑ a, α a *
            (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hproduct with hscale | hvariance
    · left
      linarith
    · right
      exact hvariance
  · rintro (hscale | hvariance)
    · rw [hcov, hscale]
      ring
    · rw [hcov, hvariance]
      ring


/--
Every nondegenerate real affine change of a finite profile preserves
the strict sign of its centered weighted variance, including for
signed weights: positive variance remains positive and negative
variance remains negative. The nonzero scale assumption is essential,
since a zero scale collapses every profile to zero variance.

**Assumptions:** a finite coordinate type, an arbitrary real profile,
arbitrary signed real weights with nonzero total mass, and a nonzero
real affine scale; the translation parameter is unrestricted.
-/
theorem finiteWeightedVariance_affine_strict_sign_preserved
    {k : ℕ} (c : Fin k → ℝ) (α : Fin k → ℝ)
    (r s : ℝ) (hmass : (∑ a, α a) ≠ 0) (hr : r ≠ 0) :
    (0 <
      ∑ a, α a *
        ((r * c a + s) -
          (∑ b, α b * (r * c b + s)) / (∑ b, α b)) ^ 2 ↔
      0 <
        ∑ a, α a *
          (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) ∧
    ((∑ a, α a *
        ((r * c a + s) -
          (∑ b, α b * (r * c b + s)) / (∑ b, α b)) ^ 2) < 0 ↔
      (∑ a, α a *
        (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2) < 0) := by
  have hcov := finiteWeightedVariance_affine_covariant
    (c := c) (α := α) (r := r) (s := s) hmass
  have hscale : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  constructor
  · rw [hcov]
    exact (mul_pos_iff_of_pos_left hscale)
  · rw [hcov]
    simpa using (mul_lt_mul_left hscale
      (b := ∑ a, α a * (c a - (∑ b, α b * c b) / (∑ b, α b)) ^ 2)
      (c := (0 : ℝ)))


/--
The cross-covariance of two finite profiles transported by independent
time-varying affine updates vanishes at the end of an interval exactly
when at least one cumulative scale product is zero or the initial
cross-covariance was already zero. Thus covariance can be annihilated
by either profile's degenerate affine evolution, and otherwise its
zero/nonzero status is preserved.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two real profile histories satisfying
independent affine recurrences on an ordered finite interval. No
positivity or nonzero condition is imposed on individual stage scales.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_zero_iff_scale_product_or_initial_zero
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (∑ i, α i *
      (x b i - (∑ j, α j * x b j) / (∑ j, α j)) *
      (y b i - (∑ j, α j * y b j) / (∑ j, α j))) = 0 ↔
      (∏ t ∈ Finset.range (b - a), p (a + t)) = 0 ∨
      (∏ t ∈ Finset.range (b - a), q (a + t)) = 0 ∨
      (∑ i, α i *
        (x a i - (∑ j, α j * x a j) / (∑ j, α j)) *
        (y a i - (∑ j, α j * y a j) / (∑ j, α j))) = 0 := by
  have htransport :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  rw [htransport]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hscale | hinitial
    · rcases mul_eq_zero.mp hscale with hp | hq
      · exact Or.inl hp
      · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hinitial)
  · rintro (hp | hq | hinitial)
    · simp [hp]
    · simp [hq]
    · simp [hinitial]


/--
The determinant of the two-profile weighted covariance Gram matrix
scales by the square of the product of the two independent cumulative
affine scale factors. Independent translations do not affect the
centered covariance entries, while each profile's scale acts on its
corresponding row and column.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent time-varying affine updates, and an ordered finite time
interval. No positivity or nonzero condition is imposed on individual
stage scales.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_scaling
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     cov (x b) (x b) * cov (y b) (y b) -
       cov (x b) (y b) * cov (y b) (x b)) =
      ((∏ t ∈ Finset.range (b - a), p (a + t)) ^ 2 *
        (∏ t ∈ Finset.range (b - a), q (a + t)) ^ 2) *
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ i, α i *
          (f i - (∑ j, α j * f j) / (∑ j, α j)) *
          (g i - (∑ j, α j * g j) / (∑ j, α j))
       cov (x a) (x a) * cov (y a) (y a) -
         cov (x a) (y a) * cov (y a) (x a)) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hxx :
      cov (x b) (x b) = P * P * cov (x a) (x a) := by
    simpa [cov, P] using
      (finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
        (α := α) (p := p) (q := p) (u := u) (v := u)
        (x := x) (y := x) (a := a) (b := b) hmass hab hxstep hxstep)
  have hyy :
      cov (y b) (y b) = Q * Q * cov (y a) (y a) := by
    simpa [cov, Q] using
      (finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
        (α := α) (p := q) (q := q) (u := v) (v := v)
        (x := y) (y := y) (a := a) (b := b) hmass hab hystep hystep)
  have hxy :
      cov (x b) (y b) = P * Q * cov (x a) (y a) := by
    simpa [cov, P, Q] using
      (finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
        (α := α) (p := p) (q := q) (u := u) (v := v)
        (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep)
  have hyx :
      cov (y b) (x b) = Q * P * cov (y a) (x a) := by
    simpa [cov, P, Q] using
      (finiteWeightedCrossCovariance_finite_independent_affine_interval_covariant
        (α := α) (p := q) (q := p) (u := v) (v := u)
        (x := y) (y := x) (a := a) (b := b) hmass hab hystep hxstep)
  change gramDet (x b) (y b) =
    (P ^ 2 * Q ^ 2) * gramDet (x a) (y a)
  dsimp [gramDet]
  rw [hxx, hyy, hxy, hyx]
  ring


/--
The two-profile weighted covariance Gram determinant at the end of a
finite interval is nonzero exactly when the initial Gram determinant
is nonzero and both independent cumulative affine scale products are
nonzero. This characterizes all degeneracies, including those caused
by either profile's time-varying affine evolution.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent affine recurrences on an ordered finite interval. No
positivity or nonzero condition is imposed on individual stage scales.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_zero_iff_scale_or_initial_degenerate
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
       fun f g => cov f f * cov g g - cov f g * cov g f
     gramDet (x b) (y b) ≠ 0) ↔
      (∏ t ∈ Finset.range (b - a), p (a + t)) ≠ 0 ∧
      (∏ t ∈ Finset.range (b - a), q (a + t)) ≠ 0 ∧
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ i, α i *
          (f i - (∑ j, α j * f j) / (∑ j, α j)) *
          (g i - (∑ j, α j * g j) / (∑ j, α j))
       let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
         fun f g => cov f f * cov g g - cov f g * cov g f
       gramDet (x a) (y a) ≠ 0) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hscale :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_scaling
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  change gramDet (x b) (y b) ≠ 0 ↔
    P ≠ 0 ∧ Q ≠ 0 ∧ gramDet (x a) (y a) ≠ 0
  have hscale' :
      gramDet (x b) (y b) =
        P ^ 2 * Q ^ 2 * gramDet (x a) (y a) := hscale
  rw [hscale']
  constructor
  · intro h
    have hprod : P ^ 2 * Q ^ 2 * gramDet (x a) (y a) ≠ 0 := h
    have hP : P ^ 2 ≠ 0 := by
      intro hz
      apply hprod
      simp [hz]
    have hQ : Q ^ 2 ≠ 0 := by
      intro hz
      apply hprod
      simp [hz]
    have hG : gramDet (x a) (y a) ≠ 0 := by
      intro hz
      apply hprod
      simp [hz]
    exact ⟨fun hz => hP (by simp [hz]),
      fun hz => hQ (by simp [hz]), hG⟩
  · rintro ⟨hP, hQ, hG⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hP) (pow_ne_zero 2 hQ)) hG


/--
The initial and final weighted covariance Gram determinants of two
profiles evolving under independent finite affine recurrences have
the same sign in the weak sense: their product is nonnegative.
The cumulative scale factors may vanish, in which case the final
Gram determinant is zero.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent affine recurrences on an ordered finite time interval.
No positivity or nonzero condition is imposed on individual stage
scales.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_sign_coherence
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
       fun f g => cov f f * cov g g - cov f g * cov g f
     gramDet (x a) (y a) * gramDet (x b) (y b)) ≥ 0 := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hscale :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_scaling
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  change 0 ≤ gramDet (x a) (y a) * gramDet (x b) (y b)
  have hscale' :
      gramDet (x b) (y b) =
        P ^ 2 * Q ^ 2 * gramDet (x a) (y a) := hscale
  rw [hscale']
  have hfactor : 0 ≤ P ^ 2 * Q ^ 2 :=
    mul_nonneg (sq_nonneg P) (sq_nonneg Q)
  calc
    0 ≤ (P ^ 2 * Q ^ 2) *
        (gramDet (x a) (y a) ^ 2) :=
      mul_nonneg hfactor (sq_nonneg _)
    _ = gramDet (x a) (y a) *
        ((P ^ 2 * Q ^ 2) * gramDet (x a) (y a)) := by ring



/--
The product of the initial and final weighted covariance Gram
determinants is strictly positive exactly when the initial Gram
determinant and both cumulative independent affine scale products are
nonzero. Thus strict sign coherence is characterized by the absence
of every possible degeneracy, not merely by nonnegativity.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent affine recurrences on an ordered finite time interval.
Individual stage scales may vanish; no positivity assumption is made.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_product_positive_iff_nonzero_scales_and_initial
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
       fun f g => cov f f * cov g g - cov f g * cov g f
     gramDet (x a) (y a) * gramDet (x b) (y b)) > 0 ↔
      (∏ t ∈ Finset.range (b - a), p (a + t)) ≠ 0 ∧
      (∏ t ∈ Finset.range (b - a), q (a + t)) ≠ 0 ∧
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ i, α i *
          (f i - (∑ j, α j * f j) / (∑ j, α j)) *
          (g i - (∑ j, α j * g j) / (∑ j, α j))
       let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
         fun f g => cov f f * cov g g - cov f g * cov g f
       gramDet (x a) (y a) ≠ 0) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hscale :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_scaling
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  change gramDet (x a) (y a) * gramDet (x b) (y b) > 0 ↔
    P ≠ 0 ∧ Q ≠ 0 ∧ gramDet (x a) (y a) ≠ 0
  have hscale' :
      gramDet (x b) (y b) =
        P ^ 2 * Q ^ 2 * gramDet (x a) (y a) := hscale
  rw [hscale']
  constructor
  · intro h
    have hP : P ≠ 0 := by
      intro hz
      apply (ne_of_gt h)
      simp [hz]
    have hQ : Q ≠ 0 := by
      intro hz
      apply (ne_of_gt h)
      simp [hz]
    have hG : gramDet (x a) (y a) ≠ 0 := by
      intro hz
      apply (ne_of_gt h)
      simp [hz]
    exact ⟨hP, hQ, hG⟩
  · rintro ⟨hP, hQ, hG⟩
    have hP' : 0 < P ^ 2 := sq_pos_of_ne_zero hP
    have hQ' : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
    have hG' : 0 < gramDet (x a) (y a) ^ 2 :=
      sq_pos_of_ne_zero hG
    calc
      0 < (P ^ 2 * Q ^ 2) * gramDet (x a) (y a) ^ 2 :=
        mul_pos (mul_pos hP' hQ') hG'
      _ = gramDet (x a) (y a) *
          (P ^ 2 * Q ^ 2 * gramDet (x a) (y a)) := by ring


/--
The two-profile weighted covariance Gram determinant is preserved
across a finite interval exactly when the initial Gram determinant
vanishes or the product of the two cumulative affine scale factors
has unit squared magnitude. This distinguishes genuine preservation
from degeneracy: translations cancel under centering, while the two
independent profile scales act multiplicatively on the Gram area.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent time-varying affine recurrences on an ordered finite
interval. Individual stage scales may vanish; no positivity or
nonvanishing assumption is imposed.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_invariant_iff_unit_scale_product_or_initial_zero
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
       fun f g => cov f f * cov g g - cov f g * cov g f
     gramDet (x b) (y b) = gramDet (x a) (y a)) ↔
      ((∏ t ∈ Finset.range (b - a), p (a + t)) ^ 2 *
        (∏ t ∈ Finset.range (b - a), q (a + t)) ^ 2 = 1 ∨
       (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
         ∑ i, α i *
           (f i - (∑ j, α j * f j) / (∑ j, α j)) *
           (g i - (∑ j, α j * g j) / (∑ j, α j))
        let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
          fun f g => cov f f * cov g g - cov f g * cov g f
        gramDet (x a) (y a) = 0)) := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hscale :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_scaling
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  change gramDet (x b) (y b) = gramDet (x a) (y a) ↔
    (P ^ 2 * Q ^ 2 = 1 ∨ gramDet (x a) (y a) = 0)
  have hscale' :
      gramDet (x b) (y b) =
        (P ^ 2 * Q ^ 2) * gramDet (x a) (y a) := hscale
  rw [hscale']
  constructor
  · intro h
    have hzero :
        (P ^ 2 * Q ^ 2 - 1) * gramDet (x a) (y a) = 0 := by
      nlinarith [h]
    rcases mul_eq_zero.mp hzero with hfactor | hinitial
    · exact Or.inl (by linarith)
    · exact Or.inr hinitial
  · rintro (hfactor | hinitial)
    · rw [hfactor]
      ring
    · simp [hinitial]



/--
For a nondegenerate initial weighted covariance Gram matrix, preservation
of the Gram determinant under independent finite affine evolutions is
equivalent to the signed product of the two cumulative profile scales
being either +1 or -1. The two alternatives distinguish orientation-
preserving and orientation-reversing unit-area transport.

**Assumptions:** a finite profile index type, arbitrary signed real
weights with nonzero total mass, two profile histories satisfying
independent time-varying affine recurrences on an ordered finite
interval, and a nonzero initial covariance Gram determinant. Individual
stage scales may vanish; no positivity assumption is imposed.
-/
theorem finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_invariant_iff_signed_unit_scale_product_of_initial_nondegenerate
    {k : ℕ} (α : Fin k → ℝ)
    (p q u v : ℕ → ℝ)
    (x y : ℕ → Fin k → ℝ) (a b : ℕ)
    (hmass : (∑ i, α i) ≠ 0) (hab : a ≤ b)
    (hxstep : ∀ t i, x (t + 1) i = p t * x t i + u t)
    (hystep : ∀ t i, y (t + 1) i = q t * y t i + v t)
    (hinitial :
      (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
        ∑ i, α i *
          (f i - (∑ j, α j * f j) / (∑ j, α j)) *
          (g i - (∑ j, α j * g j) / (∑ j, α j))
       let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
         fun f g => cov f f * cov g g - cov f g * cov g f
       gramDet (x a) (y a) ≠ 0)) :
    (let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
      ∑ i, α i *
        (f i - (∑ j, α j * f j) / (∑ j, α j)) *
        (g i - (∑ j, α j * g j) / (∑ j, α j))
     let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
       fun f g => cov f f * cov g g - cov f g * cov g f
     gramDet (x b) (y b) = gramDet (x a) (y a)) ↔
      (∏ t ∈ Finset.range (b - a), p (a + t)) *
        (∏ t ∈ Finset.range (b - a), q (a + t)) = 1 ∨
      (∏ t ∈ Finset.range (b - a), p (a + t)) *
        (∏ t ∈ Finset.range (b - a), q (a + t)) = -1 := by
  classical
  let cov : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun f g =>
    ∑ i, α i *
      (f i - (∑ j, α j * f j) / (∑ j, α j)) *
      (g i - (∑ j, α j * g j) / (∑ j, α j))
  let gramDet : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun f g => cov f f * cov g g - cov f g * cov g f
  let P : ℝ := ∏ t ∈ Finset.range (b - a), p (a + t)
  let Q : ℝ := ∏ t ∈ Finset.range (b - a), q (a + t)
  have hiff :=
    finiteWeightedCrossCovariance_finite_independent_affine_interval_gram_determinant_invariant_iff_unit_scale_product_or_initial_zero
      (α := α) (p := p) (q := q) (u := u) (v := v)
      (x := x) (y := y) (a := a) (b := b) hmass hab hxstep hystep
  change (gramDet (x b) (y b) = gramDet (x a) (y a)) ↔
    (P * Q = 1 ∨ P * Q = -1)
  have hiff' :
      (gramDet (x b) (y b) = gramDet (x a) (y a)) ↔
        (P ^ 2 * Q ^ 2 = 1 ∨ gramDet (x a) (y a) = 0) := by
    simpa [P, Q, cov, gramDet] using hiff
  have hnonzero : gramDet (x a) (y a) ≠ 0 := by
    simpa [cov, gramDet] using hinitial
  constructor
  · intro h
    have hcases := hiff'.mp h
    rcases hcases with hunit | hzero
    · have hfactor : (P * Q - 1) * (P * Q + 1) = 0 := by
        nlinarith [hunit]
      rcases mul_eq_zero.mp hfactor with hpos | hneg
      · left
        linarith
      · right
        linarith
    · exact False.elim (hnonzero hzero)
  · rintro (hpos | hneg)
    · apply hiff'.mpr
      left
      nlinarith [hpos]
    · apply hiff'.mpr
      left
      nlinarith [hneg]

end CRPCRD.SpatialClosure