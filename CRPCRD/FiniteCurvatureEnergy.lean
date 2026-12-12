import Mathlib

/-!
# Finite-dimensional curvature-energy estimate

A finite inner-product-space analogue of Proposition 22.22 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The result isolates the algebraic energy estimate used by the paper:
if the codifferential is adjoint to the curvature map, then the
instantaneous curvature-energy pairing for
A_dot = -η δF + coupling C is
-η ‖δF‖² + coupling ⟪δF,C⟫, and Young's inequality gives the dissipation/source
bound.

This is an abstract finite inner-product-space identity. It does not
construct differential forms, a Hodge star, an exterior derivative,
a codifferential on a manifold, or solutions of the coupled PDE.
-/

namespace CRPCRD

/-- A curvature map and its adjoint codifferential on real inner
product spaces. -/
structure FiniteCurvatureAdjunction
    (A F : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  d : A →ₗ[ℝ] F
  δ : F →ₗ[ℝ] A
  adjoint : ∀ a : A, ∀ f : F,
    ⟪d a, f⟫_ℝ = ⟪a, δ f⟫_ℝ

/-- The connection velocity in the finite curvature-feedback model. -/
def finiteConnectionVelocity
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (curvature : F) (source : A) : A :=
  -η • D.δ curvature + coupling • source

/-- The curvature-energy pairing equals the damping term plus
the source term. This is the finite algebraic counterpart of
the equality in Proposition 22.22. -/
theorem finiteCurvatureEnergyPairing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (curvature : F) (source : A) :
    ⟪curvature, D.d (finiteConnectionVelocity D η coupling curvature source)⟫_ℝ =
      -η * ‖D.δ curvature‖ ^ 2 +
        coupling * ⟪D.δ curvature, source⟫_ℝ := by
  rw [real_inner_comm curvature (D.d (finiteConnectionVelocity D η coupling curvature source))]
  rw [D.adjoint]
  simp only [finiteConnectionVelocity, map_add, map_smul]
  simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm source (D.δ curvature)]
  ring

/-- Young's inequality bounds the source contribution in the
finite curvature-energy estimate. -/
theorem finiteCurvatureEnergyPairing_le
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η coupling : ℝ) (hη : 0 < η) (curvature : F) (source : A) :
    ⟪curvature, D.d (finiteConnectionVelocity D η coupling curvature source)⟫_ℝ ≤
      -(η / 2) * ‖D.δ curvature‖ ^ 2 +
        (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
  rw [finiteCurvatureEnergyPairing]
  have hinner := abs_real_inner_le_norm (D.δ curvature) source
  have habs : |coupling * ⟪D.δ curvature, source⟫_ℝ| ≤
      |coupling| * (‖D.δ curvature‖ * ‖source‖) := by
    calc
      |coupling * ⟪D.δ curvature, source⟫_ℝ| =
          |coupling| * |⟪D.δ curvature, source⟫_ℝ| := abs_mul _ _
      _ ≤ |coupling| * (‖D.δ curvature‖ * ‖source‖) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg coupling)
  have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hsqrt_sq : (Real.sqrt η) ^ 2 = η :=
    Real.sq_sqrt (le_of_lt hη)
  have hyoung :
      |coupling| * (‖D.δ curvature‖ * ‖source‖) ≤
        (η / 2) * ‖D.δ curvature‖ ^ 2 +
          (coupling ^ 2 / (2 * η)) * ‖source‖ ^ 2 := by
    have hsq := sq_nonneg
      (Real.sqrt η * ‖D.δ curvature‖ -
        (|coupling| / Real.sqrt η * ‖source‖))
    nlinarith [sq_abs coupling, sq_nonneg (‖D.δ curvature‖),
      sq_nonneg ‖source‖]
  have hterm :
      coupling * ⟪D.δ curvature, source⟫_ℝ ≤
        |coupling| * (‖D.δ curvature‖ * ‖source‖) :=
    le_trans (le_abs_self _) habs
  nlinarith

end CRPCRD
