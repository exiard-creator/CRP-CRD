import Mathlib

/-!
# Finite-dimensional curvature-energy estimate

A finite inner-product-space analogue of Proposition 22.22 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The result isolates the algebraic energy estimate used by the paper:
if the codifferential is adjoint to the curvature map, then the
instantaneous curvature-energy pairing for
A_dot = -η δF + λ C is
-η ‖δF‖² + λ ⟪δF,C⟫, and Young's inequality gives the stated
dissipation/source bound.

This is an abstract finite inner-product-space identity. It does not
construct differential forms, a Hodge star, an exterior derivative,
a codifferential on a manifold, or solutions of the coupled PDE.
-/

namespace CRPCRD

open Real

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
    (η λ : ℝ) (curvature source : F) : A :=
  -η • D.δ curvature + λ • D.δ source

/-- The curvature-energy pairing equals the damping term plus
the source term. This is the finite algebraic counterpart of
the equality in Proposition 22.22. -/
theorem finiteCurvatureEnergyPairing
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η λ : ℝ) (curvature source : F) :
    ⟪curvature, D.d (finiteConnectionVelocity D η λ curvature source)⟫_ℝ =
      -η * ‖D.δ curvature‖ ^ 2 +
        λ * ⟪D.δ curvature, D.δ source⟫_ℝ := by
  rw [map_add, map_smul, map_smul, D.adjoint, D.adjoint]
  simp only [inner_add_right, inner_smul_right]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Young's inequality bounds the source contribution in the
finite curvature-energy estimate. -/
theorem finiteCurvatureEnergyPairing_le
    {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (D : FiniteCurvatureAdjunction A F)
    (η λ : ℝ) (hη : 0 < η) (curvature source : F) :
    ⟪curvature, D.d (finiteConnectionVelocity D η λ curvature source)⟫_ℝ ≤
      -(η / 2) * ‖D.δ curvature‖ ^ 2 +
        (λ ^ 2 / (2 * η)) * ‖D.δ source‖ ^ 2 := by
  rw [finiteCurvatureEnergyPairing]
  have hinner := abs_real_inner_le_norm (D.δ curvature) (D.δ source)
  have hyoung :
      λ * ⟪D.δ curvature, D.δ source⟫_ℝ ≤
        (η / 2) * ‖D.δ curvature‖ ^ 2 +
          (λ ^ 2 / (2 * η)) * ‖D.δ source‖ ^ 2 := by
    have habs : |λ * ⟪D.δ curvature, D.δ source⟫_ℝ| ≤
        |λ| * (‖D.δ curvature‖ * ‖D.δ source‖) := by
      calc
        |λ * ⟪D.δ curvature, D.δ source⟫_ℝ| =
            |λ| * |⟪D.δ curvature, D.δ source⟫_ℝ| := abs_mul _ _
        _ ≤ |λ| * (‖D.δ curvature‖ * ‖D.δ source‖) :=
          mul_le_mul_of_nonneg_left hinner (abs_nonneg λ)
    have hsq := sq_nonneg
      ((Real.sqrt η * ‖D.δ curvature‖) -
        (|λ| / Real.sqrt η * ‖D.δ source‖))
    have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
    have hsqrt_sq : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
    have hmul :
        |λ| * (‖D.δ curvature‖ * ‖D.δ source‖) ≤
          (η / 2) * ‖D.δ curvature‖ ^ 2 +
            (λ ^ 2 / (2 * η)) * ‖D.δ source‖ ^ 2 := by
      nlinarith [sq_nonneg (‖D.δ curvature‖),
        sq_nonneg (‖D.δ source‖), sq_nonneg λ]
    exact le_trans (le_of_abs_le habs) hmul
  nlinarith

end CRPCRD
