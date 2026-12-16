import Mathlib

/-!
# Discrete gauge-covariant complex derivative

A finite edge-cochain specialization of the local covariance in
Theorem 22.5 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

A vertex phase transforms the complex field and the edge connection
together. The discrete covariant difference then transforms by the
phase at its target vertex. This is the finite link-variable analogue
of D_{A'}ψ' = exp(iθ)D_Aψ. The real/imaginary one-form wedge and its
manifold Hodge output are not constructed here.
-/

namespace CRPCRD

noncomputable section

/-- Unit-modulus complex phase associated with a real angle. -/
def finiteUnitPhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

/-- Multiplicativity of the finite phase under addition of angles. -/
theorem finiteUnitPhase_add (α β : ℝ) :
    finiteUnitPhase (α + β) =
      finiteUnitPhase α * finiteUnitPhase β := by
  simp [finiteUnitPhase, Complex.exp_add, mul_add]

/-- A phase and its inverse-angle phase multiply to one. -/
theorem finiteUnitPhase_neg_mul (θ : ℝ) :
    finiteUnitPhase (-θ) * finiteUnitPhase θ = 1 := by
  rw [← finiteUnitPhase_add]
  simp [finiteUnitPhase]

/-- Oriented area of the real/imaginary components of two complex values. -/
def finiteComplexPairWedge (z w : ℂ) : ℝ :=
  z.re * w.im - z.im * w.re

/-- Multiplication of both components by a unit complex scalar
preserves their real/imaginary wedge. -/
theorem finiteComplexPairWedge_mul_unit
    (u z w : ℂ)
    (hunit : u.re ^ 2 + u.im ^ 2 = 1) :
    finiteComplexPairWedge (u * z) (u * w) =
      finiteComplexPairWedge z w := by
  calc
    finiteComplexPairWedge (u * z) (u * w) =
        (u.re ^ 2 + u.im ^ 2) *
          finiteComplexPairWedge z w := by
            simp [finiteComplexPairWedge, Complex.mul_re, Complex.mul_im]
            ring
    _ = finiteComplexPairWedge z w := by
      rw [hunit]
      ring

/-- Gauge transformation of a complex field on vertices. -/
def finiteComplexGaugeTransform
    {V : Type*} (ψ : V → ℂ) (θ : V → ℝ) : V → ℂ :=
  fun x => finiteUnitPhase (θ x) * ψ x

/-- Gauge transformation of a real edge connection. -/
def finiteLinkGaugeTransform
    {V : Type*} (A : V → V → ℝ) (θ : V → ℝ) : V → V → ℝ :=
  fun x y => A x y + θ y - θ x

/-- Discrete link-covariant difference of a complex vertex field. -/
def finiteCovariantDifference
    {V : Type*} (A : V → V → ℝ) (ψ : V → ℂ) (x y : V) : ℂ :=
  ψ y - finiteUnitPhase (A x y) * ψ x

/-- The discrete covariant difference transforms by the phase at
the target vertex. -/
theorem finiteCovariantDifference_gauge_covariant
    {V : Type*} (A : V → V → ℝ) (ψ : V → ℂ)
    (θ : V → ℝ) (x y : V) :
    finiteCovariantDifference (finiteLinkGaugeTransform A θ)
      (finiteComplexGaugeTransform ψ θ) x y =
    finiteUnitPhase (θ y) * finiteCovariantDifference A ψ x y := by
  have hphase :
      finiteUnitPhase (A x y + θ y - θ x) *
          finiteUnitPhase (θ x) =
        finiteUnitPhase (θ y) * finiteUnitPhase (A x y) := by
    have hdecomp :
        A x y + θ y - θ x = (A x y + θ y) + (-θ x) := by ring
    rw [hdecomp, finiteUnitPhase_add, finiteUnitPhase_add]
    calc
      (finiteUnitPhase (A x y) * finiteUnitPhase (θ y) *
          finiteUnitPhase (-θ x)) * finiteUnitPhase (θ x) =
        finiteUnitPhase (A x y) * finiteUnitPhase (θ y) *
          (finiteUnitPhase (-θ x) * finiteUnitPhase (θ x)) := by ring
      _ = finiteUnitPhase (θ y) * finiteUnitPhase (A x y) := by
        rw [finiteUnitPhase_neg_mul]
        ring
  have hprod :
      finiteUnitPhase (A x y + θ y - θ x) *
          (finiteUnitPhase (θ x) * ψ x) =
        (finiteUnitPhase (θ y) * finiteUnitPhase (A x y)) * ψ x := by
    calc
      finiteUnitPhase (A x y + θ y - θ x) *
          (finiteUnitPhase (θ x) * ψ x) =
        (finiteUnitPhase (A x y + θ y - θ x) *
          finiteUnitPhase (θ x)) * ψ x := by ring
      _ = (finiteUnitPhase (θ y) * finiteUnitPhase (A x y)) * ψ x := by
        rw [hphase]
  unfold finiteCovariantDifference finiteLinkGaugeTransform
    finiteComplexGaugeTransform
  rw [hprod]
  ring

end

end CRPCRD
