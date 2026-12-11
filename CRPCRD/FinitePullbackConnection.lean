import Mathlib

/-!
# Discrete pullback of connections and curvature

An algebraic simplicial analogue of Proposition 11.2 in
"Omnidirectional Complementary Relational Dynamics".

A connection is represented by a real-valued edge 1-cochain and a
gauge parameter by a vertex 0-cochain. Pullback along a map of vertex
sets commutes with gauge transformation and with the triangle
curvature operator. This captures the chain-level identities behind
q* (A + dχ) = q*A + d(χ ∘ q) and q*(dA) = d(q*A).

This module does not construct smooth manifolds, differential forms,
principal bundles, or continuum exterior derivatives.
-/

namespace CRPCRD.Omnidirectional

/-- A real-valued discrete connection on oriented vertex pairs. -/
abbrev DiscreteConnection (V : Type*) := V → V → ℝ

/-- A real-valued gauge parameter on vertices. -/
abbrev DiscreteGaugeParameter (V : Type*) := V → ℝ

/-- Discrete exterior derivative of a vertex function on an edge. -/
def discreteGaugeDifferential
    {V : Type*} (χ : DiscreteGaugeParameter V) (i j : V) : ℝ :=
  χ j - χ i

/-- Add an exact discrete 1-cochain to a connection. -/
def discreteGaugeTransform
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) : DiscreteConnection V :=
  fun i j => A i j + discreteGaugeDifferential χ i j

/-- Pull a vertex scalar back along a map of vertex sets. -/
def discretePullbackScalar
    {M Q : Type*} (q : M → Q) (χ : DiscreteGaugeParameter Q) :
    DiscreteGaugeParameter M :=
  fun x => χ (q x)

/-- Pull a discrete connection back along a map of vertex sets. -/
def discretePullbackConnection
    {M Q : Type*} (q : M → Q) (A : DiscreteConnection Q) :
    DiscreteConnection M :=
  fun x y => A (q x) (q y)

/-- Pullback commutes with adding a discrete gauge differential. -/
theorem discretePullbackConnection_gauge
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q) :
    discretePullbackConnection q (discreteGaugeTransform A χ) =
      discreteGaugeTransform (discretePullbackConnection q A)
        (discretePullbackScalar q χ) := by
  funext x y
  simp [discretePullbackConnection, discreteGaugeTransform,
    discretePullbackScalar, discreteGaugeDifferential]

/-- The discrete triangle curvature (the coboundary of an edge cochain). -/
def discreteTriangleCurvature
    {V : Type*} (A : DiscreteConnection V) (i j k : V) : ℝ :=
  A j k - A i k + A i j

/-- Curvature is invariant under an exact discrete gauge change. -/
theorem discreteTriangleCurvature_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k : V) :
    discreteTriangleCurvature (discreteGaugeTransform A χ) i j k =
      discreteTriangleCurvature A i j k := by
  simp [discreteTriangleCurvature, discreteGaugeTransform,
    discreteGaugeDifferential]
  ring

/-- The triangle curvature of a pulled-back connection is the
pullback of the original triangle curvature. -/
theorem discretePullbackCurvature
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) x y z =
      discreteTriangleCurvature A (q x) (q y) (q z) := rfl

/-- Pullback of a connection is functorial under composition of maps. -/
theorem discretePullbackConnection_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) :
    discretePullbackConnection (q ∘ p) A =
      discretePullbackConnection p
        (discretePullbackConnection q A) := rfl

/-- Pullback of a vertex gauge parameter is functorial under composition. -/
theorem discretePullbackScalar_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (χ : DiscreteGaugeParameter Q) :
    discretePullbackScalar (q ∘ p) χ =
      discretePullbackScalar p (discretePullbackScalar q χ) := rfl

/-- The pulled-back curvature remains unchanged by a pulled-back
gauge transformation. -/
theorem discretePullbackCurvature_gauge_invariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (x y z : M) :
    discreteTriangleCurvature
      (discretePullbackConnection q (discreteGaugeTransform A χ))
      x y z =
    discreteTriangleCurvature (discretePullbackConnection q A) x y z := by
  rw [discretePullbackConnection_gauge]
  exact discreteTriangleCurvature_gauge_invariant
    (discretePullbackConnection q A)
    (discretePullbackScalar q χ) x y z

end CRPCRD.Omnidirectional
