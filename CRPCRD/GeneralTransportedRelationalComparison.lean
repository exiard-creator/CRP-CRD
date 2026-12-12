import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Group-valued transported relational comparison

An algebraic extension of Proposition 8.3, equations (59)--(61), in
"Omnidirectional Complementary Relational Dynamics".

A connection assigns a group transport to each oriented edge. A
vertex-dependent gauge change acts on edge transport at its two
endpoints. The path transport is covariant, while the comparison of
the endpoint and starting representatives after transport is gauge
invariant. The group-valued formulation is more general algebraically
than the source paper's U(1) line-bundle setting.

This is a pointwise finite-path result. It does not construct a
continuous line bundle, a smooth connection one-form, differential
holonomy, or the continuum path-integral ratio in equation (61).
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/-- Group-valued edge transport between two vertices. -/
abbrev GroupEdgeTransport (V G : Type*) := V → V → G

/-- Gauge change of edge transport, with endpoint action on the left
and inverse starting-point action on the right. -/
def groupEdgeGaugeTransform
    (A : GroupEdgeTransport V G) (u : V → G) :
    GroupEdgeTransport V G :=
  fun x y => u y * A x y * (u x)⁻¹

/-- Gauge change of a vertex representative by left multiplication. -/
def groupVertexGaugeTransform (ψ : V → G) (u : V → G) : V → G :=
  fun x => u x * ψ x

/-- Ordered group transport along a finite vertex path. The product
is arranged so that the first edge acts first on the starting fiber. -/
def groupPathTransport
    (A : GroupEdgeTransport V G) (start : V) : List V → G
  | [] => 1
  | next :: rest =>
      groupPathTransport A next rest * A start next

/-- Group path transport transforms covariantly by the gauge element
at its endpoint and the inverse gauge element at its start. -/
theorem groupPathTransport_gauge_covariant
    (A : GroupEdgeTransport V G) (u : V → G)
    (start : V) (vertices : List V) :
    groupPathTransport (groupEdgeGaugeTransform A u) start vertices =
      u (discretePathEndpoint start vertices) *
        groupPathTransport A start vertices * (u start)⁻¹ := by
  induction vertices generalizing start with
  | nil =>
      simp [groupPathTransport, discretePathEndpoint]
  | cons next rest ih =>
      change
        groupPathTransport (groupEdgeGaugeTransform A u) next rest *
            (u next * A start next * (u start)⁻¹) =
          u (discretePathEndpoint next rest) *
            (groupPathTransport A next rest * A start next) *
              (u start)⁻¹
      rw [ih]
      group

/-- The transported relational comparison between the endpoint and
starting representatives, using the declared finite path. -/
def groupTransportedRelationalComparison
    (A : GroupEdgeTransport V G) (ψ : V → G)
    (start : V) (vertices : List V) : G :=
  (ψ (discretePathEndpoint start vertices))⁻¹ *
    groupPathTransport A start vertices * ψ start

/-- The transported relational comparison is invariant under
simultaneous gauge changes of the representatives and edge transport. -/
theorem groupTransportedRelationalComparison_gauge_invariant
    (A : GroupEdgeTransport V G) (ψ u : V → G)
    (start : V) (vertices : List V) :
    groupTransportedRelationalComparison
        (groupEdgeGaugeTransform A u)
        (groupVertexGaugeTransform ψ u) start vertices =
      groupTransportedRelationalComparison A ψ start vertices := by
  unfold groupTransportedRelationalComparison groupVertexGaugeTransform
  rw [groupPathTransport_gauge_covariant]
  group

end CRPCRD.Omnidirectional
