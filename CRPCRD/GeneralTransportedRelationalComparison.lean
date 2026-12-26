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

/-- Group-valued path transport composes by concatenation. -/
theorem groupPathTransport_append
    (A : GroupEdgeTransport V G)
    (start : V) (first second : List V) :
    groupPathTransport A start (first ++ second) =
      groupPathTransport A (discretePathEndpoint start first) second *
        groupPathTransport A start first := by
  induction first generalizing start with
  | nil =>
      simp [groupPathTransport, discretePathEndpoint]
  | cons next rest ih =>
      simp only [List.cons_append, groupPathTransport]
      rw [ih]
      simp only [discretePathEndpoint]
      group

/-- The holonomy of a closed finite path changes by conjugation
under a vertex-dependent gauge transformation. -/
theorem groupClosedPathTransport_gauge_conjugate
    (A : GroupEdgeTransport V G) (u : V → G)
    (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    groupPathTransport (groupEdgeGaugeTransform A u) start vertices =
      u start * groupPathTransport A start vertices * (u start)⁻¹ := by
  rw [groupPathTransport_gauge_covariant, hclosed]


/-- Inserting an immediately reversed edge pair at the endpoint
of a finite path leaves its ordered transport unchanged. -/
theorem groupPathTransport_cancel_endpoint_spur_core
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (vertices : List V) (next : V) :
    groupPathTransport A start
      (vertices ++ [next, discretePathEndpoint start vertices]) =
        groupPathTransport A start vertices := by
  rw [groupPathTransport_append]
  simp only [groupPathTransport]
  rw [hA (discretePathEndpoint start vertices) next]
  group

/-- In a group-valued finite path, inserting an edge immediately
followed by its inverse at an internal vertex leaves the ordered
transport unchanged. -/
theorem groupPathTransport_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (pathPrefix suffix : List V) (next : V) :
    groupPathTransport A start
      (pathPrefix ++
        ([next, discretePathEndpoint start pathPrefix] ++ suffix)) =
      groupPathTransport A start (pathPrefix ++ suffix) := by
  let pivot := discretePathEndpoint start pathPrefix
  have hassoc :
      pathPrefix ++ ([next, pivot] ++ suffix) =
        (pathPrefix ++ [next, pivot]) ++ suffix := by
    rw [← List.append_assoc]
  have hend : discretePathEndpoint pivot [next, pivot] = pivot := by
    simp [discretePathEndpoint]
  calc
    groupPathTransport A start
        (pathPrefix ++ ([next, pivot] ++ suffix)) =
        groupPathTransport A
          (discretePathEndpoint start (pathPrefix ++ [next, pivot]))
          suffix *
          groupPathTransport A start (pathPrefix ++ [next, pivot]) := by
            rw [hassoc, groupPathTransport_append]
    _ = groupPathTransport A pivot suffix *
          groupPathTransport A start pathPrefix := by
          rw [discretePathEndpoint_append, hend,
            groupPathTransport_cancel_endpoint_spur_core
              A hA start pathPrefix next]
    _ = groupPathTransport A start (pathPrefix ++ suffix) := by
          rw [groupPathTransport_append]

end CRPCRD.Omnidirectional
