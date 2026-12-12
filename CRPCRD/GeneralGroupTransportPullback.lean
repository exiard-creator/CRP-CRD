import Mathlib
import CRPCRD.FinitePullbackConnection
import CRPCRD.GeneralTransportedRelationalComparison

/-!
# Pullback of group-valued transport along a map

A finite-path, group-valued analogue of the angular-to-spatial
pullback in Proposition 11.2, equations (117)--(119), of
"Omnidirectional Complementary Relational Dynamics".

A map of vertex sets pulls an edge transport back by evaluating it
on the mapped endpoints. The finite path transport of the pulled-back
connection agrees exactly with transport along the mapped path.
Gauge transformation commutes with this pullback, and a closed
finite-loop holonomy is therefore inherited from the mapped loop.

This is a discrete algebraic result. It does not define differential
forms, exterior differentiation, smooth pullback, or continuum
holonomy by line integration.
-/

namespace CRPCRD.Omnidirectional

variable {M Q G : Type*} [Group G]

/-- Pull back a group-valued edge transport along a map of vertices. -/
def groupPullbackEdgeTransport
    (q : M → Q) (A : GroupEdgeTransport Q G) :
    GroupEdgeTransport M G :=
  fun x y => A (q x) (q y)

/-- Pullback commutes with endpoint gauge transformation. -/
theorem groupPullbackEdgeTransport_gauge
    (q : M → Q) (A : GroupEdgeTransport Q G) (u : Q → G) :
    groupPullbackEdgeTransport q (groupEdgeGaugeTransform A u) =
      groupEdgeGaugeTransform (groupPullbackEdgeTransport q A) (u ∘ q) := by
  rfl

/-- Pullback of group-valued edge transport is functorial. -/
theorem groupPullbackEdgeTransport_comp
    {N : Type*} (p : N → M) (q : M → Q)
    (A : GroupEdgeTransport Q G) :
    groupPullbackEdgeTransport (q ∘ p) A =
      groupPullbackEdgeTransport p
        (groupPullbackEdgeTransport q A) := by
  rfl

/-- Transport along a pulled-back finite path equals transport along
the corresponding mapped path in the original vertex set. -/
theorem groupPathTransport_pullback
    (q : M → Q) (A : GroupEdgeTransport Q G)
    (start : M) (vertices : List M) :
    groupPathTransport (groupPullbackEdgeTransport q A) start vertices =
      groupPathTransport A (q start) (vertices.map q) := by
  induction vertices generalizing start with
  | nil =>
      rfl
  | cons next rest ih =>
      simp only [groupPathTransport, groupPullbackEdgeTransport,
        List.map_cons]
      rw [ih]

/-- The group-valued holonomy of a closed finite path is unchanged
when the connection and path are pulled back together. -/
theorem groupPathTransport_pullback_closed
    (q : M → Q) (A : GroupEdgeTransport Q G)
    (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    groupPathTransport (groupPullbackEdgeTransport q A) start vertices =
      groupPathTransport A (q start) (vertices.map q) := by
  exact groupPathTransport_pullback q A start vertices

/-- A closed finite path remains closed after mapping every vertex
through the pullback map. -/
theorem groupPathEndpoint_pullback_closed
    (q : M → Q) (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathEndpoint (q start) (vertices.map q) = q start := by
  rw [discretePathEndpoint_map, hclosed]

/-- For a closed path, the gauge change of its pulled-back transport
is conjugation by the gauge element at the mapped base vertex. -/
theorem groupPathTransport_pullback_closed_gauge_conjugate
    (q : M → Q) (A : GroupEdgeTransport Q G) (u : Q → G)
    (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    groupPathTransport
        (groupPullbackEdgeTransport q (groupEdgeGaugeTransform A u))
        start vertices =
      u (q start) *
        groupPathTransport (groupPullbackEdgeTransport q A)
          start vertices * (u (q start))⁻¹ := by
  rw [groupPathTransport_pullback_gauge_covariant, hclosed]

/-- Gauge covariance of a pulled-back group path transport. -/
theorem groupPathTransport_pullback_gauge_covariant
    (q : M → Q) (A : GroupEdgeTransport Q G) (u : Q → G)
    (start : M) (vertices : List M) :
    groupPathTransport
        (groupPullbackEdgeTransport q (groupEdgeGaugeTransform A u))
        start vertices =
      u (q (discretePathEndpoint start vertices)) *
        groupPathTransport (groupPullbackEdgeTransport q A)
          start vertices * (u (q start))⁻¹ := by
  rw [groupPullbackEdgeTransport_gauge,
    groupPathTransport_gauge_covariant]
  rfl

/-- Pullback of group-valued path transport is functorial under
composition of vertex maps. This is the path-level consequence of
groupPullbackEdgeTransport_comp. -/
theorem groupPathTransport_pullback_comp
    {N : Type*} (p : N → M) (q : M → Q)
    (A : GroupEdgeTransport Q G) (start : N) (vertices : List N) :
    groupPathTransport
        (groupPullbackEdgeTransport (q ∘ p) A) start vertices =
      groupPathTransport
        (groupPullbackEdgeTransport p
          (groupPullbackEdgeTransport q A)) start vertices := by
  rw [groupPullbackEdgeTransport_comp]

end CRPCRD.Omnidirectional
