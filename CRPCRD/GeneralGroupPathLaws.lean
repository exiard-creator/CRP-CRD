import Mathlib
import CRPCRD.GeneralTransportedRelationalComparison

/-!
# Reversal and composition of group-valued path transport

This module extends the finite group-valued transport model used for
Proposition 8.3 and the pullback identities related to Proposition 11.2
of "Omnidirectional Complementary Relational Dynamics".

It proves the inverse law for reversed paths, cancellation of a path
followed by its reverse, ordered composition of closed-loop holonomies,
and composition/reversal laws for transported relational comparisons.

These are algebraic finite-path identities. They do not establish
continuum parallel transport, smooth connection theory, or Stokes'
theorem.
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/-- Reversing every edge of a finite path inverts its ordered
group-valued transport, provided opposite edge transports are inverse. -/
theorem groupPathTransport_reverse
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (vertices : List V) :
    groupPathTransport A
      (discretePathEndpoint start vertices)
      (discretePathReverseVertices start vertices) =
        (groupPathTransport A start vertices)⁻¹ := by
  induction vertices generalizing start with
  | nil =>
      simp [groupPathTransport, discretePathEndpoint,
        discretePathReverseVertices]
  | cons next rest ih =>
      rw [discretePathReverseVertices, groupPathTransport_append]
      rw [discretePathEndpoint_reverse]
      simp only [groupPathTransport]
      rw [ih, hA next start]
      simp only [groupPathTransport]
      group

/-- Traversing a finite path and then its reverse gives identity
group transport and returns to the initial vertex. -/
theorem groupPathTransport_roundtrip
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (vertices : List V) :
    discretePathEndpoint start
        (vertices ++ discretePathReverseVertices start vertices) = start ∧
      groupPathTransport A start
        (vertices ++ discretePathReverseVertices start vertices) = 1 := by
  constructor
  · rw [discretePathEndpoint_append, discretePathEndpoint_reverse]
  · rw [groupPathTransport_append, discretePathEndpoint_reverse,
      groupPathTransport_reverse]
    group

/-- Closed-path holonomy composes in traversal order: the transport
of the second loop multiplies on the left of the first loop transport. -/
theorem groupPathTransport_closed_append
    (A : GroupEdgeTransport V G)
    (start : V) (first second : List V)
    (hfirst : discretePathEndpoint start first = start)
    (hsecond : discretePathEndpoint start second = start) :
    discretePathEndpoint start (first ++ second) = start ∧
      groupPathTransport A start (first ++ second) =
        groupPathTransport A start second *
          groupPathTransport A start first := by
  constructor
  · rw [discretePathEndpoint_append, hfirst, hsecond]
  · rw [groupPathTransport_append, hfirst]

/-- The transported relational comparison along a concatenated path
is the ordered product of the comparisons along its two segments. -/
theorem groupTransportedRelationalComparison_append
    (A : GroupEdgeTransport V G) (ψ : V → G)
    (start : V) (first second : List V) :
    groupTransportedRelationalComparison A ψ start (first ++ second) =
      groupTransportedRelationalComparison A ψ
        (discretePathEndpoint start first) second *
      groupTransportedRelationalComparison A ψ start first := by
  unfold groupTransportedRelationalComparison
  rw [discretePathEndpoint_append, groupPathTransport_append]
  group

/-- Reversing a path inverts its transported relational comparison. -/
theorem groupTransportedRelationalComparison_reverse
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (ψ : V → G) (start : V) (vertices : List V) :
    groupTransportedRelationalComparison A ψ
      (discretePathEndpoint start vertices)
      (discretePathReverseVertices start vertices) =
        (groupTransportedRelationalComparison A ψ start vertices)⁻¹ := by
  unfold groupTransportedRelationalComparison
  rw [discretePathEndpoint_reverse, groupPathTransport_reverse]
  group

end CRPCRD.Omnidirectional
