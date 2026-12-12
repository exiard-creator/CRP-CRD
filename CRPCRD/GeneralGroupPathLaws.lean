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
      rw [ih, hA start next]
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
  · rw [groupPathTransport_append, groupPathTransport_reverse]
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


/-- Inserting an immediately reversed edge pair at the endpoint of
any finite path leaves its ordered transport unchanged. -/
theorem groupPathTransport_cancel_endpoint_spur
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

/-- The transported relational comparison is unchanged when an
immediate endpoint backtrack is inserted into the path. -/
theorem groupTransportedRelationalComparison_cancel_endpoint_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (ψ : V → G) (start : V) (vertices : List V) (next : V) :
    groupTransportedRelationalComparison A ψ start
      (vertices ++ [next, discretePathEndpoint start vertices]) =
        groupTransportedRelationalComparison A ψ start vertices := by
  unfold groupTransportedRelationalComparison
  rw [discretePathEndpoint_append, groupPathTransport_cancel_endpoint_spur]
  simp [discretePathEndpoint]


/-- Inserting an immediately reversed edge pair between an arbitrary
prefix and suffix leaves the full ordered path transport unchanged. -/
theorem groupPathTransport_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (prefix suffix : List V) (next : V) :
    groupPathTransport A start
      (prefix ++
        ([next, discretePathEndpoint start prefix] ++ suffix)) =
      groupPathTransport A start (prefix ++ suffix) := by
  let pivot := discretePathEndpoint start prefix
  have hspur : groupPathTransport A pivot [next, pivot] = 1 := by
    simp [groupPathTransport, hA]
  calc
    groupPathTransport A start
        (prefix ++ ([next, pivot] ++ suffix)) =
        (groupPathTransport A pivot suffix *
          groupPathTransport A pivot [next, pivot]) *
          groupPathTransport A start prefix := by
            rw [groupPathTransport_append, groupPathTransport_append]
            rfl
    _ = groupPathTransport A pivot suffix *
          groupPathTransport A start prefix := by
            rw [hspur]
            simp
    _ = groupPathTransport A start (prefix ++ suffix) := by
            rw [groupPathTransport_append]
            rfl

/-- The endpoint is unchanged by inserting a reversed edge pair
between any prefix and suffix. -/
theorem groupPathEndpoint_cancel_internal_spur
    (start : V) (prefix suffix : List V) (next : V) :
    discretePathEndpoint start
      (prefix ++
        ([next, discretePathEndpoint start prefix] ++ suffix)) =
      discretePathEndpoint start (prefix ++ suffix) := by
  rw [discretePathEndpoint_append, discretePathEndpoint_append]
  rfl

/-- The transported relational comparison is unchanged by an
immediate backtrack inserted at any internal path vertex. -/
theorem groupTransportedRelationalComparison_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (ψ : V → G) (start : V) (prefix suffix : List V) (next : V) :
    groupTransportedRelationalComparison A ψ start
      (prefix ++
        ([next, discretePathEndpoint start prefix] ++ suffix)) =
      groupTransportedRelationalComparison A ψ start
        (prefix ++ suffix) := by
  unfold groupTransportedRelationalComparison
  rw [groupPathEndpoint_cancel_internal_spur,
    groupPathTransport_cancel_internal_spur A hA]


/-- Closedness and holonomy are both preserved when an internal
immediate backtrack is inserted into a based loop. -/
theorem groupClosedPathTransport_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (prefix suffix : List V) (next : V)
    (hclosed : discretePathEndpoint start (prefix ++ suffix) = start) :
    discretePathEndpoint start
      (prefix ++
        ([next, discretePathEndpoint start prefix] ++ suffix)) = start ∧
    groupPathTransport A start
      (prefix ++
        ([next, discretePathEndpoint start prefix] ++ suffix)) =
      groupPathTransport A start (prefix ++ suffix) := by
  constructor
  · rw [groupPathEndpoint_cancel_internal_spur, hclosed]
  · exact groupPathTransport_cancel_internal_spur A hA start prefix suffix next

end CRPCRD.Omnidirectional
