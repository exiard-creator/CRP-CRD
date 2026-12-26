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
      change groupPathTransport A
          (discretePathEndpoint next rest)
          (discretePathReverseVertices next rest ++ [start]) =
        (groupPathTransport A next rest * A start next)⁻¹
      rw [groupPathTransport_append]
      rw [discretePathEndpoint_reverse next rest]
      simp only [groupPathTransport]
      rw [ih next, hA start next]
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
  · rw [discretePathEndpoint_append]
    exact discretePathEndpoint_reverse start vertices
  · rw [groupPathTransport_append]
    rw [groupPathTransport_reverse A hA start vertices]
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
  rw [discretePathEndpoint_reverse]
  rw [groupPathTransport_reverse A hA start vertices]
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
  rw [discretePathEndpoint_append]
  rw [groupPathTransport_cancel_endpoint_spur A hA start vertices next]
  simp [discretePathEndpoint]


/-- The endpoint is unchanged by inserting a reversed edge pair
between any pre and suffix. -/
theorem groupPathEndpoint_cancel_internal_spur
    (start : V) (pre suffix : List V) (next : V) :
    discretePathEndpoint start
      (pre ++
        ([next, discretePathEndpoint start pre] ++ suffix)) =
      discretePathEndpoint start (pre ++ suffix) := by
  induction pre generalizing start with
  | nil => simp [discretePathEndpoint]
  | cons head rest ih =>
      simpa [discretePathEndpoint] using ih head

/-- The transported relational comparison is unchanged by an
immediate backtrack inserted at any internal path vertex. -/
theorem groupTransportedRelationalComparison_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (ψ : V → G) (start : V) (pre suffix : List V) (next : V) :
    groupTransportedRelationalComparison A ψ start
      (pre ++
        ([next, discretePathEndpoint start pre] ++ suffix)) =
      groupTransportedRelationalComparison A ψ start
        (pre ++ suffix) := by
  unfold groupTransportedRelationalComparison
  rw [groupPathEndpoint_cancel_internal_spur,
    groupPathTransport_cancel_internal_spur A hA]


/-- Closedness and holonomy are both preserved when an internal
immediate backtrack is inserted into a based loop. -/
theorem groupClosedPathTransport_cancel_internal_spur
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) (pre suffix : List V) (next : V)
    (hclosed : discretePathEndpoint start (pre ++ suffix) = start) :
    discretePathEndpoint start
      (pre ++
        ([next, discretePathEndpoint start pre] ++ suffix)) = start ∧
    groupPathTransport A start
      (pre ++
        ([next, discretePathEndpoint start pre] ++ suffix)) =
      groupPathTransport A start (pre ++ suffix) := by
  constructor
  · rw [groupPathEndpoint_cancel_internal_spur, hclosed]
  · exact groupPathTransport_cancel_internal_spur A hA start pre suffix next


/-- Finite paths based at the same vertex are spur-equivalent when
one can be obtained from the other by finitely many insertions or
deletions of an edge immediately followed by its reverse. -/
inductive FiniteGroupPathSpurEquiv (start : V) :
    List V → List V → Prop where
  | refl (vertices : List V) :
      FiniteGroupPathSpurEquiv start vertices vertices
  | insert (pre suffix : List V) (next : V) :
      FiniteGroupPathSpurEquiv start (pre ++ suffix)
        (pre ++ ([next, discretePathEndpoint start pre] ++ suffix))
  | symm {first second : List V} :
      FiniteGroupPathSpurEquiv start first second →
      FiniteGroupPathSpurEquiv start second first
  | trans {first middle last : List V} :
      FiniteGroupPathSpurEquiv start first middle →
      FiniteGroupPathSpurEquiv start middle last →
      FiniteGroupPathSpurEquiv start first last

/-- Any finite sequence of internal spur insertions and deletions
preserves the endpoint of a finite group-valued path. -/
theorem discretePathEndpoint_eq_of_spur_equiv
    (start : V) {first second : List V}
    (h : FiniteGroupPathSpurEquiv start first second) :
    discretePathEndpoint start first =
      discretePathEndpoint start second := by
  induction h with
  | refl vertices => rfl
  | insert pre suffix next =>
      exact (groupPathEndpoint_cancel_internal_spur
        start pre suffix next).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any finite sequence of internal spur insertions and deletions
preserves ordered transport for a group-valued edge connection whose
oppositely oriented edges carry inverse group elements. -/
theorem groupPathTransport_eq_of_spur_equiv
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (start : V) {first second : List V}
    (h : FiniteGroupPathSpurEquiv start first second) :
    groupPathTransport A start first =
      groupPathTransport A start second := by
  induction h with
  | refl vertices => rfl
  | insert pre suffix next =>
      exact (groupPathTransport_cancel_internal_spur
        A hA start pre suffix next).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CRPCRD.Omnidirectional
