import Mathlib

/-!
# Finite algebraic gauge transport

This module isolates the group-theoretic part of local gauge transport:
cocycle identities are preserved by vertex-wise changes of frame, and
closed-loop holonomy changes by conjugation at its base vertex.

No topology, bundles, continuity, or analytic parallel transport is
assumed here.
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/--
Gauge-transform an arrow from vertex i to vertex j. The convention is
that arrows compose as g(j,k) * g(i,j) = g(i,k).
-/
def gaugeTransform (h : V → G) (g : V → V → G)
    (i j : V) : G :=
  h j * g i j * (h i)⁻¹

/-- The identity frame change leaves every transport element unchanged. -/
theorem gaugeTransform_one (g : V → V → G) (i j : V) :
    gaugeTransform (fun _ : V => (1 : G)) g i j = g i j := by
  simp [gaugeTransform]

/--
A vertex-wise gauge transformation preserves the transition cocycle.
The composition convention is g(j,k) * g(i,j) = g(i,k).
-/
theorem gaugeTransform_cocycle
    (h : V → G) (g : V → V → G)
    (hcocycle : ∀ i j k, g j k * g i j = g i k)
    (i j k : V) :
    gaugeTransform h g j k * gaugeTransform h g i j =
      gaugeTransform h g i k := by
  unfold gaugeTransform
  calc
    (h k * g j k * (h j)⁻¹) *
        (h j * g i j * (h i)⁻¹) =
      h k * (g j k * g i j) * (h i)⁻¹ := by group
    _ = h k * g i k * (h i)⁻¹ := by rw [hcocycle]

/--
Applying gauge changes h and then k is the same as applying the
single gauge change whose value at each vertex is k(v) * h(v).
-/
theorem gaugeTransform_compose
    (h k : V → G) (g : V → V → G) (i j : V) :
    gaugeTransform k (gaugeTransform h g) i j =
      gaugeTransform (fun v => k v * h v) g i j := by
  simp [gaugeTransform, mul_assoc, mul_inv_rev]


/-- The inverse vertex-wise frame change undoes a gauge transformation. -/
theorem gaugeTransform_inverse
    (h : V → G) (g : V → V → G) (i j : V) :
    gaugeTransform (fun v => (h v)⁻¹)
      (gaugeTransform h g) i j = g i j := by
  simp [gaugeTransform, mul_assoc, mul_inv_rev]

/--
The holonomy around the three-edge loop i → j → k → i is conjugated
by the gauge element at its base vertex i.
-/
theorem gaugeTransform_triangle_holonomy
    (h : V → G) (g : V → V → G) (i j k : V) :
    gaugeTransform h g k i *
        (gaugeTransform h g j k * gaugeTransform h g i j) =
      h i * (g k i * (g j k * g i j)) * (h i)⁻¹ := by
  simp [gaugeTransform, mul_assoc]

/--
The conjugacy class of a triangle holonomy is unchanged by a
vertex-wise gauge transformation: the transformed holonomy is
obtained by conjugating the original one at the base vertex.
-/
theorem gaugeTransform_triangle_holonomy_conjugate
    (h : V → G) (g : V → V → G) (i j k : V) :
    ∃ q : G,
      gaugeTransform h g k i *
          (gaugeTransform h g j k * gaugeTransform h g i j) =
        q * (g k i * (g j k * g i j)) * q⁻¹ :=
  ⟨h i, gaugeTransform_triangle_holonomy h g i j k⟩


/--
Transport along a finite vertex path. The first component is the
composed group element, and the second component is the endpoint.
The path is given by the successive vertices after the starting point.
-/
def pathTransport (g : V → V → G) (start : V) :
    List V → G × V
  | [] => (1, start)
  | next :: rest =>
      let tail := pathTransport g next rest
      (tail.1 * g start next, tail.2)

/--
Along any finite path, a vertex-wise gauge transformation conjugates
the path transport by the frame changes at the endpoint and startpoint.
-/
theorem pathTransport_gauge
    (h : V → G) (g : V → V → G) (start : V)
    (vertices : List V) :
    pathTransport (gaugeTransform h g) start vertices =
      let p := pathTransport g start vertices
      (h p.2 * p.1 * (h start)⁻¹, p.2) := by
  induction vertices generalizing start with
  | nil =>
      simp [pathTransport]
  | cons next rest ih =>
      apply Prod.ext
      · change
          (pathTransport (gaugeTransform h g) next rest).1 *
            (h next * g start next * (h start)⁻¹) =
          h (pathTransport g next rest).2 *
            ((pathTransport g next rest).1 * g start next) *
              (h start)⁻¹
        have hi := congrArg Prod.fst (ih next)
        rw [hi]
        group
      · change (pathTransport (gaugeTransform h g) next rest).2 =
            (pathTransport g next rest).2
        simpa only [pathTransport] using congrArg Prod.snd (ih next)

/--
For a closed finite path, the transformed holonomy is conjugate to
the original holonomy at the base vertex.
-/
theorem pathTransport_closed_conjugate
    (h : V → G) (g : V → V → G) (start : V)
    (vertices : List V)
    (hclosed : (pathTransport g start vertices).2 = start) :
    (pathTransport (gaugeTransform h g) start vertices).1 =
      h start * (pathTransport g start vertices).1 * (h start)⁻¹ := by
  rw [pathTransport_gauge]
  simp [hclosed]


/--
Transport along concatenated finite paths is the product of the
transport on the second segment and that on the first segment.
The endpoint of the first segment is used as the start of the second.
-/
theorem pathTransport_append
    (g : V → V → G) (start : V)
    (first second : List V) :
    pathTransport g start (first ++ second) =
      let p := pathTransport g start first
      let q := pathTransport g p.2 second
      (q.1 * p.1, q.2) := by
  induction first generalizing start with
  | nil =>
      simp [pathTransport]
  | cons next rest ih =>
      simp [pathTransport, ih, mul_assoc]

/--
Changing the base vertex of a closed finite path by cyclically
moving an initial segment to the end conjugates its holonomy by the
transport along that initial segment. Thus the conjugacy class is
independent of the chosen vertex on the loop.
-/
theorem pathTransport_closed_cyclic_conjugate
    (g : V → V → G) (start : V)
    (first second : List V)
    (hclosed : (pathTransport g start (first ++ second)).2 = start) :
    (pathTransport g (pathTransport g start first).2
      (second ++ first)).1 =
      (pathTransport g start first).1 *
        (pathTransport g start (first ++ second)).1 *
          (pathTransport g start first).1⁻¹ := by
  let p := pathTransport g start first
  let q := pathTransport g p.2 second
  have hq : q.2 = start := by
    have h := congrArg Prod.snd
      (pathTransport_append g start first second)
    rw [hclosed] at h
    simpa [p, q] using h.symm
  have happ := pathTransport_append g (pathTransport g start first).2
    second first
  have happ2 := pathTransport_append g start first second
  rw [happ]
  dsimp only
  rw [show (pathTransport g (pathTransport g start first).2 second).2 =
      start from hq]
  have hpq : (pathTransport g start (first ++ second)).1 =
      q.1 * p.1 := by
    have h := congrArg Prod.fst happ2
    simpa [p, q] using h
  rw [hpq]
  show p.1 * q.1 = p.1 * (q.1 * p.1) * p.1⁻¹
  group

/--
The reverse list of intermediate vertices for traversing a finite
vertex path backwards, starting at its endpoint.
-/
def reversePathVertices : V → List V → List V
  | _, [] => []
  | start, next :: rest => reversePathVertices next rest ++ [start]

/--
For a path whose reverse edges carry inverse group elements, transport
along the reversed path is the inverse of the original transport.
The returned endpoint is the original starting vertex.
-/
theorem pathTransport_reverse
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (start : V) (vertices : List V) :
    pathTransport g (pathTransport g start vertices).2
      (reversePathVertices start vertices) =
        ((pathTransport g start vertices).1⁻¹, start) := by
  induction vertices generalizing start with
  | nil =>
      simp [reversePathVertices, pathTransport]
  | cons next rest ih =>
      simp only [reversePathVertices]
      rw [show pathTransport g start (next :: rest) =
        ((pathTransport g next rest).1 * g start next,
          (pathTransport g next rest).2) by rfl]
      rw [pathTransport_append]
      rw [ih next]
      simp only [pathTransport]
      rw [hinv start next]
      apply Prod.ext
      · group
      · rfl

/--
For two finite paths with the same start and endpoint, traversing the
second path and then the reverse of the first produces the relative
loop transport T(first)⁻¹ * T(second). This is the finite group-valued
path-dependence/holonomy relation.
-/
theorem pathTransport_relative_loop
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (start : V) (first second : List V)
    (hend :
      (pathTransport g start first).2 =
        (pathTransport g start second).2) :
    (pathTransport g start
      (second ++ reversePathVertices start first)).1 =
        (pathTransport g start first).1⁻¹ *
          (pathTransport g start second).1 := by
  rw [pathTransport_append]
  dsimp
  rw [← hend]
  rw [pathTransport_reverse g hinv start first]

/--
Traversing any finite path and then traversing its constructed reverse
path returns to the initial vertex with identity transport.
-/
theorem pathTransport_path_reverse_roundtrip
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (start : V) (vertices : List V) :
    pathTransport g start
      (vertices ++ reversePathVertices start vertices) =
        (1, start) := by
  rw [pathTransport_append]
  dsimp
  rw [pathTransport_reverse g hinv start vertices]
  simp

/--
For an inverse-oriented pair of edges, traversing the single edge
backwards gives the inverse transport element.
-/
theorem pathTransport_single_reverse
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (start next : V) :
    (pathTransport g next [start]).1 =
      ((pathTransport g start [next]).1)⁻¹ := by
  simp only [pathTransport]
  simpa using hinv start next

/--
The transport along an edge followed by its reverse is the identity.
-/
theorem pathTransport_edge_roundtrip
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (start next : V) :
    (pathTransport g start [next, start]).1 = 1 := by
  simp only [pathTransport]
  rw [hinv start next]
  simp

/--
A path consisting of a single next vertex has transport equal to
the corresponding edge element and ends at that vertex.
-/
theorem pathTransport_single
    (g : V → V → G) (start next : V) :
    pathTransport g start [next] = (g start next, next) := by
  simp [pathTransport]

/-- The empty path has identity transport and returns to its start. -/
theorem pathTransport_empty
    (g : V → V → G) (start : V) :
    pathTransport g start [] = (1, start) := rfl


/--
A scalar-valued observable on a group is conjugacy-invariant when
its value is unchanged by every inner automorphism.
-/
def IsConjugacyInvariant (F : G → ℝ) : Prop :=
  ∀ q x, F (q * x * q⁻¹) = F x

/--
Every conjugacy-invariant observable of a closed-path holonomy is
unchanged by a vertex-wise gauge transformation.
-/
theorem pathTransport_closed_observable_invariant
    (F : G → ℝ) (hF : IsConjugacyInvariant F)
    (h : V → G) (g : V → V → G) (start : V)
    (vertices : List V)
    (hclosed : (pathTransport g start vertices).2 = start) :
    F ((pathTransport (gaugeTransform h g) start vertices).1) =
      F ((pathTransport g start vertices).1) := by
  rw [pathTransport_closed_conjugate h g start vertices hclosed]
  exact hF (h start) (pathTransport g start vertices).1

/--
For an abelian structure group, closed-path holonomy itself (not only
its conjugacy class) is invariant under gauge transformations.
-/
theorem pathTransport_closed_eq_of_comm
    (hcomm : ∀ x y : G, x * y = y * x)
    (h : V → G) (g : V → V → G)
    (start : V) (vertices : List V)
    (hclosed : (pathTransport g start vertices).2 = start) :
    (pathTransport (gaugeTransform h g) start vertices).1 =
      (pathTransport g start vertices).1 := by
  rw [pathTransport_closed_conjugate h g start vertices hclosed]
  calc
    h start * (pathTransport g start vertices).1 * (h start)⁻¹ =
        (pathTransport g start vertices).1 *
          (h start * (h start)⁻¹) := by
            rw [hcomm (h start) (pathTransport g start vertices).1,
              mul_assoc]
    _ = (pathTransport g start vertices).1 := by simp


/--
If an edge in the reverse direction is the inverse of the forward
edge, the same inverse-edge law is preserved by gauge transformation.
-/ 
theorem gaugeTransform_reverse
    (h : V → G) (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (i j : V) :
    gaugeTransform h g j i =
      (gaugeTransform h g i j)⁻¹ := by
  unfold gaugeTransform
  rw [hinv i j]
  group

/--
A loop edge is transformed by conjugation at its single vertex.
This is the one-edge version of the closed-path holonomy law.
-/
theorem gaugeTransform_loop
    (h : V → G) (g : V → V → G) (i : V) :
    gaugeTransform h g i i =
      h i * g i i * (h i)⁻¹ := rfl

/--
If every edge has an inverse-oriented reverse edge, the property
continues to hold after any vertex-wise change of frame.
-/
theorem gaugeTransform_preserves_inverse_edges
    (h : V → G) (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹) :
    ∀ i j, gaugeTransform h g j i =
      (gaugeTransform h g i j)⁻¹ :=
  gaugeTransform_reverse h g hinv

end CRPCRD.Omnidirectional
