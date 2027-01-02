import Mathlib
import CRPCRD.GaugeTransport

/-!
# Group-valued path-transported relational kernels

Algebraic finite-path counterpart of Definitions 8.2 and Proposition 8.3
in "Omnidirectional Complementary Relational Dynamics".

The field and edge transport take values in an arbitrary group. A
two-point comparison is made only after a path has been specified.
The results establish exact gauge invariance, ordered concatenation,
and reversal/path-holonomy identities for this finite algebraic model.

This is not a construction of a continuous line bundle, a smooth
connection, or continuum parallel transport.
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/-- A path-transported two-point relation, with both endpoint fields
compared in the fiber selected by the declared path transport. -/
def groupTransportedKernel
    (g : V → V → G) (ψ : V → G)
    (start : V) (vertices : List V) : G :=
  (ψ (pathTransport g start vertices).2)⁻¹ *
    (pathTransport g start vertices).1 * ψ start

/-- Gauge transformation of a group-valued field, using the same
left frame-change convention as the edge transport. -/
def groupGaugeTransformField
    (h ψ : V → G) : V → G :=
  fun x => h x * ψ x

/-- The path-transported two-point relation is exactly gauge
invariant when the field and edge transport are transformed together. -/
theorem groupTransportedKernel_gauge_invariant
    (h : V → G) (g : V → V → G) (ψ : V → G)
    (start : V) (vertices : List V) :
    groupTransportedKernel
      (gaugeTransform h g) (groupGaugeTransformField h ψ)
      start vertices =
    groupTransportedKernel g ψ start vertices := by
  unfold groupTransportedKernel groupGaugeTransformField
  rw [pathTransport_gauge]
  simp only [Prod.fst, Prod.snd]
  group

/-- A transported relation along a concatenated path factors as
the ordered product of the relations along its two segments. -/
theorem groupTransportedKernel_append
    (g : V → V → G) (ψ : V → G)
    (start : V) (first second : List V) :
    groupTransportedKernel g ψ start (first ++ second) =
      groupTransportedKernel g ψ
        (pathTransport g start first).2 second *
      groupTransportedKernel g ψ start first := by
  unfold groupTransportedKernel
  rw [pathTransport_append]
  simp only [Prod.fst, Prod.snd]
  group

/-- Reversing a path inverts its path-transported relational
comparison, provided reverse edge transports are group inverses. -/
theorem groupTransportedKernel_reverse
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (ψ : V → G) (start : V) (vertices : List V) :
    groupTransportedKernel g ψ
      (pathTransport g start vertices).2
      (reversePathVertices start vertices) =
      (groupTransportedKernel g ψ start vertices)⁻¹ := by
  unfold groupTransportedKernel
  rw [pathTransport_reverse g hinv start vertices]
  simp only [Prod.fst, Prod.snd]
  group

/-- For a closed path, the transported relation is the field
conjugate of its based holonomy. -/
theorem groupTransportedKernel_closed_eq_conjugated_holonomy
    (g : V → V → G) (ψ : V → G)
    (start : V) (vertices : List V)
    (hclosed : (pathTransport g start vertices).2 = start) :
    groupTransportedKernel g ψ start vertices =
      (ψ start)⁻¹ * (pathTransport g start vertices).1 * ψ start := by
  unfold groupTransportedKernel
  rw [hclosed]

/-- A closed-loop transported relational comparison is invariant
under arbitrary vertex-wise gauge changes. -/
theorem groupTransportedKernel_closed_gauge_invariant
    (h : V → G) (g : V → V → G) (ψ : V → G)
    (start : V) (vertices : List V)
    (hclosed : (pathTransport g start vertices).2 = start) :
    groupTransportedKernel
      (gaugeTransform h g) (groupGaugeTransformField h ψ)
      start vertices =
    groupTransportedKernel g ψ start vertices := by
  exact groupTransportedKernel_gauge_invariant
    h g ψ start vertices

/-- Inserting an edge and its inverse at the endpoint of a finite
path leaves the transported relational kernel unchanged.

**Assumptions:** an arbitrary group-valued finite edge transport with
inverse-oriented reverse edges, a group-valued vertex field, and a
finite path with one additional out-and-back endpoint spur. -/
theorem groupTransportedKernel_cancel_endpoint_spur
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (ψ : V → G) (start : V) (vertices : List V) (next : V) :
    groupTransportedKernel g ψ start
      (vertices ++ [next, (pathTransport g start vertices).2]) =
    groupTransportedKernel g ψ start vertices := by
  have hpath :
      pathTransport g start
        (vertices ++ [next, (pathTransport g start vertices).2]) =
      pathTransport g start vertices := by
    rw [pathTransport_append]
    dsimp
    rw [pathTransport_edge_roundtrip g hinv
      (pathTransport g start vertices).2 next]
    simp only [one_mul]
    rfl
  unfold groupTransportedKernel
  rw [hpath]


/-- Inserting an edge followed immediately by its inverse at any
interior vertex of a finite path leaves the transported relational
kernel unchanged. The spur may occur after an arbitrary finite prefix
and before an arbitrary finite suffix; thus cancellation is not
restricted to the terminal endpoint.

**Assumptions:** a group-valued edge transport with inverse-oriented
reverse edges, a group-valued vertex field, and arbitrary finite
prefix, suffix, and spur endpoint. -/
theorem groupTransportedKernel_cancel_internal_spur
    (g : V → V → G)
    (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (ψ : V → G) (start : V)
    (pre suffix : List V) (next : V) :
    groupTransportedKernel g ψ start
      ((pre ++ [next, (pathTransport g start pre).2]) ++ suffix) =
    groupTransportedKernel g ψ start (pre ++ suffix) := by
  have hpre :
      pathTransport g start
          (pre ++ [next, (pathTransport g start pre).2]) =
        pathTransport g start pre := by
    rw [pathTransport_append]
    dsimp
    rw [pathTransport_edge_roundtrip g hinv
      (pathTransport g start pre).2 next]
    simp only [one_mul]
    rfl
  rw [groupTransportedKernel_append, hpre,
    groupTransportedKernel_cancel_endpoint_spur g hinv ψ start pre next,
    ← groupTransportedKernel_append]


/-- Inserting any finite loop with identity group transport and the
same base vertex at an arbitrary interior position leaves the
transported relational kernel unchanged. This extends cancellation
from a single edge-reversal spur to an arbitrary algebraically
null-transported finite loop.

**Assumptions:** a group-valued edge transport, a group-valued vertex
field, arbitrary finite prefix, loop, and suffix, and the exact
identity-transport condition for the inserted loop at the prefix
endpoint. No inverse-edge law is required separately; it may be used
to establish the loop condition. -/
theorem groupTransportedKernel_cancel_null_loop
    (g : V → V → G) (ψ : V → G)
    (start : V) (pre loop suffix : List V)
    (hloop :
      pathTransport g (pathTransport g start pre).2 loop =
        (1, (pathTransport g start pre).2)) :
    groupTransportedKernel g ψ start
      ((pre ++ loop) ++ suffix) =
    groupTransportedKernel g ψ start (pre ++ suffix) := by
  have hend :
      (pathTransport g start (pre ++ loop)).2 =
        (pathTransport g start pre).2 := by
    rw [pathTransport_append]
    simp [hloop]
  have hmiddle :
      groupTransportedKernel g ψ
        (pathTransport g start pre).2 loop = 1 := by
    unfold groupTransportedKernel
    rw [hloop]
    simp
  rw [groupTransportedKernel_append]
  rw [groupTransportedKernel_append]
  rw [hend, hmiddle, one_mul]
  rw [← groupTransportedKernel_append]


/-- Inserting a closed finite loop whose holonomy is central multiplies
the transported relational kernel by that central holonomy. The
identity-holonomy cancellation theorem is the special case where the
central element is one.

**Assumptions:** a group-valued edge transport and vertex field; a
finite prefix, loop, and suffix; the inserted loop returns to the
prefix endpoint with transport equal to a specified central group
element. No inverse-edge law or positivity assumption is required. -/
theorem groupTransportedKernel_central_loop_factor
    (g : V → V → G) (ψ : V → G)
    (start : V) (pre loop suffix : List V)
    (z : G)
    (hloop :
      pathTransport g (pathTransport g start pre).2 loop =
        (z, (pathTransport g start pre).2))
    (hz : ∀ x : G, z * x = x * z) :
    groupTransportedKernel g ψ start
      ((pre ++ loop) ++ suffix) =
    z * groupTransportedKernel g ψ start (pre ++ suffix) := by
  let base := (pathTransport g start pre).2
  have hbase :
      (pathTransport g start (pre ++ loop)).2 = base := by
    rw [pathTransport_append]
    simp [base, hloop]
  have hloopRel :
      groupTransportedKernel g ψ base loop = z := by
    unfold groupTransportedKernel
    rw [hloop]
    dsimp [base]
    calc
      (ψ base)⁻¹ * z * ψ base =
          (ψ base)⁻¹ * ψ base * z := by
            rw [mul_assoc, hz (ψ base), ← mul_assoc]
      _ = z := by group
  calc
    groupTransportedKernel g ψ start ((pre ++ loop) ++ suffix) =
        groupTransportedKernel g ψ
          (pathTransport g start (pre ++ loop)).2 suffix *
        groupTransportedKernel g ψ start (pre ++ loop) := by
          rw [groupTransportedKernel_append]
    _ = groupTransportedKernel g ψ base suffix *
        (groupTransportedKernel g ψ base loop *
          groupTransportedKernel g ψ start pre) := by
          rw [hbase, groupTransportedKernel_append]
    _ = z * (groupTransportedKernel g ψ base suffix *
          groupTransportedKernel g ψ start pre) := by
          rw [hloopRel]
          calc
            groupTransportedKernel g ψ base suffix *
                (z * groupTransportedKernel g ψ start pre) =
              (groupTransportedKernel g ψ base suffix * z) *
                groupTransportedKernel g ψ start pre := by rw [mul_assoc]
            _ = (z * groupTransportedKernel g ψ base suffix) *
                groupTransportedKernel g ψ start pre := by
                  rw [hz]
            _ = z * (groupTransportedKernel g ψ base suffix *
                groupTransportedKernel g ψ start pre) := by rw [mul_assoc]
    _ = z * groupTransportedKernel g ψ start (pre ++ suffix) := by
          rw [← groupTransportedKernel_append]


/-- Inserting a closed finite loop with arbitrary holonomy into a
finite path factors the resulting relational kernel into the suffix
kernel, the field-conjugated loop holonomy, and the prefix kernel.
Unlike the central-loop specialization, the loop holonomy need not
commute with the suffix contribution.

**Assumptions:** a group-valued edge transport and vertex field; a
finite prefix, loop, and suffix; and the exact condition that the
inserted loop returns to the prefix endpoint with specified holonomy
z. No centrality, inverse-edge, or positivity assumption is required. -/
theorem groupTransportedKernel_general_loop_factor
    (g : V → V → G) (ψ : V → G)
    (start : V) (pre loop suffix : List V)
    (z : G)
    (hloop :
      pathTransport g (pathTransport g start pre).2 loop =
        (z, (pathTransport g start pre).2)) :
    groupTransportedKernel g ψ start
      ((pre ++ loop) ++ suffix) =
    groupTransportedKernel g ψ
      (pathTransport g start pre).2 suffix *
      ((ψ (pathTransport g start pre).2)⁻¹ * z *
        ψ (pathTransport g start pre).2) *
      groupTransportedKernel g ψ start pre := by
  let base := (pathTransport g start pre).2
  have hbase :
      (pathTransport g start (pre ++ loop)).2 = base := by
    rw [pathTransport_append]
    simp [base, hloop]
  have hloopRel :
      groupTransportedKernel g ψ base loop =
        (ψ base)⁻¹ * z * ψ base := by
    unfold groupTransportedKernel
    dsimp [base]
    rw [hloop]
  calc
    groupTransportedKernel g ψ start ((pre ++ loop) ++ suffix) =
        groupTransportedKernel g ψ base suffix *
          groupTransportedKernel g ψ start (pre ++ loop) := by
            rw [groupTransportedKernel_append, hbase]
    _ = groupTransportedKernel g ψ base suffix *
          (groupTransportedKernel g ψ base loop *
            groupTransportedKernel g ψ start pre) := by
            rw [groupTransportedKernel_append]
    _ = groupTransportedKernel g ψ base suffix *
          ((ψ base)⁻¹ * z * ψ base *
            groupTransportedKernel g ψ start pre) := by
            rw [hloopRel]
    _ = groupTransportedKernel g ψ
          (pathTransport g start pre).2 suffix *
          ((ψ (pathTransport g start pre).2)⁻¹ * z *
            ψ (pathTransport g start pre).2) *
          groupTransportedKernel g ψ start pre := by
            simp only [base]
            group


/-- Inserting a finite loop into a path leaves the transported
relational kernel unchanged if and only if the loop holonomy is the
identity. This gives the converse to null-loop cancellation without
assuming that the loop holonomy is central.

**Assumptions:** an arbitrary group-valued edge transport and vertex
field; finite prefix, loop, and suffix; and an exact return condition
for the inserted loop with specified holonomy z. No centrality,
inverse-edge law, or positivity assumption is required. -/
theorem groupTransportedKernel_inserted_loop_invariant_iff_trivial_holonomy
    (g : V → V → G) (ψ : V → G)
    (start : V) (pre loop suffix : List V)
    (z : G)
    (hloop :
      pathTransport g (pathTransport g start pre).2 loop =
        (z, (pathTransport g start pre).2)) :
    (groupTransportedKernel g ψ start
      ((pre ++ loop) ++ suffix) =
      groupTransportedKernel g ψ start (pre ++ suffix)) ↔
    z = 1 := by
  have hfactor := groupTransportedKernel_general_loop_factor
    g ψ start pre loop suffix z hloop
  rw [hfactor, groupTransportedKernel_append]
  constructor
  · intro h
    rw [mul_assoc] at h
    have hcancel :=
      mul_left_cancel h
    have hconj :
        (ψ (pathTransport g start pre).2)⁻¹ * z *
          ψ (pathTransport g start pre).2 = 1 :=
      mul_right_cancel (b := groupTransportedKernel g ψ start pre) (by simpa using hcancel)
    calc
      z = ψ (pathTransport g start pre).2 *
          ((ψ (pathTransport g start pre).2)⁻¹ * z *
            ψ (pathTransport g start pre).2) *
          (ψ (pathTransport g start pre).2)⁻¹ := by
            group
      _ = 1 := by rw [hconj]; group
  · intro hz
    rw [hz]
    group

end CRPCRD.Omnidirectional
