import Mathlib
import CRPCRD.GeneralGroupTransportPullback

/-!
# Group-valued triangular holonomy

A finite non-Abelian extension of the edge-transport identities used
as discrete analogues of the connection and curvature discussion in
the omnidirectional CRD paper.

The oriented triangle based at i is represented by the path [j, k, i].
Its holonomy is a closed-path transport. Consequently, gauge changes
act by conjugation at the base vertex, and pullback along a vertex map
agrees with the holonomy of the image triangle.

This is a finite graph construction. It is not the curvature 2-form
F = dA of Proposition 11.2, does not define smooth differential
geometry, and does not prove a continuum Stokes theorem.
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/-- Ordered holonomy around the oriented triangle i → j → k → i. -/
def groupTriangleHolonomy
    (A : GroupEdgeTransport V G) (i j k : V) : G :=
  groupPathTransport A i [j, k, i]

/-- The triangular path returns to its base vertex. -/
theorem groupTrianglePath_closed (i j k : V) :
    discretePathEndpoint i [j, k, i] = i := by
  rfl

/-- Under a vertex gauge transformation, triangular holonomy is
conjugated by the gauge element at its base vertex. -/
theorem groupTriangleHolonomy_gauge_conjugate
    (A : GroupEdgeTransport V G) (u : V → G)
    (i j k : V) :
    groupTriangleHolonomy (groupEdgeGaugeTransform A u) i j k =
      u i * groupTriangleHolonomy A i j k * (u i)⁻¹ := by
  unfold groupTriangleHolonomy
  exact groupClosedPathTransport_gauge_conjugate
    A u i [j, k, i] (groupTrianglePath_closed i j k)

/-- Triangle holonomy commutes with pullback along a vertex map. -/
theorem groupTriangleHolonomy_pullback
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G) (x y z : M) :
    groupTriangleHolonomy (groupPullbackEdgeTransport q A) x y z =
      groupTriangleHolonomy A (q x) (q y) (q z) := by
  unfold groupTriangleHolonomy
  exact groupPathTransport_pullback q A x [y, z, x]

/-- The gauge-conjugation law for triangle holonomy is compatible
with pullback of both the edge transport and the gauge field. -/
theorem groupTriangleHolonomy_pullback_gauge_conjugate
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G) (u : Q → G)
    (x y z : M) :
    groupTriangleHolonomy
        (groupPullbackEdgeTransport q (groupEdgeGaugeTransform A u))
        x y z =
      u (q x) *
        groupTriangleHolonomy (groupPullbackEdgeTransport q A) x y z *
        (u (q x))⁻¹ := by
  rw [groupTriangleHolonomy_pullback,
    groupTriangleHolonomy_gauge_conjugate]
  rfl


/-- Moving the base vertex of a triangle from i to j conjugates
its holonomy by the transport along the edge i → j. -/
theorem groupTriangleHolonomy_cyclic_at_j
    (A : GroupEdgeTransport V G) (i j k : V) :
    groupTriangleHolonomy A j k i =
      A i j * groupTriangleHolonomy A i j k * (A i j)⁻¹ := by
  simp [groupTriangleHolonomy, groupPathTransport]
  group

/-- Moving the base vertex from i to k conjugates the holonomy by
the transport along the two-edge path i → j → k. -/
theorem groupTriangleHolonomy_cyclic_at_k
    (A : GroupEdgeTransport V G) (i j k : V) :
    groupTriangleHolonomy A k i j =
      (A j k * A i j) *
        groupTriangleHolonomy A i j k *
        (A j k * A i j)⁻¹ := by
  simp [groupTriangleHolonomy, groupPathTransport]
  group

/-- Reversing all three edges of a triangle inverts its holonomy
when every reverse edge carries the inverse group element. -/
theorem groupTriangleHolonomy_reverse
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (i j k : V) :
    groupTriangleHolonomy A i k j =
      (groupTriangleHolonomy A i j k)⁻¹ := by
  simp only [groupTriangleHolonomy, groupPathTransport]
  rw [hA i j, hA j k, hA k i]
  group

end CRPCRD.Omnidirectional
