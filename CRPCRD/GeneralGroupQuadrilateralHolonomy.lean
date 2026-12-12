import Mathlib
import CRPCRD.GeneralGroupTriangleHolonomy

/-!
# Non-Abelian quadrilateral holonomy and diagonal subdivision

A finite graph extension of the path-holonomy and pullback identities
related to Proposition 11.2 of the omnidirectional CRD paper.

The quadrilateral loop is decomposed into two based triangular loops
along a chosen diagonal. Since the transport group need not be
commutative, the two triangle holonomies occur in a prescribed order.
The result is conditional on reverse-oriented edge transports being
mutual inverses.

This is a finite algebraic subdivision identity. It is not a smooth
surface holonomy construction, a non-Abelian Stokes theorem, or a
continuum curvature formula.
-/

namespace CRPCRD.Omnidirectional

variable {V G : Type*} [Group G]

/-- Ordered holonomy around i → j → k → l → i. -/
def groupQuadrilateralHolonomy
    (A : GroupEdgeTransport V G) (i j k l : V) : G :=
  groupPathTransport A i [j, k, l, i]

/-- The quadrilateral loop returns to its initial vertex. -/
theorem groupQuadrilateralPath_closed (i j k l : V) :
    discretePathEndpoint i [j, k, l, i] = i := by
  rfl

/-- Edge expansion of the quadrilateral holonomy in traversal order. -/
theorem groupQuadrilateralHolonomy_eq_edges
    (A : GroupEdgeTransport V G) (i j k l : V) :
    groupQuadrilateralHolonomy A i j k l =
      A l i * A k l * A j k * A i j := by
  simp [groupQuadrilateralHolonomy, groupPathTransport]

/-- A quadrilateral loop is the ordered product of the two
triangular loops obtained by inserting the diagonal i--k.

The second triangle is multiplied on the left because path transport
uses the convention that later traversed edges act on the left. -/
theorem groupQuadrilateralHolonomy_split_ik
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (i j k l : V) :
    groupQuadrilateralHolonomy A i j k l =
      groupTriangleHolonomy A i k l *
        groupTriangleHolonomy A i j k := by
  rw [groupQuadrilateralHolonomy_eq_edges,
    groupTriangleHolonomy, groupTriangleHolonomy]
  simp [groupPathTransport]
  rw [hA i k]
  group

/-- A vertex gauge transformation conjugates quadrilateral
holonomy at its base vertex. -/
theorem groupQuadrilateralHolonomy_gauge_conjugate
    (A : GroupEdgeTransport V G) (u : V → G)
    (i j k l : V) :
    groupQuadrilateralHolonomy (groupEdgeGaugeTransform A u) i j k l =
      u i * groupQuadrilateralHolonomy A i j k l * (u i)⁻¹ := by
  unfold groupQuadrilateralHolonomy
  exact groupClosedPathTransport_gauge_conjugate
    A u i [j, k, l, i] (groupQuadrilateralPath_closed i j k l)

/-- Quadrilateral holonomy commutes with pullback along a vertex map. -/
theorem groupQuadrilateralHolonomy_pullback
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G) (x y z w : M) :
    groupQuadrilateralHolonomy
      (groupPullbackEdgeTransport q A) x y z w =
    groupQuadrilateralHolonomy A (q x) (q y) (q z) (q w) := by
  unfold groupQuadrilateralHolonomy
  exact groupPathTransport_pullback q A x [y, z, w, x]

/-- The ordered diagonal subdivision remains compatible with
pullback of the edge transport. -/
theorem groupQuadrilateralHolonomy_pullback_split_ik
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (x y z w : M) :
    groupQuadrilateralHolonomy
      (groupPullbackEdgeTransport q A) x y z w =
    groupTriangleHolonomy
      (groupPullbackEdgeTransport q A) x z w *
    groupTriangleHolonomy
      (groupPullbackEdgeTransport q A) x y z := by
  exact groupQuadrilateralHolonomy_split_ik
    (groupPullbackEdgeTransport q A)
    (by intro a b; exact hA (q a) (q b)) x y z w


/-- The other diagonal j--l gives a second factorization. Its
second triangular loop is based at j, so it is transported back to
the base vertex i by conjugation with the edge i → j. The order is
essential in a non-Abelian group. -/
theorem groupQuadrilateralHolonomy_split_jl
    (A : GroupEdgeTransport V G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (i j k l : V) :
    groupQuadrilateralHolonomy A i j k l =
      groupTriangleHolonomy A i j l *
        (A j i * groupTriangleHolonomy A j k l * A i j) := by
  rw [groupQuadrilateralHolonomy_eq_edges,
    groupTriangleHolonomy, groupTriangleHolonomy]
  simp [groupPathTransport]
  rw [hA i j, hA j l]
  group


/-- The second diagonal factorization is also preserved by pullback.
The conjugating edge and the triangle based at the second vertex are
both pulled back, so the basepoint correction is retained exactly. -/
theorem groupQuadrilateralHolonomy_pullback_split_jl
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G)
    (hA : ∀ x y, A y x = (A x y)⁻¹)
    (x y z w : M) :
    groupQuadrilateralHolonomy
      (groupPullbackEdgeTransport q A) x y z w =
    groupTriangleHolonomy
      (groupPullbackEdgeTransport q A) x y w *
      ((groupPullbackEdgeTransport q A) y x *
        groupTriangleHolonomy
          (groupPullbackEdgeTransport q A) y z w *
        (groupPullbackEdgeTransport q A) x y) := by
  exact groupQuadrilateralHolonomy_split_jl
    (groupPullbackEdgeTransport q A)
    (by intro a b; exact hA (q a) (q b)) x y z w

/-- Gauge conjugation of quadrilateral holonomy is compatible with
pullback of both the edge transport and the vertex gauge. -/
theorem groupQuadrilateralHolonomy_pullback_gauge_conjugate
    {M Q : Type*} (q : M → Q)
    (A : GroupEdgeTransport Q G) (u : Q → G)
    (x y z w : M) :
    groupQuadrilateralHolonomy
        (groupPullbackEdgeTransport q (groupEdgeGaugeTransform A u))
        x y z w =
      u (q x) *
        groupQuadrilateralHolonomy
          (groupPullbackEdgeTransport q A) x y z w *
        (u (q x))⁻¹ := by
  rw [groupQuadrilateralHolonomy_pullback,
    groupQuadrilateralHolonomy_gauge_conjugate,
    groupQuadrilateralHolonomy_pullback]
  rfl

end CRPCRD.Omnidirectional
