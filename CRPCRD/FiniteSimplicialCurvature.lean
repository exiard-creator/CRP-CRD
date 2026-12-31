
import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Finite simplicial curvature identities

A real edge cochain defines oriented triangle curvature by summing
its three edge values. This module adds quadrilateral triangulation
identities and pullback compatibility to the basic definitions in
FinitePullbackConnection.
-/

namespace CRPCRD.Omnidirectional

/-- Curvature of a pulled-back edge cochain is the curvature
of the image triangle. -/
theorem discreteTriangleCurvature_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) x y z =
      discreteTriangleCurvature A (q x) (q y) (q z) := by
  rfl

/-- Circulation around the oriented quadrilateral
i → j → k → l → i. -/
def discreteQuadrilateralCirculation
    {V : Type*} (A : DiscreteConnection V) (i j k l : V) : ℝ :=
  A i j + A j k + A k l + A l i

/-- The diagonal i--k triangulation reproduces the quadrilateral
boundary circulation as the sum of its two triangle curvatures. -/
theorem discreteQuadrilateralCirculation_split_ik
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j k +
      discreteTriangleCurvature A i k l =
        discreteQuadrilateralCirculation A i j k l := by
  simp only [discreteTriangleCurvature, discreteQuadrilateralCirculation]
  rw [hA i l]
  ring_nf

/-- The diagonal j--l triangulation reproduces the same
quadrilateral boundary circulation. -/
theorem discreteQuadrilateralCirculation_split_jl
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j l +
      discreteTriangleCurvature A j k l =
        discreteQuadrilateralCirculation A i j k l := by
  simp only [discreteTriangleCurvature, discreteQuadrilateralCirculation]
  rw [hA l i]
  ring_nf

/-- The total triangular curvature is independent of which diagonal
triangulates a quadrilateral, provided edge values are antisymmetric. -/
theorem discreteQuadrilateral_diagonal_independence
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discreteTriangleCurvature A i j k +
      discreteTriangleCurvature A i k l =
    discreteTriangleCurvature A i j l +
      discreteTriangleCurvature A j k l := by
  rw [discreteQuadrilateralCirculation_split_ik A hA,
    discreteQuadrilateralCirculation_split_jl A hA]


/-- Sum of the oriented triangle curvatures in the fan triangulation
of a finite polygonal path based at anchor. The list contains the
successive boundary vertices, excluding the anchor. -/
def discreteFanCurvature
    {V : Type*} (A : DiscreteConnection V) (anchor : V) :
    List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      discreteTriangleCurvature A anchor x y +
        discreteFanCurvature A anchor (y :: rest)

/-- Boundary circulation of the closed path from anchor through the
listed vertices and back to anchor. -/
def discreteFanBoundaryCirculation
    {V : Type*} (A : DiscreteConnection V) (anchor : V) :
    List V → ℝ
  | [] => 0
  | [x] => A anchor x + A x anchor
  | x :: y :: rest =>
      A anchor x + A x y +
        (discreteFanBoundaryCirculation A anchor (y :: rest) -
          A anchor y)

/-- Finite discrete Stokes identity for a fan triangulation: the sum
of the triangle curvatures equals the circulation around the polygonal
boundary. Antisymmetry of the edge cochain is the explicit orientation
condition; no geometric embedding or nondegeneracy of the vertices is
required. -/
theorem discreteFanCurvature_eq_boundary
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (anchor : V) (xs : List V) :
    discreteFanCurvature A anchor xs =
      discreteFanBoundaryCirculation A anchor xs := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature, discreteFanBoundaryCirculation]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature, discreteFanBoundaryCirculation,
            hA x anchor]
      | cons y rest =>
          simp only [discreteFanCurvature,
            discreteFanBoundaryCirculation,
            discreteTriangleCurvature]
          rw [ih]
          ring


/-- A vertex-potential gauge transformation leaves the curvature sum
of every finite fan triangulation unchanged. This is the finite
polygonal gauge-invariance law: the exact edge increments cancel on
each triangle, without requiring edge antisymmetry or geometric
nondegeneracy. -/
theorem discreteFanCurvature_gauge_invariant
    {V : Type*} (A : DiscreteConnection V) (χ : V → ℝ)
    (anchor : V) (xs : List V) :
    discreteFanCurvature
        (fun x y => A x y + χ y - χ x) anchor xs =
      discreteFanCurvature A anchor xs := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature]
      | cons y rest =>
          simp only [discreteFanCurvature, discreteTriangleCurvature]
          rw [ih]
          ring


/-- Appending one boundary edge to a finite fan adds exactly the
triangle swept out by that edge and the fan anchor. This is the
finite subdivision/concatenation law for oriented fan curvature. -/
theorem discreteFanCurvature_append_triangle
    {V : Type*} (A : DiscreteConnection V) (anchor : V)
    (xs : List V) (u v : V) :
    discreteFanCurvature A anchor (xs ++ [u, v]) =
      discreteFanCurvature A anchor (xs ++ [u]) +
        discreteTriangleCurvature A anchor u v := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature]
      | cons y rest =>
          simp only [List.cons_append, discreteFanCurvature]
          simp only [List.cons_append] at ih
          rw [ih]
          ring


/-- Splitting a finite fan at a shared boundary vertex separates its
curvature into the fan up to that vertex and the fan of the remaining
boundary segment. The identity holds for arbitrary lists and does not
require antisymmetry of the edge cochain. -/
theorem discreteFanCurvature_concat_split
    {V : Type*} (A : DiscreteConnection V) (anchor : V)
    (xs : List V) (y : V) (ys : List V) :
    discreteFanCurvature A anchor (xs ++ y :: ys) =
      discreteFanCurvature A anchor (xs ++ [y]) +
        discreteFanCurvature A anchor (y :: ys) := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature]
      | cons z rest =>
          simp only [List.cons_append, discreteFanCurvature]
          simp only [List.cons_append] at ih
          rw [ih]
          ring


/-- Reversing the boundary order of a finite fan reverses its
oriented curvature sum. This is the finite orientation-reversal law
for fan triangulations.

**Assumptions:** a real edge cochain on an arbitrary vertex type whose
edge values are antisymmetric under orientation reversal. -/
theorem discreteFanCurvature_reverse
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (anchor : V) (xs : List V) :
    discreteFanCurvature A anchor xs.reverse =
      - discreteFanCurvature A anchor xs := by
  have hreverse : ∀ (ys : List V) (y : V),
      discreteFanCurvature A anchor (ys.reverse ++ [y]) =
        - discreteFanCurvature A anchor (y :: ys) := by
    intro ys
    induction ys with
    | nil =>
        intro y
        simp [discreteFanCurvature]
    | cons z zs ih =>
        intro y
        have htri :
            discreteTriangleCurvature A anchor z y =
              - discreteTriangleCurvature A anchor y z := by
          simp only [discreteTriangleCurvature]
          have h1 := hA y z
          have h2 := hA anchor y
          have h3 := hA z anchor
          linarith
        calc
          discreteFanCurvature A anchor ((z :: zs).reverse ++ [y]) =
              discreteFanCurvature A anchor (zs.reverse ++ [z, y]) := by
                simp [List.reverse_cons, List.append_assoc]
          _ = discreteFanCurvature A anchor (zs.reverse ++ [z]) +
                discreteTriangleCurvature A anchor z y := by
                  simpa using
                    discreteFanCurvature_append_triangle
                      A anchor zs.reverse z y
          _ = - discreteFanCurvature A anchor (z :: zs) +
                discreteTriangleCurvature A anchor z y := by
                  rw [ih z]
          _ = - (discreteTriangleCurvature A anchor y z +
                discreteFanCurvature A anchor (z :: zs)) := by
                  rw [htri]
                  ring
  cases xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x ys =>
      simpa [List.reverse_cons] using hreverse ys x


/-- The curvature of a finite fan is natural under an arbitrary
vertex pullback: pulling back the edge connection and then summing
the fan triangles agrees with mapping every boundary vertex first
and evaluating the original fan curvature.

**Assumptions:** arbitrary vertex types, an arbitrary vertex map,
a real edge connection, an anchor, and a finite boundary list.
No injectivity, surjectivity, antisymmetry, or nondegeneracy
assumption is required. -/
theorem discreteFanCurvature_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (anchor : M) (xs : List M) :
    discreteFanCurvature (discretePullbackConnection q A) anchor xs =
      discreteFanCurvature A (q anchor) (xs.map q) := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature]
      | cons y rest =>
          simp [discreteFanCurvature, discreteTriangleCurvature,
            discretePullbackConnection, ih]


/-- Fan curvature is natural under a vertex pullback even when
the pulled-back connection is simultaneously changed by a gauge
potential pulled back from the target. This combines pullback
naturality with gauge cancellation, without an antisymmetry
assumption on the edge connection.

**Assumptions:** arbitrary source and target vertex types, a map
between them, a real edge connection on the target, a real gauge
potential on the target, an anchor, and a finite boundary list.
-/
theorem discreteFanCurvature_pullback_gauge_covariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : Q → ℝ)
    (anchor : M) (xs : List M) :
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection q A x y + χ (q y) - χ (q x))
        anchor xs =
      discreteFanCurvature A (q anchor) (xs.map q) := by
  calc
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection q A x y + χ (q y) - χ (q x))
        anchor xs =
      discreteFanCurvature (discretePullbackConnection q A)
        anchor xs := by
          exact discreteFanCurvature_gauge_invariant
            (discretePullbackConnection q A)
            (fun x => χ (q x)) anchor xs
    _ = discreteFanCurvature A (q anchor) (xs.map q) :=
      discreteFanCurvature_pullback q A anchor xs


/-- Subdividing one boundary edge of a finite fan changes its fan
curvature by exactly the curvature of the inserted triangle. This is
the finite subdivision-defect formula: all fan triangles away from the
subdivided edge cancel, leaving only the new local triangle.

**Assumptions:** an arbitrary vertex type, a real edge connection with
antisymmetric orientation, an anchor, a finite prefix and suffix, and
three boundary vertices. No injectivity or geometric nondegeneracy is
required. -/
theorem discreteFanCurvature_boundary_subdivision_defect
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (anchor : V) (xs : List V) (u w v : V) (ys : List V) :
    discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) =
      discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        discreteTriangleCurvature A u w v := by
  have htriangle :
      discreteTriangleCurvature A anchor u w +
          discreteTriangleCurvature A anchor w v =
        discreteTriangleCurvature A anchor u v +
          discreteTriangleCurvature A u w v := by
    simp only [discreteTriangleCurvature]
    ring
  have hnew := discreteFanCurvature_concat_split
    A anchor xs u (w :: v :: ys)
  have hold := discreteFanCurvature_concat_split
    A anchor xs u (v :: ys)
  have hnewTail :
      discreteFanCurvature A anchor (w :: v :: ys) =
        discreteTriangleCurvature A anchor w v +
          discreteFanCurvature A anchor (v :: ys) := by
    simp [discreteFanCurvature]
  have hOldTail :
      discreteFanCurvature A anchor (u :: v :: ys) =
        discreteTriangleCurvature A anchor u v +
          discreteFanCurvature A anchor (v :: ys) := by
    simp [discreteFanCurvature]
  calc
    discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) =
        discreteFanCurvature A anchor (xs ++ [u]) +
          discreteFanCurvature A anchor (u :: w :: v :: ys) := by
            simpa [List.append_assoc] using hnew
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u w +
            discreteFanCurvature A anchor (w :: v :: ys)) := by
            simp only [discreteFanCurvature]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u w +
            (discreteTriangleCurvature A anchor w v +
              discreteFanCurvature A anchor (v :: ys))) := by
            rw [hnewTail]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u v +
            discreteFanCurvature A anchor (v :: ys)) +
          discreteTriangleCurvature A u w v := by
            linarith [htriangle]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          discreteFanCurvature A anchor (u :: v :: ys) +
          discreteTriangleCurvature A u w v := by
            rw [← hOldTail]
    _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
          discreteTriangleCurvature A u w v := by
            rw [← hold]
            simpa [List.append_assoc] 


/-- Boundary subdivision defect for a finite fan does not require
antisymmetry of the edge cochain. Replacing one boundary edge by two
edges changes the fan curvature by exactly the curvature of the
inserted triangle, even for a completely arbitrary real edge function.

**Assumptions:** an arbitrary vertex type, an arbitrary real edge
connection, an anchor, finite prefix and suffix lists, and three
boundary vertices. No antisymmetry, injectivity, or geometric
nondegeneracy is required. -/
theorem discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
    {V : Type*} (A : DiscreteConnection V)
    (anchor : V) (xs : List V) (u w v : V) (ys : List V) :
    discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) =
      discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        discreteTriangleCurvature A u w v := by
  have htriangle :
      discreteTriangleCurvature A anchor u w +
          discreteTriangleCurvature A anchor w v =
        discreteTriangleCurvature A anchor u v +
          discreteTriangleCurvature A u w v := by
    simp only [discreteTriangleCurvature]
    ring
  have hnew := discreteFanCurvature_concat_split
    A anchor xs u (w :: v :: ys)
  have hold := discreteFanCurvature_concat_split
    A anchor xs u (v :: ys)
  have hnewTail :
      discreteFanCurvature A anchor (w :: v :: ys) =
        discreteTriangleCurvature A anchor w v +
          discreteFanCurvature A anchor (v :: ys) := by
    simp [discreteFanCurvature]
  have hOldTail :
      discreteFanCurvature A anchor (u :: v :: ys) =
        discreteTriangleCurvature A anchor u v +
          discreteFanCurvature A anchor (v :: ys) := by
    simp [discreteFanCurvature]
  calc
    discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) =
        discreteFanCurvature A anchor (xs ++ [u]) +
          discreteFanCurvature A anchor (u :: w :: v :: ys) := by
            simpa [List.append_assoc] using hnew
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u w +
            discreteFanCurvature A anchor (w :: v :: ys)) := by
            simp only [discreteFanCurvature]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u w +
            (discreteTriangleCurvature A anchor w v +
              discreteFanCurvature A anchor (v :: ys))) := by
            rw [hnewTail]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          (discreteTriangleCurvature A anchor u v +
            discreteFanCurvature A anchor (v :: ys)) +
          discreteTriangleCurvature A u w v := by
            linarith [htriangle]
    _ = discreteFanCurvature A anchor (xs ++ [u]) +
          discreteFanCurvature A anchor (u :: v :: ys) +
          discreteTriangleCurvature A u w v := by
            rw [← hOldTail]
    _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
          discreteTriangleCurvature A u w v := by
            rw [← hold]
            simpa [List.append_assoc]


/-- Finite fan curvature is bilinear in the edge connection:
a real linear combination of two edge cochains induces the same
linear combination of their total fan curvatures.

**Assumptions:** an arbitrary vertex type, two real edge cochains,
two real coefficients, an anchor, and a finite boundary list.
No antisymmetry, injectivity, or geometric nondegeneracy is required. -/
theorem discreteFanCurvature_linear_combination
    {V : Type*} (A B : DiscreteConnection V)
    (α β : ℝ) (anchor : V) (xs : List V) :
    discreteFanCurvature
        (fun x y => α * A x y + β * B x y) anchor xs =
      α * discreteFanCurvature A anchor xs +
        β * discreteFanCurvature B anchor xs := by
  induction xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [discreteFanCurvature]
      | cons y rest =>
          simp only [discreteFanCurvature, discreteTriangleCurvature]
          rw [ih]
          ring

/-- Reanchoring a finite fan at its first boundary vertex leaves its
total oriented curvature unchanged, provided the edge cochain is
antisymmetric. The two fans triangulate the same closed polygonal
cycle with different base vertices; this is a discrete basepoint
independence law, not merely a change of triangulation diagonal.

**Assumptions:** an arbitrary vertex type, an antisymmetric real edge
cochain, an anchor, a first boundary vertex, and a finite remaining
boundary list. No injectivity or geometric nondegeneracy is required. -/
theorem discreteFanCurvature_reanchor_invariant
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (anchor first : V) (rest : List V) :
    discreteFanCurvature A anchor (first :: rest) =
      discreteFanCurvature A first (rest ++ [anchor]) := by
  have hboundary (a b : V) (ys : List V) :
      discreteFanBoundaryCirculation A a (b :: ys) =
        discretePathIntegral A a ((b :: ys) ++ [a]) := by
    induction ys generalizing a b with
    | nil =>
        simp [discreteFanBoundaryCirculation, discretePathIntegral]
    | cons c tail ih =>
        simp [discreteFanBoundaryCirculation, discretePathIntegral,
          List.cons_append, ih]
        ring
  have hendpoint :
      discretePathEndpoint first (rest ++ [anchor]) = anchor := by
    rw [discretePathEndpoint_append]
    simp [discretePathEndpoint]
  have hcycle :
      discretePathIntegral A anchor ((first :: rest) ++ [anchor]) =
        discretePathIntegral A first ((rest ++ [anchor]) ++ [first]) := by
    calc
      discretePathIntegral A anchor ((first :: rest) ++ [anchor]) =
          discretePathIntegral A anchor
            ([first] ++ (rest ++ [anchor])) := by
              simp [List.cons_append]
      _ = discretePathIntegral A anchor [first] +
            discretePathIntegral A first (rest ++ [anchor]) := by
              exact discretePathIntegral_append A anchor [first]
                (rest ++ [anchor])
      _ = discretePathIntegral A first (rest ++ [anchor]) +
            discretePathIntegral A anchor [first] := by ring
      _ = discretePathIntegral A first
            ((rest ++ [anchor]) ++ [first]) := by
              conv_rhs => rw [discretePathIntegral_append, hendpoint]
  calc
    discreteFanCurvature A anchor (first :: rest) =
        discreteFanBoundaryCirculation A anchor (first :: rest) :=
      discreteFanCurvature_eq_boundary A hA anchor (first :: rest)
    _ = discretePathIntegral A anchor
          ((first :: rest) ++ [anchor]) :=
      hboundary anchor first rest
    _ = discretePathIntegral A first ((rest ++ [anchor]) ++ [first]) :=
      hcycle
    _ = discreteFanBoundaryCirculation A first (rest ++ [anchor]) := by
      have hright :
          discreteFanBoundaryCirculation A first (rest ++ [anchor]) =
            discretePathIntegral A first
              ((rest ++ [anchor]) ++ [first]) := by
        cases rest with
        | nil =>
            simpa using hboundary first anchor []
        | cons next tail =>
            simpa [List.cons_append] using
              hboundary first next (tail ++ [anchor])
      exact hright.symm
    _ = discreteFanCurvature A first (rest ++ [anchor]) :=
      (discreteFanCurvature_eq_boundary A hA first
        (rest ++ [anchor])).symm



/-- Fan-curvature pullback is coherent under composition of vertex
maps: two successive pullbacks give the same result as evaluating
the original fan after mapping its anchor and boundary list through
both maps. This is the finite simplicial composition law for fan
curvature.

**Assumptions:** arbitrary source, intermediate, and target vertex
types, two vertex maps, a real edge connection, an anchor, and a
finite boundary list. No injectivity, surjectivity, antisymmetry, or
nondegeneracy assumption is required. -/
theorem discreteFanCurvature_pullback_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) (anchor : N) (xs : List N) :
    discreteFanCurvature
        (discretePullbackConnection p
          (discretePullbackConnection q A)) anchor xs =
      discreteFanCurvature A (q (p anchor))
        ((xs.map p).map q) := by
  calc
    discreteFanCurvature
        (discretePullbackConnection p
          (discretePullbackConnection q A)) anchor xs =
      discreteFanCurvature (discretePullbackConnection q A)
        (p anchor) (xs.map p) :=
      discreteFanCurvature_pullback p
        (discretePullbackConnection q A) anchor xs
    _ = discreteFanCurvature A (q (p anchor))
          ((xs.map p).map q) :=
      discreteFanCurvature_pullback q A (p anchor) (xs.map p)


/-- Every exact real edge cochain has zero curvature on every finite
fan. Thus a connection obtained as the endpoint difference of a
vertex potential is flat on all fan-triangulated polygons, without
any antisymmetry or nondegeneracy assumption.

**Assumptions:** an arbitrary vertex type, a real vertex potential,
an anchor, and a finite boundary list. -/
theorem discreteFanCurvature_exactConnection_zero
    {V : Type*} (χ : V → ℝ) (anchor : V) (xs : List V) :
    discreteFanCurvature (fun x y => χ y - χ x) anchor xs = 0 := by
  have hzero :
      discreteFanCurvature (fun _ _ : V => 0) anchor xs = 0 := by
    induction xs with
    | nil =>
        simp [discreteFanCurvature]
    | cons x xs ih =>
        cases xs with
        | nil =>
            simp [discreteFanCurvature]
        | cons y rest =>
            simp only [discreteFanCurvature, discreteTriangleCurvature]
            rw [ih]
            ring
  have h := discreteFanCurvature_gauge_invariant
    (fun _ _ : V => 0) χ anchor xs
  simpa [hzero] using h


/-- Pullback and a pulled-back vertex gauge preserve the local
curvature defect created by subdividing a boundary edge. Thus the
refinement defect is computed entirely in the target connection:
it is the curvature of the image triangle, independently of the
source vertices or the chosen gauge potential.

**Assumptions:** arbitrary source and target vertex types, a vertex
map, a real edge connection and vertex gauge potential on the target,
an anchor, finite prefix and suffix lists, and three boundary
vertices. No antisymmetry, injectivity, surjectivity, or geometric
nondegeneracy assumption is required. -/
theorem discreteFanCurvature_subdivision_defect_pullback_gauge_covariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : Q → ℝ)
    (anchor : M) (xs : List M) (u w v : M) (ys : List M) :
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection q A x y + χ (q y) - χ (q x))
        anchor (xs ++ [u, w, v] ++ ys) =
      discreteFanCurvature A (q anchor)
          (xs.map q ++ [q u, q v] ++ ys.map q) +
        discreteTriangleCurvature A (q u) (q w) (q v) := by
  calc
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection q A x y + χ (q y) - χ (q x))
        anchor (xs ++ [u, w, v] ++ ys) =
      discreteFanCurvature A (q anchor)
        ((xs ++ [u, w, v] ++ ys).map q) :=
      discreteFanCurvature_pullback_gauge_covariant
        q A χ anchor (xs ++ [u, w, v] ++ ys)
    _ = discreteFanCurvature A (q anchor)
          (xs.map q ++ [q u, q v] ++ ys.map q) +
        discreteTriangleCurvature A (q u) (q w) (q v) := by
      simpa only [List.map_append, List.map_cons, List.map_nil] using
        (discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
          A (q anchor) (xs.map q) (q u) (q w) (q v) (ys.map q))



/-- A two-stage pullback with a gauge transformation at each stage
has the same finite fan curvature as the original target connection
pulled back along the composite vertex map. The intermediate gauge
potential is first pulled back to the intermediate vertex space, and
the source-level gauge potential is then applied after the second
pullback. Thus finite fan curvature is coherent under a genuinely
iterated pullback-and-gauge construction, not only under a single
combined transformation.

**Assumptions:** arbitrary source, intermediate, and target vertex
types, two vertex maps, a real target connection, real gauge
potentials on the target and source spaces, an anchor, and a finite
boundary list. No antisymmetry, injectivity, surjectivity, or
nondegeneracy assumption is required. -/
theorem discreteFanCurvature_two_stage_pullback_gauge_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (ψ : DiscreteGaugeParameter N)
    (anchor : N) (xs : List N) :
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection p
              (discreteGaugeTransform
                (discretePullbackConnection q A)
                (discretePullbackScalar q χ)) x y +
            ψ y - ψ x)
        anchor xs =
      discreteFanCurvature A (q (p anchor))
        ((xs.map p).map q) := by
  calc
    discreteFanCurvature
        (fun x y =>
          discretePullbackConnection p
              (discreteGaugeTransform
                (discretePullbackConnection q A)
                (discretePullbackScalar q χ)) x y +
            ψ y - ψ x)
        anchor xs =
      discreteFanCurvature
        (discretePullbackConnection p
          (discreteGaugeTransform
            (discretePullbackConnection q A)
            (discretePullbackScalar q χ)))
        anchor xs :=
      discreteFanCurvature_gauge_invariant
        (discretePullbackConnection p
          (discreteGaugeTransform
            (discretePullbackConnection q A)
            (discretePullbackScalar q χ)))
        ψ anchor xs
    _ =
      discreteFanCurvature
        (discretePullbackConnection p
          (discretePullbackConnection q A))
        anchor xs := by
      rw [discretePullbackConnection_gauge]
      have hconn :
          discreteGaugeTransform
              (discretePullbackConnection p
                (discretePullbackConnection q A))
              (discretePullbackScalar p
                (discretePullbackScalar q χ)) =
            fun x y =>
              discretePullbackConnection p
                  (discretePullbackConnection q A) x y +
                discretePullbackScalar p
                    (discretePullbackScalar q χ) y -
                  discretePullbackScalar p
                    (discretePullbackScalar q χ) x := by
        funext x y
        simp [discreteGaugeTransform, discreteGaugeDifferential]
        ring
      rw [hconn]
      exact discreteFanCurvature_gauge_invariant
        (discretePullbackConnection p
          (discretePullbackConnection q A))
        (discretePullbackScalar p (discretePullbackScalar q χ))
        anchor xs
    _ = discreteFanCurvature A (q (p anchor))
          ((xs.map p).map q) :=
      discreteFanCurvature_pullback_comp p q A anchor xs


/-- Boundary subdivision defects are linear under real linear
combinations of arbitrary edge cochains. The change in fan curvature
caused by inserting a boundary vertex is the same linear combination
of the two inserted-triangle curvatures. This compatibility law
combines finite fan linearity with the local subdivision identity.

**Assumptions:** an arbitrary vertex type, two arbitrary real edge
cochains, two real coefficients, an anchor, finite prefix and suffix
lists, and three boundary vertices. No antisymmetry, injectivity,
surjectivity, or geometric nondegeneracy assumption is required. -/
theorem discreteFanCurvature_linear_combination_boundary_subdivision_defect
    {V : Type*} (A B : DiscreteConnection V)
    (α β : ℝ) (anchor : V) (xs : List V)
    (u w v : V) (ys : List V) :
    discreteFanCurvature
        (fun x y => α * A x y + β * B x y)
        anchor (xs ++ [u, w, v] ++ ys) =
      α * discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        β * discreteFanCurvature B anchor (xs ++ [u, v] ++ ys) +
        (α * discreteTriangleCurvature A u w v +
          β * discreteTriangleCurvature B u w v) := by
  calc
    discreteFanCurvature
        (fun x y => α * A x y + β * B x y)
        anchor (xs ++ [u, w, v] ++ ys) =
      α * discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) +
        β * discreteFanCurvature B anchor (xs ++ [u, w, v] ++ ys) :=
      discreteFanCurvature_linear_combination A B α β anchor
        (xs ++ [u, w, v] ++ ys)
    _ =
      α * (discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        discreteTriangleCurvature A u w v) +
      β * (discreteFanCurvature B anchor (xs ++ [u, v] ++ ys) +
        discreteTriangleCurvature B u w v) := by
          rw [discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry]
          rw [discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry]
    _ =
      α * discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        β * discreteFanCurvature B anchor (xs ++ [u, v] ++ ys) +
        (α * discreteTriangleCurvature A u w v +
          β * discreteTriangleCurvature B u w v) := by
          ring


/-- Inserting two successive boundary vertices into one fan edge
produces the sum of the two local triangle curvatures. This is the
finite two-step refinement law: the total defect is independent of
whether it is computed as one refined chain or as the two successive
edge subdivisions.

**Assumptions:** an arbitrary vertex type, an arbitrary real edge
cochain, an anchor, finite prefix and suffix lists, and four boundary
vertices. No antisymmetry or nondegeneracy assumption is required. -/
theorem discreteFanCurvature_two_vertex_subdivision_defect
    {V : Type*} (A : DiscreteConnection V)
    (anchor : V) (xs : List V) (u a b v : V) (ys : List V) :
    discreteFanCurvature A anchor (xs ++ [u, a, b, v] ++ ys) =
      discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        discreteTriangleCurvature A u a b +
        discreteTriangleCurvature A u b v := by
  have hfirst :=
    discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
      A anchor xs u a b (v :: ys)
  have hsecond :=
    discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
      A anchor xs u b v ys
  calc
    discreteFanCurvature A anchor (xs ++ [u, a, b, v] ++ ys) =
        discreteFanCurvature A anchor (xs ++ [u, b, v] ++ ys) +
          discreteTriangleCurvature A u a b := by
            simpa [List.append_assoc] using hfirst
    _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
          discreteTriangleCurvature A u b v +
          discreteTriangleCurvature A u a b := by
            rw [hsecond]
    _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
          discreteTriangleCurvature A u a b +
          discreteTriangleCurvature A u b v := by
            ring



/-- A finite fan is invariant under every single-edge boundary
subdivision if and only if every local triangle has zero curvature.
This is a local-to-global flatness criterion: the universal
subdivision defect detects precisely the triangle-curvature
obstruction, even when the edge cochain has no antisymmetry.

**Assumptions:** an arbitrary vertex type and an arbitrary real edge
cochain. The forward implication uses the empty-prefix/empty-suffix
test fan; the reverse implication holds for all finite contexts.
No antisymmetry, injectivity, surjectivity, or nondegeneracy
assumption is required. -/
theorem discreteFanCurvature_subdivision_invariant_iff_triangle_flat
    {V : Type*} (A : DiscreteConnection V) :
    (∀ (anchor : V) (xs : List V) (u w v : V) (ys : List V),
      discreteFanCurvature A anchor (xs ++ [u, w, v] ++ ys) =
        discreteFanCurvature A anchor (xs ++ [u, v] ++ ys)) ↔
      (∀ u w v : V, discreteTriangleCurvature A u w v = 0) := by
  constructor
  · intro h u w v
    have hcontext := h u [] u w v []
    have hdefect :=
      discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
        A u [] u w v []
    have hcontext' :
        discreteFanCurvature A u [u, w, v] =
          discreteFanCurvature A u [u, v] := by
      simpa using hcontext
    have hdefect' :
        discreteFanCurvature A u [u, w, v] =
          discreteFanCurvature A u [u, v] +
            discreteTriangleCurvature A u w v := by
      simpa using hdefect
    linarith
  · intro h anchor xs u w v ys
    rw [discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry]
    simp [h u w v]


/-- Refining two distinct boundary edges of a finite fan is additive:
the total change is the sum of the two local fan-curvature patches.
The inserted chains may have arbitrary finite lengths, and the edge
cochain need not be antisymmetric. This gives a compositional
two-edge refinement law rather than only a one-edge defect formula.

**Assumptions:** an arbitrary vertex type and real edge connection,
an anchor, arbitrary finite prefix, middle, and suffix lists, two
finite inserted-vertex lists, and four endpoints delimiting the two
refined edges. No antisymmetry, injectivity, or geometric
nondegeneracy assumption is required. -/
theorem discreteFanCurvature_two_boundary_refinements_additive
    {V : Type*} (A : DiscreteConnection V)
    (anchor : V) (xs ws ys zs ts : List V)
    (u v p q : V) :
    discreteFanCurvature A anchor
        (xs ++ [u] ++ ws ++ [v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) =
      discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p, q] ++ ts) +
        discreteFanCurvature A u (ws ++ [v]) +
        discreteFanCurvature A p (zs ++ [q]) := by
  have hfirst :=
    discreteFanCurvature_finite_boundary_refinement_defect
      A anchor xs ws (ys ++ [p] ++ zs ++ [q] ++ ts) u v
  have hfirst' :
      discreteFanCurvature A anchor
          (xs ++ [u] ++ ws ++ [v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) =
        discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) +
          discreteFanCurvature A u (ws ++ [v]) := by
    simpa [List.append_assoc] using hfirst
  have hsecond :=
    discreteFanCurvature_finite_boundary_refinement_defect
      A anchor (xs ++ [u, v] ++ ys) zs ts p q
  have hsecond' :
      discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) =
        discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p, q] ++ ts) +
          discreteFanCurvature A p (zs ++ [q]) := by
    simpa [List.append_assoc] using hsecond
  calc
    discreteFanCurvature A anchor
        (xs ++ [u] ++ ws ++ [v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) =
      discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p] ++ zs ++ [q] ++ ts) +
        discreteFanCurvature A u (ws ++ [v]) := hfirst'
    _ =
      discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p, q] ++ ts) +
        discreteFanCurvature A p (zs ++ [q]) +
        discreteFanCurvature A u (ws ++ [v]) := by
          rw [hsecond']
    _ =
      discreteFanCurvature A anchor
          (xs ++ [u, v] ++ ys ++ [p, q] ++ ts) +
        discreteFanCurvature A u (ws ++ [v]) +
        discreteFanCurvature A p (zs ++ [q]) := by
          ring

end CRPCRD.Omnidirectional

namespace CRPCRD.Omnidirectional

/-- The finite fan-curvature/boundary-circulation Stokes identity
holds for every anchor and every finite boundary list if and only if
the edge connection is antisymmetric. Thus antisymmetry is not only
sufficient for the discrete Stokes formula: it is exactly detected
by the one-vertex closed boundary tests.

**Assumptions:** an arbitrary vertex type and an arbitrary real edge
connection. No injectivity, geometric realization, or
nondegeneracy assumption is required. -/
theorem discreteFanCurvature_stokes_identity_iff_antisymmetric
    {V : Type*} (A : DiscreteConnection V) :
    (∀ (anchor : V) (xs : List V),
      discreteFanCurvature A anchor xs =
        discreteFanBoundaryCirculation A anchor xs) ↔
      (∀ x y : V, A y x = -A x y) := by
  constructor
  · intro h x y
    have hxy := h x [y]
    simp only [discreteFanCurvature, discreteFanBoundaryCirculation] at hxy
    linarith
  · intro h anchor xs
    exact discreteFanCurvature_eq_boundary A h anchor xs





/-- Refining one boundary edge of a finite fan by an arbitrary finite
vertex chain changes the total fan curvature by exactly the fan
curvature swept out by that chain from the initial endpoint. This
extends the single-vertex subdivision defect to an arbitrary finite
edge-path refinement, with no restriction on the edge cochain.

**Assumptions:** an arbitrary vertex type, an arbitrary real edge
connection, an anchor, finite prefix, inserted-vertex, and suffix
lists, and the two endpoints of the refined boundary edge. No
antisymmetry, injectivity, or geometric nondegeneracy is required. -/
theorem discreteFanCurvature_finite_boundary_refinement_defect
    {V : Type*} (A : DiscreteConnection V)
    (anchor : V) (xs ws ys : List V) (u v : V) :
    discreteFanCurvature A anchor
        (xs ++ [u] ++ ws ++ [v] ++ ys) =
      discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
        discreteFanCurvature A u (ws ++ [v]) := by
  induction ws generalizing xs with
  | nil =>
      simp [discreteFanCurvature]
  | cons w ws ih =>
      cases ws with
      | nil =>
          simpa [List.append_assoc, discreteFanCurvature] using
            (discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
              A anchor xs u w v ys)
      | cons z rest =>
          have hstep :=
            discreteFanCurvature_boundary_subdivision_defect_without_antisymmetry
              A anchor xs u w z (rest ++ [v] ++ ys)
          have hrec := ih xs
          have hstep' :
              discreteFanCurvature A anchor
                  (xs ++ [u] ++ (w :: z :: rest) ++ [v] ++ ys) =
                discreteFanCurvature A anchor
                    (xs ++ [u] ++ (z :: rest) ++ [v] ++ ys) +
                  discreteTriangleCurvature A u w z := by
            simpa [List.append_assoc] using hstep
          have hrec' :
              discreteFanCurvature A anchor
                  (xs ++ [u] ++ (z :: rest) ++ [v] ++ ys) =
                discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
                  discreteFanCurvature A u (z :: rest ++ [v]) := by
            simpa [List.append_assoc] using hrec
          calc
            discreteFanCurvature A anchor
                (xs ++ [u] ++ (w :: z :: rest) ++ [v] ++ ys) =
              discreteFanCurvature A anchor
                  (xs ++ [u] ++ (z :: rest) ++ [v] ++ ys) +
                discreteTriangleCurvature A u w z := hstep'
            _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
                  discreteFanCurvature A u (z :: rest ++ [v]) +
                  discreteTriangleCurvature A u w z := by
                    rw [hrec']
            _ = discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
                  discreteFanCurvature A u (w :: z :: rest ++ [v]) := by
                    show discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
                          discreteFanCurvature A u (z :: rest ++ [v]) +
                          discreteTriangleCurvature A u w z =
                        discreteFanCurvature A anchor (xs ++ [u, v] ++ ys) +
                          (discreteTriangleCurvature A u w z +
                            discreteFanCurvature A u (z :: rest ++ [v]))
                    ring

end CRPCRD.Omnidirectional
