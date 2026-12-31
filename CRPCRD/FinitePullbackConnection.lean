import Mathlib

/-!
# Discrete pullback of connections and curvature

An algebraic simplicial analogue of Proposition 11.2 in
"Omnidirectional Complementary Relational Dynamics".

A connection is represented by a real-valued edge 1-cochain and a
gauge parameter by a vertex 0-cochain. Pullback along a map of vertex
sets commutes with gauge transformation and with the triangle
curvature operator. This captures the chain-level identities behind
q* (A + dχ) = q*A + d(χ ∘ q) and q*(dA) = d(q*A).

This module does not construct smooth manifolds, differential forms,
principal bundles, or continuum exterior derivatives.
-/

namespace CRPCRD.Omnidirectional

/-- A real-valued discrete connection on oriented vertex pairs. -/
abbrev DiscreteConnection (V : Type*) := V → V → ℝ

/-- A real-valued gauge parameter on vertices. -/
abbrev DiscreteGaugeParameter (V : Type*) := V → ℝ

/-- Discrete exterior derivative of a vertex function on an edge. -/
def discreteGaugeDifferential
    {V : Type*} (χ : DiscreteGaugeParameter V) (i j : V) : ℝ :=
  χ j - χ i

/-- Add an exact discrete 1-cochain to a connection. -/
def discreteGaugeTransform
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) : DiscreteConnection V :=
  fun i j => A i j + discreteGaugeDifferential χ i j

/-- Gauge transformation of a real phase field. -/
def discretePhaseGaugeTransform
    {V : Type*} (ℏ : ℝ) (S χ : V → ℝ) : V → ℝ :=
  fun x => S x + ℏ * χ x

/-- Gauge-invariant discrete phase-gradient form dS − ℏA. -/
def discretePhaseVelocity
    {V : Type*} (ℏ : ℝ) (S : V → ℝ)
    (A : DiscreteConnection V) (i j : V) : ℝ :=
  S j - S i - ℏ * A i j

/-- The discrete phase-gradient form is invariant under simultaneous
phase and connection gauge transformations. -/
theorem discretePhaseVelocity_gauge_invariant
    {V : Type*} (ℏ : ℝ) (S χ : V → ℝ)
    (A : DiscreteConnection V) (i j : V) :
    discretePhaseVelocity ℏ
      (discretePhaseGaugeTransform ℏ S χ)
      (discreteGaugeTransform A χ) i j =
    discretePhaseVelocity ℏ S A i j := by
  simp [discretePhaseVelocity, discretePhaseGaugeTransform,
    discreteGaugeTransform, discreteGaugeDifferential]
  ring

/-- Pull a vertex scalar back along a map of vertex sets. -/
def discretePullbackScalar
    {M Q : Type*} (q : M → Q) (χ : DiscreteGaugeParameter Q) :
    DiscreteGaugeParameter M :=
  fun x => χ (q x)

/-- Pull a discrete connection back along a map of vertex sets. -/
def discretePullbackConnection
    {M Q : Type*} (q : M → Q) (A : DiscreteConnection Q) :
    DiscreteConnection M :=
  fun x y => A (q x) (q y)

/-- Pullback commutes with adding a discrete gauge differential. -/
theorem discretePullbackConnection_gauge
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q) :
    discretePullbackConnection q (discreteGaugeTransform A χ) =
      discreteGaugeTransform (discretePullbackConnection q A)
        (discretePullbackScalar q χ) := by
  funext x y
  simp [discretePullbackConnection, discreteGaugeTransform,
    discretePullbackScalar, discreteGaugeDifferential]

/-- Endpoint of a finite path of successive vertices. -/
def discretePathEndpoint {V : Type*} (start : V) : List V → V
  | [] => start
  | next :: rest => discretePathEndpoint next rest

/-- Additive transport (line integral) along a finite vertex path. -/
def discretePathIntegral
    {V : Type*} (A : DiscreteConnection V) (start : V) : List V → ℝ
  | [] => 0
  | next :: rest =>
      A start next + discretePathIntegral A next rest

/-- A path endpoint commutes with mapping every vertex by q. -/
theorem discretePathEndpoint_map
    {M Q : Type*} (q : M → Q) (start : M) (vertices : List M) :
    discretePathEndpoint (q start) (vertices.map q) =
      q (discretePathEndpoint start vertices) := by
  induction vertices generalizing start with
  | nil => rfl
  | cons next rest ih =>
      simp [discretePathEndpoint, ih]

/-- U(1)-valued holonomy along a finite oriented vertex path,
obtained by exponentiating its real connection transport. -/
noncomputable def discretePathHolonomy
    {V : Type*} (A : DiscreteConnection V) (start : V)
    (vertices : List V) : ℂ :=
  Complex.exp (Complex.I * (discretePathIntegral A start vertices : ℂ))

/-- Under an exact discrete gauge change, path transport changes by
the endpoint-minus-startpoint gauge value. -/
theorem discretePathIntegral_gauge_transform
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (start : V) (vertices : List V) :
    discretePathIntegral (discreteGaugeTransform A χ) start vertices =
      discretePathIntegral A start vertices +
        χ (discretePathEndpoint start vertices) - χ start := by
  induction vertices generalizing start with
  | nil =>
      simp [discretePathIntegral, discretePathEndpoint]
  | cons next rest ih =>
      simp [discretePathIntegral, discreteGaugeTransform,
        discreteGaugeDifferential, discretePathEndpoint, ih]
      ring

/-- An open-path holonomy transforms by the relative gauge phase at
its endpoint and starting point. This is the finite-path Wilson-line
covariance law; it requires no antisymmetry or closed-path assumption. -/
theorem discretePathHolonomy_gauge_covariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (start : V)
    (vertices : List V) :
    discretePathHolonomy (discreteGaugeTransform A χ) start vertices =
      Complex.exp
        (Complex.I *
          ((χ (discretePathEndpoint start vertices) : ℂ) -
            (χ start : ℂ))) *
        discretePathHolonomy A start vertices := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_gauge_transform]
  have hsplit :
      Complex.I *
          ((discretePathIntegral A start vertices +
            χ (discretePathEndpoint start vertices) - χ start : ℝ) : ℂ) =
        Complex.I * (discretePathIntegral A start vertices : ℂ) +
          Complex.I *
            ((χ (discretePathEndpoint start vertices) : ℂ) -
              (χ start : ℂ)) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]
  ring

/-- Holonomy around a closed finite path is invariant under every
exact vertex gauge transformation. -/
theorem discreteClosedPathHolonomy_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (start : V)
    (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathHolonomy (discreteGaugeTransform A χ) start vertices =
      discretePathHolonomy A start vertices := by
  rw [discretePathHolonomy_gauge_covariant, hclosed]
  simp

/-- Additive transport of a pulled-back connection equals transport
along the corresponding mapped path in the original vertex set. -/
theorem discretePathIntegral_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (start : M) (vertices : List M) :
    discretePathIntegral (discretePullbackConnection q A) start vertices =
      discretePathIntegral A (q start) (vertices.map q) := by
  induction vertices generalizing start with
  | nil => rfl
  | cons next rest ih =>
      simp [discretePathIntegral, discretePullbackConnection, ih]

/-- U(1) holonomy is natural under pullback of a finite vertex path:
exponentiating the pulled-back connection transport agrees with
mapping the path first and then computing holonomy in the original
vertex set. No injectivity or surjectivity assumption on the vertex
map is required. -/
theorem discretePathHolonomy_pullback
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (start : M) (vertices : List M) :
    discretePathHolonomy (discretePullbackConnection q A) start vertices =
      discretePathHolonomy A (q start) (vertices.map q) := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_pullback]

/-- Two successive vertex pullbacks act on finite-path U(1)
holonomy exactly as the composite vertex map. This is the
composition/coherence law for holonomy naturality; no injectivity,
surjectivity, or finiteness assumption on the vertex types is needed. -/
theorem discretePathHolonomy_pullback_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) (start : N) (vertices : List N) :
    discretePathHolonomy
        (discretePullbackConnection p (discretePullbackConnection q A))
        start vertices =
      discretePathHolonomy A (q (p start))
        ((vertices.map p).map q) := by
  calc
    discretePathHolonomy
        (discretePullbackConnection p (discretePullbackConnection q A))
        start vertices =
        discretePathHolonomy (discretePullbackConnection q A)
          (p start) (vertices.map p) :=
      discretePathHolonomy_pullback p
        (discretePullbackConnection q A) start vertices
    _ = discretePathHolonomy A (q (p start))
          ((vertices.map p).map q) :=
      discretePathHolonomy_pullback q A (p start) (vertices.map p)


/-- Gauge covariance and pullback naturality are compatible on every
finite path: pulling back a gauge-transformed connection produces the
same endpoint phase as transforming the original connection and then
mapping the path. This is the commuting compatibility law between
vertex pullback and the open-path Wilson-line gauge phase.

**Assumptions:** arbitrary vertex types, an arbitrary vertex map,
a real discrete connection, a real vertex gauge parameter, and a
finite path. No injectivity, surjectivity, antisymmetry, or closure
assumption is required. -/
theorem discretePathHolonomy_pullback_gauge_covariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (start : M) (vertices : List M) :
    discretePathHolonomy
        (discretePullbackConnection q (discreteGaugeTransform A χ))
        start vertices =
      Complex.exp
        (Complex.I *
          ((χ (q (discretePathEndpoint start vertices)) : ℂ) -
            (χ (q start) : ℂ))) *
        discretePathHolonomy A (q start) (vertices.map q) := by
  rw [discretePullbackConnection_gauge]
  rw [discretePathHolonomy_gauge_covariant]
  simp only [discretePullbackScalar, discretePathEndpoint_map]
  rw [discretePathHolonomy_pullback]

/-- Additive holonomy around a closed discrete path is gauge invariant. -/
theorem discretePathIntegral_closed_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral (discreteGaugeTransform A χ) start vertices =
      discretePathIntegral A start vertices := by
  rw [discretePathIntegral_gauge_transform, hclosed]
  ring

/-- The mapped image of a closed path remains closed under pullback. -/
theorem discretePathEndpoint_map_closed
    {M Q : Type*} (q : M → Q) (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathEndpoint (q start) (vertices.map q) = q start := by
  rw [discretePathEndpoint_map, hclosed]

/-- The endpoint of a concatenated path is the endpoint of
the second segment, started at the endpoint of the first segment. -/
theorem discretePathEndpoint_append
    {V : Type*} (start : V) (first second : List V) :
    discretePathEndpoint start (first ++ second) =
      discretePathEndpoint (discretePathEndpoint start first) second := by
  induction first generalizing start with
  | nil => rfl
  | cons next rest ih =>
      simp [discretePathEndpoint, ih]

/-- Additive transport along concatenated finite paths is the sum
of the transport along each segment, with the second segment based
at the first segment's endpoint. -/
theorem discretePathIntegral_append
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (first second : List V) :
    discretePathIntegral A start (first ++ second) =
      discretePathIntegral A start first +
        discretePathIntegral A
          (discretePathEndpoint start first) second := by
  induction first generalizing start with
  | nil => simp [discretePathIntegral, discretePathEndpoint]
  | cons next rest ih =>
      simp [discretePathIntegral, discretePathEndpoint, ih, add_assoc]



/-- U(1) holonomy is multiplicative under concatenation of finite
paths, with the second segment based at the endpoint of the first.
This is the composition law for finite Abelian parallel transport. -/
theorem discretePathHolonomy_append
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (first second : List V) :
    discretePathHolonomy A start (first ++ second) =
      discretePathHolonomy A start first *
        discretePathHolonomy A
          (discretePathEndpoint start first) second := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_append]
  have hsplit :
      Complex.I *
          ((discretePathIntegral A start first +
            discretePathIntegral A
              (discretePathEndpoint start first) second : ℝ) : ℂ) =
        Complex.I * (discretePathIntegral A start first : ℂ) +
          Complex.I *
            (discretePathIntegral A
              (discretePathEndpoint start first) second : ℂ) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]

/-- Closed-loop additive holonomy is additive under concatenation
of two based closed paths. -/
theorem discretePathIntegral_closed_append
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (first second : List V)
    (hfirst : discretePathEndpoint start first = start)
    (hsecond : discretePathEndpoint start second = start) :
    discretePathEndpoint start (first ++ second) = start ∧
      discretePathIntegral A start (first ++ second) =
        discretePathIntegral A start first +
          discretePathIntegral A start second := by
  constructor
  · rw [discretePathEndpoint_append, hfirst, hsecond]
  · rw [discretePathIntegral_append, hfirst]

/-- Concatenating two closed finite paths based at the same vertex
again gives a closed path, and its U(1) holonomy is the product of
the two loop holonomies. The second loop is based at the endpoint
of the first segment, which agrees with the common basepoint by
the first closure hypothesis. -/
theorem discretePathHolonomy_closed_append
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (first second : List V)
    (hfirst : discretePathEndpoint start first = start)
    (hsecond : discretePathEndpoint start second = start) :
    discretePathEndpoint start (first ++ second) = start ∧
      discretePathHolonomy A start (first ++ second) =
        discretePathHolonomy A start first *
          discretePathHolonomy A start second := by
  constructor
  · rw [discretePathEndpoint_append, hfirst, hsecond]
  · rw [discretePathHolonomy_append, hfirst]

/-- The discrete triangle curvature (the coboundary of an edge cochain). -/
def discreteTriangleCurvature
    {V : Type*} (A : DiscreteConnection V) (i j k : V) : ℝ :=
  A j k - A i k + A i j

/-- Curvature is invariant under an exact discrete gauge change. -/
theorem discreteTriangleCurvature_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k : V) :
    discreteTriangleCurvature (discreteGaugeTransform A χ) i j k =
      discreteTriangleCurvature A i j k := by
  simp [discreteTriangleCurvature, discreteGaugeTransform,
    discreteGaugeDifferential]
  ring

/-- The triangle curvature of a pulled-back connection is the
pullback of the original triangle curvature. -/
theorem discretePullbackCurvature
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) x y z =
      discreteTriangleCurvature A (q x) (q y) (q z) := rfl

/-- Pullback of a connection is functorial under composition of maps. -/
theorem discretePullbackConnection_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) :
    discretePullbackConnection (q ∘ p) A =
      discretePullbackConnection p
        (discretePullbackConnection q A) := rfl

/-- Pullback of a vertex gauge parameter is functorial under composition. -/
theorem discretePullbackScalar_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (χ : DiscreteGaugeParameter Q) :
    discretePullbackScalar (q ∘ p) χ =
      discretePullbackScalar p (discretePullbackScalar q χ) := rfl

/-- The pulled-back curvature remains unchanged by a pulled-back
gauge transformation. -/
theorem discretePullbackCurvature_gauge_invariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (x y z : M) :
    discreteTriangleCurvature
      (discretePullbackConnection q (discreteGaugeTransform A χ))
      x y z =
    discreteTriangleCurvature (discretePullbackConnection q A) x y z := by
  rw [discretePullbackConnection_gauge]
  exact discreteTriangleCurvature_gauge_invariant
    (discretePullbackConnection q A)
    (discretePullbackScalar q χ) x y z


/-- A pulled-back closed path has the same additive holonomy as its
image path in the original vertex set. This is the discrete
path-integral form of the angular-to-spatial holonomy identity. -/
theorem discretePathIntegral_pullback_closed
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral (discretePullbackConnection q A) start vertices =
      discretePathIntegral A (q start) (vertices.map q) := by
  exact discretePathIntegral_pullback q A start vertices

/-- Exact gauge changes of the angular connection remain invisible
to every pulled-back closed spatial path. -/
theorem discretePathIntegral_pullback_closed_gauge_invariant
    {M Q : Type*} (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (start : M) (vertices : List M)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral
        (discretePullbackConnection q (discreteGaugeTransform A χ))
        start vertices =
      discretePathIntegral (discretePullbackConnection q A)
        start vertices := by
  rw [discretePullbackConnection_gauge]
  exact discretePathIntegral_closed_gauge_invariant
    (discretePullbackConnection q A)
    (discretePullbackScalar q χ) start vertices hclosed


/-- Reverse the vertex list of a path, starting at its endpoint.
The returned list traverses the original edges in reverse order. -/
def discretePathReverseVertices
    {V : Type*} (start : V) : List V → List V
  | [] => []
  | next :: rest =>
      discretePathReverseVertices next rest ++ [start]

/-- Reversing a finite path returns to its original starting vertex. -/
theorem discretePathEndpoint_reverse
    {V : Type*} (start : V) (vertices : List V) :
    discretePathEndpoint
      (discretePathEndpoint start vertices)
      (discretePathReverseVertices start vertices) = start := by
  induction vertices generalizing start with
  | nil => rfl
  | cons next rest ih =>
      rw [discretePathReverseVertices, discretePathEndpoint_append]
      simp [discretePathEndpoint, ih]

/-- For an antisymmetric edge connection, reversing a finite path
negates its additive transport. This is the discrete inverse law
for Abelian parallel transport. -/
theorem discretePathIntegral_reverse
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (vertices : List V) :
    discretePathIntegral A
      (discretePathEndpoint start vertices)
      (discretePathReverseVertices start vertices) =
        -discretePathIntegral A start vertices := by
  induction vertices generalizing start with
  | nil =>
      simp [discretePathIntegral, discretePathReverseVertices,
        discretePathEndpoint]
  | cons next rest ih =>
      rw [discretePathReverseVertices, discretePathIntegral_append]
      change
        discretePathIntegral A (discretePathEndpoint next rest)
            (discretePathReverseVertices next rest) +
          discretePathIntegral A
            (discretePathEndpoint
              (discretePathEndpoint next rest)
              (discretePathReverseVertices next rest)) [start] =
          -(A start next + discretePathIntegral A next rest)
      rw [ih, discretePathEndpoint_reverse]
      simp only [discretePathIntegral]
      rw [hA next start]
      ring




/-- The U(1) holonomy of the reversed finite path is the
multiplicative inverse of the forward holonomy, expressed without
assuming that the holonomy is nonzero separately. -/
theorem discretePathHolonomy_reverse_mul
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (vertices : List V) :
    discretePathHolonomy A
        (discretePathEndpoint start vertices)
        (discretePathReverseVertices start vertices) *
      discretePathHolonomy A start vertices = 1 := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_reverse A hA]
  rw [← Complex.exp_add]
  have hsum :
      Complex.I *
          ((-discretePathIntegral A start vertices : ℝ) : ℂ) +
        Complex.I * (discretePathIntegral A start vertices : ℂ) = 0 := by
    push_cast
    ring
  rw [hsum]
  simp

/-- For an antisymmetric discrete connection, reversing a finite
path gives exactly the multiplicative inverse of its U(1) holonomy.
The antisymmetry assumption ensures that each reversed edge carries
the negative of the forward edge transport. -/
theorem discretePathHolonomy_reverse_eq_inv
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (vertices : List V) :
    discretePathHolonomy A
        (discretePathEndpoint start vertices)
        (discretePathReverseVertices start vertices) =
      (discretePathHolonomy A start vertices)⁻¹ := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_reverse A hA]
  have hneg :
      Complex.I *
          ((-discretePathIntegral A start vertices : ℝ) : ℂ) =
        -(Complex.I * (discretePathIntegral A start vertices : ℂ)) := by
    push_cast
    ring
  rw [hneg, Complex.exp_neg]

/-- A path followed by its reverse is a closed path with zero
additive transport for an antisymmetric edge connection. -/
theorem discretePathIntegral_roundtrip
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (vertices : List V) :
    discretePathEndpoint start
        (vertices ++ discretePathReverseVertices start vertices) = start ∧
      discretePathIntegral A start
        (vertices ++ discretePathReverseVertices start vertices) = 0 := by
  constructor
  · rw [discretePathEndpoint_append, discretePathEndpoint_reverse]
  · rw [discretePathIntegral_append, discretePathIntegral_reverse A hA]
    ring

/-- A finite path followed immediately by its reverse has trivial
U(1) holonomy. Thus every backtracking roundtrip is the identity
parallel transport, provided the edge connection is antisymmetric. -/
theorem discretePathHolonomy_roundtrip_eq_one
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (vertices : List V) :
    discretePathHolonomy A start
      (vertices ++ discretePathReverseVertices start vertices) = 1 := by
  unfold discretePathHolonomy
  have hroundtrip :=
    discretePathIntegral_roundtrip A hA start vertices
  rw [hroundtrip.2]
  simp

/-- The additive transport around an oriented discrete triangle is
exactly its coboundary curvature. -/
theorem discreteTriangleHolonomy_eq_curvature
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (i j k : V) :
    discretePathIntegral A i [j, k, i] =
      discreteTriangleCurvature A i j k := by
  simp only [discretePathIntegral, discreteTriangleCurvature]
  rw [hA i k]
  ring

/-- For an antisymmetric discrete connection, the U(1) holonomy
around an oriented triangle is the exponential of its discrete
triangle curvature. This identifies the multiplicative loop observable
with the additive simplicial curvature without choosing a branch of
the complex logarithm. -/
theorem discreteTriangleHolonomy_eq_exp_curvature
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k : V) :
    discretePathHolonomy A i [j, k, i] =
      Complex.exp
        (Complex.I * (discreteTriangleCurvature A i j k : ℂ)) := by
  unfold discretePathHolonomy
  rw [discreteTriangleHolonomy_eq_curvature A hA i j k]

/-- For an antisymmetric connection, the holonomy of a triangle
computed after pulling back the connection is the exponential of the
pulled-back triangle curvature. This combines path-holonomy naturality
with simplicial-curvature naturality, without requiring the vertex map
to be injective or surjective. -/
theorem discreteTriangleHolonomy_pullback_eq_exp_curvature
    {M Q : Type*} (q : M → Q) (A : DiscreteConnection Q)
    (hA : ∀ x y, A y x = -A x y) (i j k : M) :
    discretePathHolonomy (discretePullbackConnection q A) i [j, k, i] =
      Complex.exp
        (Complex.I *
          (discreteTriangleCurvature
            (discretePullbackConnection q A) i j k : ℂ)) := by
  have hpull : ∀ x y,
      (discretePullbackConnection q A) y x =
        -(discretePullbackConnection q A) x y := by
    intro x y
    exact hA (q x) (q y)
  calc
    discretePathHolonomy (discretePullbackConnection q A) i [j, k, i] =
      discretePathHolonomy A (q i) [q j, q k, q i] := by
        rw [discretePathHolonomy_pullback]
        rfl
    _ = Complex.exp
        (Complex.I *
          (discreteTriangleCurvature A (q i) (q j) (q k) : ℂ)) :=
      discreteTriangleHolonomy_eq_exp_curvature A hA (q i) (q j) (q k)
    _ = Complex.exp
        (Complex.I *
          (discreteTriangleCurvature
            (discretePullbackConnection q A) i j k : ℂ)) := by
      rw [discretePullbackCurvature]


/-- The oriented triangular loop is closed and its holonomy is the
gauge-invariant discrete curvature. -/
theorem discreteTriangleHolonomy_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k : V)
    (hA : ∀ x y, A y x = -A x y) :
    discretePathIntegral (discreteGaugeTransform A χ) i [j, k, i] =
      discreteTriangleCurvature A i j k := by
  have hclosed : discretePathEndpoint i [j, k, i] = i := by
    simp [discretePathEndpoint]
  rw [discretePathIntegral_closed_gauge_invariant A χ i [j, k, i] hclosed]
  exact discreteTriangleHolonomy_eq_curvature A hA i j k


/-- The U(1) holonomy of an oriented triangular loop is invariant
under every exact vertex gauge transformation. The statement is an
exponentiated closed-loop law and does not require antisymmetry of the
underlying discrete connection.

**Assumptions:** an arbitrary vertex type, real discrete connection,
real vertex gauge parameter, and three triangle vertices. -/
theorem discreteTriangleU1Holonomy_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k : V) :
    discretePathHolonomy (discreteGaugeTransform A χ) i [j, k, i] =
      discretePathHolonomy A i [j, k, i] := by
  have hclosed : discretePathEndpoint i [j, k, i] = i := by
    simp [discretePathEndpoint]
  exact discreteClosedPathHolonomy_gauge_invariant
    A χ i [j, k, i] hclosed


/-- The oriented sum of the four face curvatures on the boundary of
a tetrahedron vanishes. This is the finite simplicial identity
\partial² = 0 (a discrete Stokes/Bianchi identity). -/
theorem discreteTetrahedronBoundaryCurvature_eq_zero
    {V : Type*} (A : DiscreteConnection V) (i j k l : V) :
    discreteTriangleCurvature A j k l -
      discreteTriangleCurvature A i k l +
      discreteTriangleCurvature A i j l -
      discreteTriangleCurvature A i j k = 0 := by
  simp [discreteTriangleCurvature]
  ring

/-- The tetrahedral boundary-curvature identity is preserved by
pullback of the vertex set. -/
theorem discreteTetrahedronBoundaryCurvature_pullback
    {M Q : Type*} (q : M → Q) (A : DiscreteConnection Q)
    (i j k l : M) :
    discreteTriangleCurvature (discretePullbackConnection q A) j k l -
      discreteTriangleCurvature (discretePullbackConnection q A) i k l +
      discreteTriangleCurvature (discretePullbackConnection q A) i j l -
      discreteTriangleCurvature (discretePullbackConnection q A) i j k =
    discreteTriangleCurvature A (q j) (q k) (q l) -
      discreteTriangleCurvature A (q i) (q k) (q l) +
      discreteTriangleCurvature A (q i) (q j) (q l) -
      discreteTriangleCurvature A (q i) (q j) (q k) := by
  rfl

/-- The tetrahedral boundary-curvature identity is invariant under
an exact discrete gauge transformation. -/
theorem discreteTetrahedronBoundaryCurvature_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k l : V) :
    discreteTriangleCurvature (discreteGaugeTransform A χ) j k l -
      discreteTriangleCurvature (discreteGaugeTransform A χ) i k l +
      discreteTriangleCurvature (discreteGaugeTransform A χ) i j l -
      discreteTriangleCurvature (discreteGaugeTransform A χ) i j k = 0 := by
  simp only [discreteTriangleCurvature_gauge_invariant]
  exact discreteTetrahedronBoundaryCurvature_eq_zero A i j k l



/-- The oriented sum of the four triangular boundary holonomies of a
tetrahedron vanishes for an antisymmetric edge connection. This is a
finite path-integral form of the simplicial boundary identity. -/
theorem discreteTetrahedronBoundaryHolonomy_eq_zero
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discretePathIntegral A j [k, l, j] -
      discretePathIntegral A i [k, l, i] +
      discretePathIntegral A i [j, l, i] -
      discretePathIntegral A i [j, k, i] = 0 := by
  rw [discreteTriangleHolonomy_eq_curvature A hA j k l,
    discreteTriangleHolonomy_eq_curvature A hA i k l,
    discreteTriangleHolonomy_eq_curvature A hA i j l,
    discreteTriangleHolonomy_eq_curvature A hA i j k]
  exact discreteTetrahedronBoundaryCurvature_eq_zero A i j k l

/-- The oriented U(1) holonomies of the four faces of a finite
tetrahedron satisfy the multiplicative boundary identity: the product
with alternating inverse orientations is one. This is the exponentiated
simplicial boundary relation, assuming an antisymmetric edge connection. -/
theorem discreteTetrahedronBoundaryU1Holonomy_eq_one
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k l : V) :
    discretePathHolonomy A j [k, l, j] *
      (discretePathHolonomy A i [k, l, i])⁻¹ *
      discretePathHolonomy A i [j, l, i] *
      (discretePathHolonomy A i [j, k, i])⁻¹ = 1 := by
  unfold discretePathHolonomy
  rw [← Complex.exp_neg, ← Complex.exp_neg]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hboundary := discreteTetrahedronBoundaryHolonomy_eq_zero A hA i j k l
  have hboundaryC :
      (discretePathIntegral A j [k, l, j] : ℂ) -
        (discretePathIntegral A i [k, l, i] : ℂ) +
        (discretePathIntegral A i [j, l, i] : ℂ) -
        (discretePathIntegral A i [j, k, i] : ℂ) = 0 := by
    exact_mod_cast hboundary
  have hphase :
      Complex.I * (discretePathIntegral A j [k, l, j] : ℂ) +
        Complex.I * (-(discretePathIntegral A i [k, l, i] : ℂ)) +
        Complex.I * (discretePathIntegral A i [j, l, i] : ℂ) +
        Complex.I * (-(discretePathIntegral A i [j, k, i] : ℂ)) = 0 := by
    calc
      _ = Complex.I *
          ((discretePathIntegral A j [k, l, j] : ℂ) -
            (discretePathIntegral A i [k, l, i] : ℂ) +
            (discretePathIntegral A i [j, l, i] : ℂ) -
            (discretePathIntegral A i [j, k, i] : ℂ)) := by ring
      _ = 0 := by rw [hboundaryC]; simp
  simp only [mul_neg, add_assoc] at hphase ⊢
  rw [hphase]
  simp

/-- The oriented U(1) boundary product of a tetrahedron is
natural under arbitrary pullback of its vertex set: computing the
four face holonomies after pulling back the connection agrees with
mapping all four oriented face paths first. -/
theorem discreteTetrahedronBoundaryU1Holonomy_pullback
    {M Q : Type*} (q : M → Q) (A : DiscreteConnection Q)
    (i j k l : M) :
    discretePathHolonomy (discretePullbackConnection q A) j [k, l, j] *
      (discretePathHolonomy (discretePullbackConnection q A) i [k, l, i])⁻¹ *
      discretePathHolonomy (discretePullbackConnection q A) i [j, l, i] *
      (discretePathHolonomy (discretePullbackConnection q A) i [j, k, i])⁻¹ =
    discretePathHolonomy A (q j) [q k, q l, q j] *
      (discretePathHolonomy A (q i) [q k, q l, q i])⁻¹ *
      discretePathHolonomy A (q i) [q j, q l, q i] *
      (discretePathHolonomy A (q i) [q j, q k, q i])⁻¹ := by
  rw [discretePathHolonomy_pullback q A j [k, l, j],
    discretePathHolonomy_pullback q A i [k, l, i],
    discretePathHolonomy_pullback q A i [j, l, i],
    discretePathHolonomy_pullback q A i [j, k, i]]
  rfl




/-- Additive transport is linear in the edge connection. -/
theorem discretePathIntegral_add_connection
    {V : Type*} (A B : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathIntegral (fun x y => A x y + B x y) start vertices =
      discretePathIntegral A start vertices +
        discretePathIntegral B start vertices := by
  induction vertices generalizing start with
  | nil => simp [discretePathIntegral]
  | cons next rest ih =>
      simp [discretePathIntegral, ih, add_assoc, add_left_comm, add_comm]

/-- Scaling an edge connection scales every finite path integral. -/
theorem discretePathIntegral_smul_connection
    {V : Type*} (r : ℝ) (A : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathIntegral (fun x y => r * A x y) start vertices =
      r * discretePathIntegral A start vertices := by
  induction vertices generalizing start with
  | nil => simp [discretePathIntegral]
  | cons next rest ih =>
      simp [discretePathIntegral, ih, mul_add]

/-- Triangle curvature is additive in the connection. -/
theorem discreteTriangleCurvature_add
    {V : Type*} (A B : DiscreteConnection V) (i j k : V) :
    discreteTriangleCurvature (fun x y => A x y + B x y) i j k =
      discreteTriangleCurvature A i j k +
        discreteTriangleCurvature B i j k := by
  simp [discreteTriangleCurvature]
  ring

/-- Triangle curvature is homogeneous in the connection. -/
theorem discreteTriangleCurvature_smul
    {V : Type*} (r : ℝ) (A : DiscreteConnection V) (i j k : V) :
    discreteTriangleCurvature (fun x y => r * A x y) i j k =
      r * discreteTriangleCurvature A i j k := by
  simp [discreteTriangleCurvature]
  ring



/-- Reversing the orientation of a discrete triangle negates its
curvature when the edge connection is antisymmetric. -/
theorem discreteTriangleCurvature_reverse
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k : V) :
    discreteTriangleCurvature A i k j =
      -discreteTriangleCurvature A i j k := by
  simp only [discreteTriangleCurvature]
  rw [hA j k]
  ring

/-- Cyclically rotating the vertices preserves the oriented
discrete triangle curvature. -/
theorem discreteTriangleCurvature_cyclic
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k : V) :
    discreteTriangleCurvature A j k i =
      discreteTriangleCurvature A i j k := by
  simp only [discreteTriangleCurvature]
  rw [hA i k, hA i j]
  ring

/-- A degenerate discrete triangle with a repeated adjacent vertex
has zero curvature for an antisymmetric edge connection. -/
theorem discreteTriangleCurvature_degenerate
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j : V) :
    discreteTriangleCurvature A i j j = 0 := by
  have hdiag : A j j = 0 := by
    have h := hA j j
    linarith
  simp [discreteTriangleCurvature, hdiag]


/-- An immediately reversed edge pair inserted at an arbitrary
internal vertex contributes zero to additive path transport. -/
theorem discretePathIntegral_cancel_internal_spur
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (pathPrefix suffix : List V) (next : V) :
    discretePathIntegral A start
      (pathPrefix ++
        ([next, discretePathEndpoint start pathPrefix] ++ suffix)) =
      discretePathIntegral A start (pathPrefix ++ suffix) := by
  let pivot := discretePathEndpoint start pathPrefix
  have hspur : discretePathIntegral A pivot [next, pivot] = 0 := by
    simp only [discretePathIntegral]
    rw [hA pivot next]
    ring
  calc
    discretePathIntegral A start
        (pathPrefix ++ ([next, pivot] ++ suffix)) =
        discretePathIntegral A start pathPrefix +
          (discretePathIntegral A pivot [next, pivot] +
            discretePathIntegral A pivot suffix) := by
              rw [discretePathIntegral_append, discretePathIntegral_append]
              rfl
    _ = discretePathIntegral A start pathPrefix +
          discretePathIntegral A pivot suffix := by
            rw [hspur]
            ring
    _ = discretePathIntegral A start (pathPrefix ++ suffix) := by
            rw [discretePathIntegral_append]


/-- Inserting an arbitrary finite excursion followed by its
reverse at an internal vertex leaves U(1) holonomy unchanged. This
generalizes cancellation of a single reversed edge pair to a complete
finite backtracking segment; antisymmetry of the connection is assumed. -/
theorem discretePathHolonomy_cancel_internal_roundtrip
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (pathPrefix excursion suffix : List V) :
    discretePathHolonomy A start
      (pathPrefix ++
        ((excursion ++ discretePathReverseVertices
          (discretePathEndpoint start pathPrefix) excursion) ++ suffix)) =
    discretePathHolonomy A start (pathPrefix ++ suffix) := by
  let pivot := discretePathEndpoint start pathPrefix
  have hroundtrip := discretePathIntegral_roundtrip A hA pivot excursion
  have htransport :
      discretePathIntegral A start
        (pathPrefix ++
          ((excursion ++ discretePathReverseVertices pivot excursion) ++ suffix)) =
        discretePathIntegral A start (pathPrefix ++ suffix) := by
    calc
      _ = discretePathIntegral A start pathPrefix +
          discretePathIntegral A pivot
            ((excursion ++ discretePathReverseVertices pivot excursion) ++ suffix) := by
              rw [discretePathIntegral_append]
      _ = discretePathIntegral A start pathPrefix +
          (discretePathIntegral A pivot
              (excursion ++ discretePathReverseVertices pivot excursion) +
            discretePathIntegral A
              (discretePathEndpoint pivot
                (excursion ++ discretePathReverseVertices pivot excursion)) suffix) := by
              rw [discretePathIntegral_append]
      _ = discretePathIntegral A start pathPrefix +
          discretePathIntegral A pivot suffix := by
              rw [hroundtrip.1, hroundtrip.2]
              simp
      _ = discretePathIntegral A start (pathPrefix ++ suffix) := by
              rw [discretePathIntegral_append]
  unfold discretePathHolonomy
  rw [htransport]


/-- Inserting a reversed edge pair internally does not change the
endpoint of a finite path. -/
theorem discretePathEndpoint_cancel_internal_spur
    {V : Type*} (start : V) (pathPrefix suffix : List V) (next : V) :
    discretePathEndpoint start
      (pathPrefix ++
        ([next, discretePathEndpoint start pathPrefix] ++ suffix)) =
      discretePathEndpoint start (pathPrefix ++ suffix) := by
  simp only [discretePathEndpoint_append]
  rfl


/-- U(1) holonomy is unchanged when an immediately reversed edge
pair is inserted at an internal vertex of a finite path. -/
theorem discretePathHolonomy_cancel_internal_spur
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (pathPrefix suffix : List V) (next : V) :
    discretePathHolonomy A start
      (pathPrefix ++
        ([next, discretePathEndpoint start pathPrefix] ++ suffix)) =
      discretePathHolonomy A start (pathPrefix ++ suffix) := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_cancel_internal_spur A hA
    start pathPrefix suffix next]


/-- U(1) holonomy sends addition of discrete connections to
multiplication of holonomies along every finite path. This is the
character law for the additive real path transport after exponentiation;
no antisymmetry or closed-path assumption is required. -/
theorem discretePathHolonomy_add_connection
    {V : Type*} (A B : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathHolonomy (fun x y => A x y + B x y) start vertices =
      discretePathHolonomy A start vertices *
        discretePathHolonomy B start vertices := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_add_connection]
  have hsplit :
      Complex.I *
          ((discretePathIntegral A start vertices +
            discretePathIntegral B start vertices : ℝ) : ℂ) =
        Complex.I * (discretePathIntegral A start vertices : ℂ) +
          Complex.I * (discretePathIntegral B start vertices : ℂ) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]


/-- Along every finite path, an affine combination of two real
edge connections is represented by the product of the scaled phase
from the first connection and the holonomy of the second. This is the
finite-path affine character law; no antisymmetry or closedness is needed. -/
theorem discretePathHolonomy_affine_connection
    {V : Type*} (r : ℝ) (A B : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathHolonomy (fun x y => r * A x y + B x y) start vertices =
      Complex.exp
        (Complex.I * ((r * discretePathIntegral A start vertices : ℝ) : ℂ)) *
        discretePathHolonomy B start vertices := by
  unfold discretePathHolonomy
  rw [discretePathIntegral_add_connection,
    discretePathIntegral_smul_connection]
  have hphase :
      Complex.I *
          ((r * discretePathIntegral A start vertices +
            discretePathIntegral B start vertices : ℝ) : ℂ) =
        Complex.I *
            ((r * discretePathIntegral A start vertices : ℝ) : ℂ) +
          Complex.I * (discretePathIntegral B start vertices : ℂ) := by
    push_cast
    ring
  rw [hphase, Complex.exp_add]


/-- Pullback of a sum of discrete connections acts on finite-path
U(1) holonomy as the product of the two mapped holonomies. This
compatibility law combines naturality under arbitrary vertex maps
with the additive-connection character law; no antisymmetry,
injectivity, surjectivity, or closed-path assumption is required. -/
theorem discretePathHolonomy_pullback_add_connection
    {M Q : Type*} (q : M → Q)
    (A B : DiscreteConnection Q) (start : M) (vertices : List M) :
    discretePathHolonomy
        (discretePullbackConnection q (fun x y => A x y + B x y))
        start vertices =
      discretePathHolonomy A (q start) (vertices.map q) *
        discretePathHolonomy B (q start) (vertices.map q) := by
  calc
    discretePathHolonomy
        (discretePullbackConnection q (fun x y => A x y + B x y))
        start vertices =
      discretePathHolonomy
        (fun x y =>
          discretePullbackConnection q A x y +
            discretePullbackConnection q B x y)
        start vertices := by rfl
    _ =
      discretePathHolonomy (discretePullbackConnection q A) start vertices *
        discretePathHolonomy (discretePullbackConnection q B) start vertices :=
      discretePathHolonomy_add_connection
        (discretePullbackConnection q A)
        (discretePullbackConnection q B) start vertices
    _ =
      discretePathHolonomy A (q start) (vertices.map q) *
        discretePathHolonomy B (q start) (vertices.map q) := by
      rw [discretePathHolonomy_pullback, discretePathHolonomy_pullback]


/-- The finite-path affine holonomy law is natural under arbitrary
vertex pullback: scaling one connection by a real coefficient and
adding a second connection before pullback gives the same phase and
holonomy product as first mapping the path and then evaluating both
connections. No antisymmetry, injectivity, surjectivity, or closed-path
assumption is required. -/
theorem discretePathHolonomy_pullback_affine_connection
    {M Q : Type*} (q : M → Q) (r : ℝ)
    (A B : DiscreteConnection Q) (start : M) (vertices : List M) :
    discretePathHolonomy
        (discretePullbackConnection q (fun x y => r * A x y + B x y))
        start vertices =
      Complex.exp
        (Complex.I *
          ((r * discretePathIntegral A (q start) (vertices.map q) : ℝ) : ℂ)) *
        discretePathHolonomy B (q start) (vertices.map q) := by
  calc
    discretePathHolonomy
        (discretePullbackConnection q (fun x y => r * A x y + B x y))
        start vertices =
      discretePathHolonomy
        (fun x y =>
          r * discretePullbackConnection q A x y +
            discretePullbackConnection q B x y)
        start vertices := by rfl
    _ =
      Complex.exp
        (Complex.I *
          ((r * discretePathIntegral
            (discretePullbackConnection q A) start vertices : ℝ) : ℂ)) *
        discretePathHolonomy (discretePullbackConnection q B) start vertices :=
      discretePathHolonomy_affine_connection r
        (discretePullbackConnection q A)
        (discretePullbackConnection q B) start vertices
    _ =
      Complex.exp
        (Complex.I *
          ((r * discretePathIntegral A (q start) (vertices.map q) : ℝ) : ℂ)) *
        discretePathHolonomy B (q start) (vertices.map q) := by
      rw [discretePathIntegral_pullback, discretePathHolonomy_pullback]


/-- Pullback, exact gauge transformation, and affine combination of
finite discrete connections obey one joint U(1) holonomy law. The
endpoint gauge phase factors from the scaled path-integral phase,
while the unscaled connection contributes its own holonomy. No
antisymmetry, injectivity, surjectivity, or closed-path assumption is
required. -/
theorem discretePathHolonomy_pullback_gauge_affine_connection
    {M Q : Type*} (q : M → Q) (r : ℝ)
    (A B : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q)
    (start : M) (vertices : List M) :
    discretePathHolonomy
        (discretePullbackConnection q
          (discreteGaugeTransform (fun x y => r * A x y + B x y) χ))
        start vertices =
      Complex.exp
        (Complex.I *
          ((χ (q (discretePathEndpoint start vertices)) : ℂ) -
            (χ (q start) : ℂ))) *
        (Complex.exp
          (Complex.I *
            ((r * discretePathIntegral A (q start) (vertices.map q) : ℝ) : ℂ)) *
          discretePathHolonomy B (q start) (vertices.map q)) := by
  calc
    discretePathHolonomy
        (discretePullbackConnection q
          (discreteGaugeTransform (fun x y => r * A x y + B x y) χ))
        start vertices =
      Complex.exp
        (Complex.I *
          ((χ (q (discretePathEndpoint start vertices)) : ℂ) -
            (χ (q start) : ℂ))) *
        discretePathHolonomy (fun x y => r * A x y + B x y)
          (q start) (vertices.map q) :=
      discretePathHolonomy_pullback_gauge_covariant q
        (fun x y => r * A x y + B x y) χ start vertices
    _ =
      Complex.exp
        (Complex.I *
          ((χ (q (discretePathEndpoint start vertices)) : ℂ) -
            (χ (q start) : ℂ))) *
        (Complex.exp
          (Complex.I *
            ((r * discretePathIntegral A (q start) (vertices.map q) : ℝ) : ℂ)) *
          discretePathHolonomy B (q start) (vertices.map q)) := by
      rw [discretePathHolonomy_affine_connection]


/-- The oriented four-face U(1) boundary product of a tetrahedron
is invariant under an arbitrary exact vertex gauge transformation.
Each face path is closed, so no antisymmetry assumption on the
connection is needed for this gauge-invariance statement. -/
theorem discreteTetrahedronBoundaryU1Holonomy_gauge_invariant
    {V : Type*} (A : DiscreteConnection V)
    (χ : DiscreteGaugeParameter V) (i j k l : V) :
    discretePathHolonomy (discreteGaugeTransform A χ) j [k, l, j] *
      (discretePathHolonomy (discreteGaugeTransform A χ) i [k, l, i])⁻¹ *
      discretePathHolonomy (discreteGaugeTransform A χ) i [j, l, i] *
      (discretePathHolonomy (discreteGaugeTransform A χ) i [j, k, i])⁻¹ =
    discretePathHolonomy A j [k, l, j] *
      (discretePathHolonomy A i [k, l, i])⁻¹ *
      discretePathHolonomy A i [j, l, i] *
      (discretePathHolonomy A i [j, k, i])⁻¹ := by
  have h₁ : discretePathEndpoint j [k, l, j] = j := by
    simp [discretePathEndpoint]
  have h₂ : discretePathEndpoint i [k, l, i] = i := by
    simp [discretePathEndpoint]
  have h₃ : discretePathEndpoint i [j, l, i] = i := by
    simp [discretePathEndpoint]
  have h₄ : discretePathEndpoint i [j, k, i] = i := by
    simp [discretePathEndpoint]
  rw [discreteClosedPathHolonomy_gauge_invariant A χ j [k, l, j] h₁,
    discreteClosedPathHolonomy_gauge_invariant A χ i [k, l, i] h₂,
    discreteClosedPathHolonomy_gauge_invariant A χ i [j, l, i] h₃,
    discreteClosedPathHolonomy_gauge_invariant A χ i [j, k, i] h₄]


/-- Reversing the orientation of an antisymmetric discrete triangular
loop inverts its U(1) holonomy.

**Assumptions:** an arbitrary vertex type, an antisymmetric real
discrete connection, and three triangle vertices. -/
theorem discreteTriangleHolonomy_reverse_eq_inv
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y) (i j k : V) :
    discretePathHolonomy A i [k, j, i] =
      (discretePathHolonomy A i [j, k, i])⁻¹ := by
  have hend : discretePathEndpoint i [j, k, i] = i := by
    simp [discretePathEndpoint]
  have hrev :
      discretePathReverseVertices i [j, k, i] = [k, j, i] := by
    simp [discretePathReverseVertices]
  calc
    discretePathHolonomy A i [k, j, i] =
        discretePathHolonomy A
          (discretePathEndpoint i [j, k, i])
          (discretePathReverseVertices i [j, k, i]) := by
            rw [hend, hrev]
    _ = (discretePathHolonomy A i [j, k, i])⁻¹ :=
      discretePathHolonomy_reverse_eq_inv A hA i [j, k, i]


/-- The triangle curvature of a pulled-back affine connection splits
into the same affine combination of the two original curvatures on
the mapped triangle. This combines curvature linearity with pullback
naturality; no antisymmetry or injectivity/surjectivity assumption on
the vertex map is required. -/
theorem discretePullbackCurvature_affine
    {M Q : Type*} (q : M → Q) (r : ℝ)
    (A B : DiscreteConnection Q) (x y z : M) :
    discreteTriangleCurvature
        (discretePullbackConnection q (fun u v => r * A u v + B u v))
        x y z =
      r * discreteTriangleCurvature A (q x) (q y) (q z) +
        discreteTriangleCurvature B (q x) (q y) (q z) := by
  change discreteTriangleCurvature
      (fun u v => r * A (q u) (q v) + B (q u) (q v)) x y z = _
  rw [discreteTriangleCurvature_add]
  rw [discreteTriangleCurvature_smul]
  show r * discreteTriangleCurvature (discretePullbackConnection q A) x y z +
      discreteTriangleCurvature (discretePullbackConnection q B) x y z = _
  rw [discretePullbackCurvature, discretePullbackCurvature]


/-- Curvature naturality is compatible with two successive finite
vertex pullbacks: evaluating after both pullbacks is the same as
evaluating the original curvature on the twice-mapped triangle.
No injectivity, surjectivity, or antisymmetry assumption is required. -/
theorem discretePullbackCurvature_comp
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) (x y z : N) :
    discreteTriangleCurvature
        (discretePullbackConnection p (discretePullbackConnection q A))
        x y z =
      discreteTriangleCurvature A (q (p x)) (q (p y)) (q (p z)) := by
  rw [discretePullbackCurvature, discretePullbackCurvature]


/-- Cyclically shifting the basepoint of a closed finite path does
not change its U(1) holonomy. The path is split at an arbitrary
intermediate vertex and the two segments are concatenated in the
opposite cyclic order. No antisymmetry, injectivity, or nonzero-edge
assumption is needed.

**Assumptions:** an arbitrary vertex type, a real discrete connection,
two finite path segments, and closure of their concatenation. -/
theorem discretePathHolonomy_closed_cyclic_shift
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (first second : List V)
    (hclosed : discretePathEndpoint start (first ++ second) = start) :
    discretePathHolonomy A start (first ++ second) =
      discretePathHolonomy A
        (discretePathEndpoint start first) (second ++ first) := by
  have htail :
      discretePathEndpoint (discretePathEndpoint start first) second =
        start := by
    rw [← discretePathEndpoint_append]
    exact hclosed
  have htransport :
      discretePathIntegral A start (first ++ second) =
        discretePathIntegral A
          (discretePathEndpoint start first) (second ++ first) := by
    rw [discretePathIntegral_append, discretePathIntegral_append, htail]
    ring
  unfold discretePathHolonomy
  rw [htransport]


/-- Inserting a stationary step at any intermediate vertex leaves
the U(1) holonomy of a finite path unchanged. This is a discrete
reparameterization invariance: the inserted edge is a loop from a
vertex to itself and contributes zero transport.

**Assumptions:** an arbitrary vertex type, an antisymmetric real
discrete connection, a finite path prefix, and a vertex equal to
the prefix endpoint. -/
theorem discretePathHolonomy_stutter_invariant
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (pre suffix : List V) (x : V)
    (hendpoint : discretePathEndpoint start pre = x) :
    discretePathHolonomy A start (pre ++ x :: suffix) =
      discretePathHolonomy A start (pre ++ suffix) := by
  have hxx : A x x = 0 := by
    have h := hA x x
    linarith
  have htransport :
      discretePathIntegral A start (pre ++ x :: suffix) =
        discretePathIntegral A start (pre ++ suffix) := by
    calc
      discretePathIntegral A start (pre ++ x :: suffix) =
          discretePathIntegral A start pre +
            discretePathIntegral A
              (discretePathEndpoint start pre) (x :: suffix) := by
                rw [discretePathIntegral_append]
      _ = discretePathIntegral A start pre +
            discretePathIntegral A x (x :: suffix) := by
              rw [hendpoint]
      _ = discretePathIntegral A start pre +
            discretePathIntegral A x suffix := by
              simp [discretePathIntegral, hxx]
      _ = discretePathIntegral A start (pre ++ suffix) := by
            rw [discretePathIntegral_append, hendpoint]
  unfold discretePathHolonomy
  rw [htransport]


/-- Successive exact discrete gauge transformations compose by adding
their vertex gauge parameters. In particular, the additive group of
vertex functions acts on the space of real edge connections; no
antisymmetry, finiteness, or nondegeneracy assumption is required.

**Assumptions:** an arbitrary vertex type, a real discrete connection,
and two real-valued vertex gauge parameters. -/
theorem discreteGaugeTransform_comp
    {V : Type*} (A : DiscreteConnection V)
    (χ ψ : DiscreteGaugeParameter V) :
    discreteGaugeTransform (discreteGaugeTransform A χ) ψ =
      discreteGaugeTransform A (fun x => χ x + ψ x) := by
  funext i j
  simp [discreteGaugeTransform, discreteGaugeDifferential]
  ring



/-- Pullback along two successive vertex maps commutes with an exact
gauge transformation: the transformed connection can be pulled back
in either stage, and the resulting gauge parameter is the pullback
along the composite map. This is the joint functoriality law for the
finite discrete connection and its vertex gauge action.

**Assumptions:** arbitrary vertex types, maps between them, a real
discrete connection, and a real-valued vertex gauge parameter. -/
theorem discretePullbackConnection_comp_gauge
    {N M Q : Type*} (p : N → M) (q : M → Q)
    (A : DiscreteConnection Q) (χ : DiscreteGaugeParameter Q) :
    discretePullbackConnection p
        (discretePullbackConnection q (discreteGaugeTransform A χ)) =
      discreteGaugeTransform
        (discretePullbackConnection (q ∘ p) A)
        (discretePullbackScalar (q ∘ p) χ) := by
  rw [discretePullbackConnection_gauge,
    discretePullbackConnection_comp, discretePullbackScalar_comp]
  rw [discretePullbackConnection_gauge]


/-- Transporting a based closed loop to another vertex along an
arbitrary finite path and returning along the reversed path preserves
its U(1) holonomy. This is the finite abelian-holonomy form of
basepoint-change invariance.

**Assumptions:** an arbitrary vertex type, an antisymmetric real
discrete connection, a finite path, and a loop closed at the endpoint
of that path. -/
theorem discretePathHolonomy_conjugate_loop_eq
    {V : Type*} (A : DiscreteConnection V)
    (hA : ∀ x y, A y x = -A x y)
    (start : V) (path loop : List V)
    (hloop :
      discretePathEndpoint (discretePathEndpoint start path) loop =
        discretePathEndpoint start path) :
    discretePathHolonomy A start
        (path ++ (loop ++ discretePathReverseVertices start path)) =
      discretePathHolonomy A
        (discretePathEndpoint start path) loop := by
  rw [discretePathHolonomy_append, discretePathHolonomy_append, hloop]
  rw [discretePathHolonomy_reverse_eq_inv A hA start path]
  let p := discretePathHolonomy A start path
  let l := discretePathHolonomy A
    (discretePathEndpoint start path) loop
  have hp : p ≠ 0 := by
    simp [p, discretePathHolonomy]
  change p * (l * p⁻¹) = l
  calc
    p * (l * p⁻¹) = p * (p⁻¹ * l) := by rw [mul_comm l p⁻¹]
    _ = (p * p⁻¹) * l := by rw [← mul_assoc]
    _ = l := by rw [mul_inv_cancel₀ hp, one_mul]


/-- The holonomy of every finite path defined by a real discrete
connection lies on the unit circle. This U(1)-valuedness statement
does not require antisymmetry, path closure, or any condition on the
vertex type.

**Assumptions:** an arbitrary vertex type, a real-valued edge
connection, a starting vertex, and a finite vertex list. -/
theorem discretePathHolonomy_norm_eq_one
    {V : Type*} (A : DiscreteConnection V)
    (start : V) (vertices : List V) :
    ‖discretePathHolonomy A start vertices‖ = 1 := by
  simp [discretePathHolonomy, mul_comm Complex.I]


/-- Pullback holonomy for an affine combination remains covariant
when each component connection is independently gauge transformed.
The two endpoint gauge phases combine with the affine coefficient:
the phase is the endpoint difference of r * χ + ψ, while the
ungauged affine transport is the scaled A phase times the B holonomy.
This records the compatibility of independent gauge actions with
affine superposition and arbitrary vertex pullback.

**Assumptions:** arbitrary source and target vertex types, a vertex
map, two real edge connections, two real vertex gauge potentials,
a real affine coefficient, a starting vertex, and a finite path.
No antisymmetry, closed-path, injectivity, or surjectivity assumption
is required. -/
theorem discretePathHolonomy_pullback_two_gauge_affine_connection
    {M Q : Type*} (q : M → Q) (r : ℝ)
    (A B : DiscreteConnection Q)
    (χ ψ : DiscreteGaugeParameter Q)
    (start : M) (vertices : List M) :
    discretePathHolonomy
        (discretePullbackConnection q
          (fun x y =>
            r * discreteGaugeTransform A χ x y +
              discreteGaugeTransform B ψ x y))
        start vertices =
      Complex.exp
        (Complex.I *
          (((r * χ (q (discretePathEndpoint start vertices)) +
              ψ (q (discretePathEndpoint start vertices))) : ℝ) -
            (r * χ (q start) + ψ (q start) : ℝ) : ℂ)) *
        (Complex.exp
          (Complex.I *
            ((r * discretePathIntegral A (q start) (vertices.map q) : ℝ) : ℂ)) *
          discretePathHolonomy B (q start) (vertices.map q)) := by
  have hconnection :
      (fun x y =>
        r * discreteGaugeTransform A χ x y +
          discreteGaugeTransform B ψ x y) =
      discreteGaugeTransform
        (fun x y => r * A x y + B x y)
        (fun x => r * χ x + ψ x) := by
    funext x y
    simp [discreteGaugeTransform, discreteGaugeDifferential]
    ring
  rw [hconnection]
  exact discretePathHolonomy_pullback_gauge_affine_connection
    q r A B (fun x => r * χ x + ψ x) start vertices

end CRPCRD.Omnidirectional
