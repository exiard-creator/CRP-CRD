# CRP-CRD Lean

A Lean 4 project formalizing selected mathematical statements from the
Complementary Relational Principle (CRP) and Complementary Relational
Dynamics (CRD) papers. The formalizations are deliberately scoped to
the hypotheses and mathematical structures actually encoded in Lean.

## Source papers

1. **Yoshida, “Complementary Relational Dynamics and Three-Dimensional Closure: From the CRP to Pair Exchange, Phase Flux, and Same-Type Hodge Return” (September 4, 2026).**  
   DOI: [10.5281/zenodo.22313447](https://doi.org/10.5281/zenodo.22313447)

2. **Yoshida, “Omnidirectional Complementary Relational Dynamics: Sphere-Indexed Kernels, Gauge Transport, Memory, and Two-Turn Return” (September 21, 2026).**  
   DOI: [10.5281/zenodo.23114723](https://doi.org/10.5281/zenodo.23114723)

## Formalization implemented so far
- `CRPCRD/SingletUniqueness.lean` — Computational-basis finite two-qubit result for Proposition 16.5. It proves that the common kernel of all three total Pauli-spin generators (x, y, and z) is exactly the one-dimensional singlet line. It does not prove invariance under the full simultaneous SU(2) action.
- `CRPCRD/BellCHSH.lean` — It proves the exact CHSH value ±2 for four predetermined binary outcomes and the classical bound |S| ≤ 2 for any finite probability mixture of such local assignments. In the coordinate singlet-correlation model, it also proves the 2√2 CHSH bound for unit measurement directions. The bound is attained by an explicit coplanar 45-degree setting. It does not derive the singlet state or Pauli expectation from a two-qubit Hilbert-space model, and it does not formalize the general CHSH operator identity.
- `CRPCRD/FiniteSpectralSectors.lean` — Finite coordinate analogue of Theorem 9.4 and Corollary 9.5. It proves that diagonal-operator eigenvectors are supported only on the matching spectral level set and that a coupling matrix with no cross-sector entries preserves each spectral sector. The continuum spherical-harmonic spectrum is not formalized.
- `CRPCRD/FiniteDirichlet.lean` — Finite weighted-graph analogue of Proposition 9.3. It proves nonnegativity of the directional Dirichlet energy for nonnegative edge weights and its exact equality with the expanded off-diagonal kernel form. The continuum sphere-indexed Laplacian is not formalized.
- `CRPCRD/PhaseContrast.lean` — Exact four-cell double-odd phase contrast from Proposition 14.1. It proves cancellation of preparation-only and loop-only terms, leaving the prepared-flow term plus the residual interaction contrast; either one-sign-independent residual has zero contrast.
- `CRPCRD/FiniteBlockMemory.lean` — A finite discrete-time resolved–unresolved scalar system. It proves an exact decomposition of the resolved state into free propagation of its initial value plus a causal memory accumulator driven by the unresolved trajectory, and shows that the memory term vanishes when the unresolved component is identically zero. This is a discrete finite-dimensional analogue, not the continuous-time operator theorem.
- `CRPCRD/FiniteGeneratorFactorization.lean` — Finite real matrix specialization of Theorem 8.2. Under orthogonal-complex-structure, skew-symmetry, and commutation hypotheses, it proves that Ω = JK is symmetric, K = −JΩ, and Ω is the unique factor. This does not cover unbounded operators, domain invariance, or the full Hilbert-space theorem.
- `CRPCRD/PairExchange.lean` — Coordinate model of the oriented exchange on the real pair plane. It proves orthogonality through preservation of the positive quadratic norm, the square-minus-identity law, determinant-one orientation, and correspondence with multiplication by the imaginary unit. It also proves that every real 2×2 skew-symmetric generator is a unique scalar multiple of the exchange matrix and that the explicit trigonometric exchange flow obeys the one-parameter composition law and preserves the norm. The generator classification is a coordinate result on ℝ², not the general Hilbert-space field-generator factorization.

### Three-dimensional closure and vector algebra

- `CRPCRD/SpatialClosure.lean` — The degree-counting core of Theorem 13.7: a Hodge dual of a 2-form has degree `n - 2`, which is one exactly when `n = 3` for `n ≥ 2`. This is degree arithmetic, not a construction of the Hodge star.
- `CRPCRD/CrossProduct.lean` — Coordinate cross product on `Fin 3 → ℝ`, orthogonality, antisymmetry, bilinearity, Lagrange's norm identity, cyclic and alternating scalar triple-product identities, the general BAC-CAB identity, Cauchy–Schwarz and its exact equality condition derived from Lagrange's identity, the vector triple-product identities corresponding to equations 153–154, and span membership of repeated cross products.
- `CRPCRD/NondegenerateGeneration.lean` — Equivalence between a nonzero coordinate cross product and a nonzero 2×2 coordinate minor; orthogonality and degenerate-input cases.
- `CRPCRD/ThirdDirection.lean` — Under the nonzero-minor condition, the generated cross product is outside the explicit linear-combination set of the two inputs.
- `CRPCRD/LinearIndependence.lean` and `CRPCRD/AbstractIndependence.lean` — Bridge from linear independence of the input pair to a nonzero coordinate minor, then prove that the indexed family `(A, B, A × B)` is linearly independent and its span has finrank three. The combined coordinate-model result corresponds to the algebraic conclusion of Proposition 13.9.
- `CRPCRD/Minimality.lean` — The Hodge-degree consequence used in Proposition 20.2. It does not formalize the primitive-free naturality classification or the full proposition.

These results use the standard coordinate model over `ℝ³`. They do not establish the existence of a physical three-dimensional space, nor do they formalize arbitrary oriented inner-product spaces, exterior algebra, or the Hodge-star construction in full.

### Observation and information loss

- `CRPCRD/ComplementaryZeroReadout.lean` — Finite real two-component model of Proposition 4.8 and Corollary 4.9. It characterizes the pair-sum kernel exactly and proves that equal-readout fibers are translates of the complementary kernel.
- `CRPCRD/ObservationKernel.lean` — In addition to the linear observation-kernel results, it formalizes the set-level predictive-closure criterion: a deterministic reduced evolution on the image of a readout exists exactly when equal present readouts imply equal future readouts. It also proves the two-state prediction-error lower bound: if two states share a readout but have different targets, every deterministic predictor has maximum error at least half their target separation. The same module contains the linear-map versions of Theorem 6.2 and Proposition 6.3: it characterizes invariant kernels by universal future-readout vanishing, proves that a separating evolution breaks invariance, and characterizes each observation fiber as a translate of the kernel. The time index is abstract; positivity of time, continuity, a semigroup law, differential equations, and physical realizations are not formalized.
- `CRPCRD/SingleReadout.lean` — A finite real three-coordinate analogue of the single-scalar-readout obstruction in Proposition 5.1, plus rank-nullity theorems over ℝ and arbitrary division rings: a scalar-valued linear map from a finite-dimensional space of dimension at least two is non-injective. The division-ring version includes complex-linear scalar readouts.
- `CRPCRD/FiniteDiagonalDensity.lean` — A three-level diagonal density-state simplex (three nonnegative populations summing to one). It proves that every real scalar linear detector on this state space is non-injective, by constructing a trace-preserving perturbation orthogonal to the detector coefficients; it also characterizes exactly when the detector is constant (all three coefficients agree). The same result is applied to every complex three-component rank-one intensity detector after restricting it to diagonal states. This is a finite real diagonal-state specialization, not the full arbitrary-dimensional complex density-operator theorem.
- `CRPCRD/FiniteDensityReadout.lean` — Finite real 2×2 density matrices (symmetric, positive semidefinite, trace one). It proves non-injectivity for every real linear combination of the three matrix entries on the trace-one state space, characterizes exactly when such a detector is constant, and treats every normalized real rank-one detector `(u,v)ρ(u,v)ᵀ`. An abstract three-coordinate unit-ball model proves non-injectivity for every real linear scalar detector and every normalized complex two-component rank-one intensity detector written in Bloch coordinates, and proves that the associated three-dimensional Bloch coefficient vector has unit norm. The module also encodes 2×2 complex Hermitian trace-one density states by their real matrix coordinates, using the exact equivalence between the 2×2 determinant criterion and quadratic-form positive semidefiniteness; it also proves two-way conversion with the Bloch ball. It proves non-injectivity for both arbitrary complex rank-one intensity detectors and arbitrary Hermitian 2×2 observables, without a normalization restriction. It also characterizes the only observables with constant expectation on all states: scalar multiples of the identity. The arbitrary-dimensional complex theorem remains outside the current formalization.

### Finite kernels, cocycles, and gauge transport

- `CRPCRD/FinitePureKernel.lean` — Finite real specialization of the factorized pure kernel related to Proposition 4.2. It proves symmetry, quadratic-form factorization and nonnegativity, operator range and kernel characterizations, mixed-pairing symmetry, rank-one composition `Kψ² = ||ψ||² Kψ`, the eigenvector identity for ψ, the exact generated-range span `span{ψ}` for nonzero ψ, and the normalized projection properties: state fixation, idempotence, and residual orthogonality.
- `CRPCRD/Cocycle.lean` — The triple-overlap scalar cocycle identity related to Proposition 4.4, propagation of nonzero local representatives and transition factors, and a counterexample showing why the nonzero representative hypothesis is needed. It does not formalize line bundles, open covers, continuity, or global gluing.
- `CRPCRD/TwoTurnReturn.lean` — A finite two-component complex spinor model for the half-angle action in Sections 3.1–3.4. It proves the half-angle composition law, identity at zero angle, sign reversal after a 2π frame turn, and return after 4π. With a coherent reference spinor, it proves the intensity expansion and shows that the one-turn and zero-turn readouts differ exactly when the real cross term is nonzero. This is the finite algebraic endpoint model only; it does not construct the topological double cover SU(2) → SO(3), a spin structure, or a principal/associated bundle.
- `CRPCRD/GaugeTransport.lean` — Group-valued finite gauge transport. It proves that vertex-wise frame changes preserve the transition cocycle, compose according to pointwise group multiplication, and prove for every finite vertex path that transport is conjugated by the frame changes at its endpoints. For closed paths this gives conjugacy of holonomy at the base vertex; the three-edge result is a special case. Path concatenation is also formalized: the transport of a concatenated path is the second-segment transport multiplied by the first-segment transport. Finally, every conjugacy-invariant observable of closed-path holonomy is gauge-invariant; for an abelian structure group, the holonomy element itself is unchanged. It additionally proves preservation of the inverse-edge law g(j,i) = g(i,j)⁻¹ under gauge transformation and gives the one-edge loop conjugation identity. For arbitrary finite paths satisfying the inverse-edge law, it constructs the reversed vertex sequence and proves that reverse-path transport is the inverse of forward transport; the single-edge and immediate-roundtrip results follow as special cases. This is the algebraic covariance core only; no bundle topology, continuity, or analytic connection is formalized.

## Source convention and scope limitations

In Proposition 4.2, the complex kernel is printed as `Ψ(Ω) Ψ(Ω')`, while the accompanying positivity argument invokes an absolute-square identity. For general complex-valued states, those expressions do not agree without a conjugation or a different convention. The formalization does not silently alter the printed formula. The complex convention check now proves that the printed unconjugated kernel scales by the square of a common phase (and changes sign under phase i), whereas the conjugate-factor kernel is invariant under unit phases. A one-point finite complex example also shows the unconjugated square can equal -1, while the conjugate-factor absolute-square form is nonnegative. The operator and real-kernel results remain restricted to finite real-valued algebra.

The repository does not formalize the full Theorem 24.1 conditional package, the complete naturality classification, global CRD dynamics, continuum kernel and connection theory, the full line-bundle construction, or the global closure result of Proposition 12.2.

## Verification

Lean 4: `v4.19.0`  
Mathlib: `v4.19.0`

A full `lake build` succeeded at an earlier verification checkpoint. The project remains in progress: the subsequent extensions listed above still require a new full local build.

A formal proof establishes only the encoded statement under its formalized assumptions. It does not by itself establish a physical interpretation or empirical validity.

## Detailed source audit

See [SOURCE_AUDIT.md](SOURCE_AUDIT.md) for proposition-by-proposition correspondence and formalization boundaries.
