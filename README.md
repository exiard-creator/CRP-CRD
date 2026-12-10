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

## Formalized results

### Three-dimensional closure and vector algebra

- `CRPCRD/SpatialClosure.lean` — The degree-counting core of Theorem 13.7: a Hodge dual of a 2-form has degree `n - 2`, which is one exactly when `n = 3` for `n ≥ 2`. This is degree arithmetic, not a construction of the Hodge star.
- `CRPCRD/CrossProduct.lean` — Coordinate cross product on `Fin 3 → ℝ`, orthogonality to both inputs, the vector triple-product identities corresponding to equations 153–154, and span membership of repeated cross products.
- `CRPCRD/NondegenerateGeneration.lean` — Equivalence between a nonzero coordinate cross product and a nonzero 2×2 coordinate minor; orthogonality and degenerate-input cases.
- `CRPCRD/ThirdDirection.lean` — Under the nonzero-minor condition, the generated cross product is outside the explicit linear-combination set of the two inputs.
- `CRPCRD/LinearIndependence.lean` and `CRPCRD/AbstractIndependence.lean` — Bridge from linear independence of the input pair to a nonzero coordinate minor, then prove that the indexed family `(A, B, A × B)` is linearly independent and its span has finrank three. The combined coordinate-model result corresponds to the algebraic conclusion of Proposition 13.9.
- `CRPCRD/Minimality.lean` — The Hodge-degree consequence used in Proposition 20.2. It does not formalize the primitive-free naturality classification or the full proposition.

These results use the standard coordinate model over `ℝ³`. They do not establish the existence of a physical three-dimensional space, nor do they formalize arbitrary oriented inner-product spaces, exterior algebra, or the Hodge-star construction in full.

### Observation and information loss

- `CRPCRD/ComplementaryZeroReadout.lean` — Finite real two-component model of Proposition 4.8 and Corollary 4.9: a nonzero complementary pair `(a, -a)` has zero pair-sum readout, so the readout is not injective.
- `CRPCRD/ObservationKernel.lean` — Linear-map versions of the implication in Theorem 6.2 and the invariant-kernel statement in Proposition 6.3. The time index is abstract; positivity of time, continuity, a semigroup law, differential equations, and physical realizations are not formalized.
- `CRPCRD/SingleReadout.lean` — A finite real three-coordinate analogue of the single-scalar-readout obstruction in Proposition 5.1. It proves a nontrivial kernel and non-injectivity, but does not formalize density operators, trace-class operators, complex Hilbert spaces, positivity constraints, or the rank-one detector construction.

### Finite kernels and cocycles

- `CRPCRD/FinitePureKernel.lean` — Finite real specialization of the factorized pure kernel related to Proposition 4.2. It proves symmetry, equality of the factorized quadratic form with its explicit double sum, nonnegativity, the operator-pairing identity, range inclusion in `span{ψ}`, and (for nonzero `ψ`) an exact characterization of the operator kernel by the vanishing scalar pairing. It also gives an explicit scalar-times-state factorization, a formula for pairing the output with its defining state, the mixed-pairing symmetry identity (finite real self-adjointness) and that zero input maps to zero. These additions are awaiting the next local build.
- `CRPCRD/Cocycle.lean` — The triple-overlap scalar cocycle identity related to Proposition 4.4, plus propagation of nonzero local representatives and transition factors from one nonzero representative. It does not formalize line bundles, open covers, continuity, or global gluing.

## Source convention and scope limitations

In Proposition 4.2, the complex kernel is printed as `Ψ(Ω) Ψ(Ω')`, while the accompanying positivity argument invokes an absolute-square identity. For general complex-valued states, those expressions do not agree without a conjugation or a different convention. The formalization does not silently alter the printed formula; the kernel results here are restricted to finite real-valued algebra.

The repository does not formalize the full Theorem 24.1 conditional package, the complete naturality classification, global CRD dynamics, continuum kernel and connection theory, the full line-bundle construction, or the global closure result of Proposition 12.2.

## Verification

Lean 4: `v4.19.0`  
Mathlib: `v4.19.0`

The user reported a successful full `lake build` after the preceding corrections. The finite-kernel kernel-characterization, mixed-pairing symmetry, zero-input, factorization, and state-pairing lemmas were added after that successful build and await the next local build.

A formal proof establishes only the encoded statement under its formalized assumptions. It does not by itself establish a physical interpretation or empirical validity.

## Detailed source audit

See [SOURCE_AUDIT.md](SOURCE_AUDIT.md) for proposition-by-proposition correspondence and formalization boundaries.
