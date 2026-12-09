# CRP-CRO Lean

A Lean 4 formalization project for selected mathematical results in the
Complementary Relational Principle (CRP) and Complementary Relational
Oynamics (CRD) papers.

## Source papers

1. **Yoshida, “Complementary Relational Dynamics and Three-Dimensional Closure: From the CRP to Pair Exchange, Phase Flux, and Same-Type Hodge Return” (September 4, 2026).**  
   DOI: [10.5281/zenodo.22313447](https://doi.org/10.5281/zenodo.22313447)

   Develops the CRP/CRD framework and examines conditional mathematical
   connections to pair exchange, complex structure, quantum-compatible
   evolution, measurement, and three-dimensional Hodge closure. The
   spatial result is conditional on the stated geometric and naturality
   assumptions; it is not presented as an unconditional derivation of
   physical space.

2. **Yoshida, “Omnidirectional Complementary Relational Dynamics: Sphere-Indexed Kernels, Gauge Transport, Memory, and Two-Turn Return” (September 21, 2026).**  
   DOI: Not listed in the supplied PDF.

   Extends the framework to direction-indexed states and relational
   kernels, including gauge transport, holonomy, angular reduction,
   temporal memory, multiview reconstruction, kernel–connection
   dynamics, and the SU(2) two-turn return.

## Formalized results

### Spatial closure

- `CRPCRD/SpatialClosure.lean` — The degree-counting core of Theorem 13.7: the Hodge dual of a 2-form has degree `n - 2`, which equals one precisely when `n = 3` for `n ≥ 2`.
- `CRPCRD/CrossProduct.lean` — Coordinate cross product on `Fin 3 → ℝ`; orthogonality to both inputs; the two vector triple-product identities (equations 153–154); and span membership of the repeated cross products.
- `CRPCRD/NondegenerateGeneration.lean` — Equivalence between nonvanishing of the coordinate cross product and the existence of a nonzero 2×2 coordinate minor; orthogonality; and vanishing for zero or scalar-multiple inputs.
- `CRPCRD/ThirdDirection.lean` — Under the nonzero-minor condition, proves that the generated cross product is not a linear combination of the two inputs. This formalizes the orthogonality argument in Proposition 13.9.
- `CRPCRD/LinearIndependence.lean` — Proves the coefficient criterion for independence of the input pair from a nonzero coordinate minor, then proves that the three-vector family `(A, B, A × B)` satisfies the three-coefficient independence criterion.

The local coefficient criteria are now connected to Mathlib's
`LinearIndependent` for the indexed family `(A, B, A × B)`. The
corresponding theorem `finrank_span_tripleFamily3_of_nonzero_coordinate_minor`
proves that the span of this indexed family has dimension three. The
remaining gap is the bridge from the paper's abstract assumption that
`A` and `B` are linearly independent to the explicit nonzero-coordinate-
minor hypothesis used by the current coordinate proofs. The indexed
family formulation is used rather than a separately enumerated set.

### Other results

- `CRPCRD/Minimality.lean` — The Hodge-degree consequence used in Proposition 20.2. It does not formalize the primitive-free naturality classification in Theorems 13.1 and 13.4, or the full Proposition 20.2.
- `CRPCRD/FinitePureKernel.lean` — Partial finite real-valued algebra related to Proposition 4.2: nonnegativity of a square-form scalar pairing and range-in-span of a defined finite operator.
- `CRPCRD/Cocycle.lean` — A scalar consequence related to Proposition 4.4, derived from representative equations and a nonzero local value.

## Known source and formalization limitations

The complex kernel in Proposition 4.2 is printed as
`Ψ(Ω) Ψ(Ω')`, while the accompanying positivity argument invokes an
absolute-square identity. For general complex-valued states, the
printed expression and that identity do not agree without an
additional conjugation or a different convention. The formalization
does not silently alter the source formula; the current result is
restricted to finite real-valued algebra.

The current repository does not formalize the full Theorem 24.1
conditional package, the complete naturality classification, global
CRD dynamics, the continuum kernel and connection theory, or the full
line-bundle construction in Proposition 4.4.

## Verification status

Lean 4 version: `v4.19.0`  
Mathlib version: `v4.19.0`

The repository source has not yet been verified by a complete
Lean/Lake build. No compilation success is claimed.

A formal proof establishes the encoded mathematical statement under
its formalized assumptions; it does not by itself establish a physical
interpretation or empirical validity.

## Detailed source audit

See [SOURCE_AUDIT.md](SOURCE_AUDIT.md) for the proposition-by-proposition
comparison and the current formalization boundaries.
