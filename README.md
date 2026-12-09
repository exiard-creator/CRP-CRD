# CRP-CRD Lean

Lean 4 formalization project for mathematical statements in the
Complementary Relational Principle (CRP) and Complementary Relational
Dynamics (CRD) papers.

## Formalized modules

### `CRPCRD/SpatialClosure.lean` — Theorem 13.7

- The wedge product of two one-forms has degree 2.
- In dimension `n`, its Hodge dual has degree `n - 2`.
- For `n ≥ 2`, this output has degree 1 if and only if `n = 3`.

This is a degree-counting result under the Hodge setup. It does not
derive a metric, orientation, or physical space from CRP/CRD alone.

### `CRPCRD/CrossProduct.lean` — Theorem 13.11

Defines the coordinate cross product on `Fin 3 → ℝ` and proves:

- orthogonality to both inputs;
- both vector triple-product identities (equations (153) and (154));
- membership of the repeated cross products in the span of the inputs.

### `CRPCRD/NondegenerateGeneration.lean` — coordinate parts of Propositions 13.9–13.10

Proves that:
- a nonzero 2x2 coordinate minor gives a nonzero cross product;
- the generated vector is orthogonal to both inputs;
- zero inputs or scalar-multiple pairs give a zero cross product.

**Scope limitation:** the nonzero-minor condition is an explicit
coordinate nondegeneracy condition. Its equivalence to abstract
`LinearIndependent` for the pair, and the full theorem
`finrank (span {A,B,C}) = 3`, are not yet formalized. The file does
not claim those missing steps.

### `CRPCRD/FinitePureKernel.lean` — finite real specialization of Proposition 4.2

For a finite real-valued state, formalizes:
- nonnegativity of the factorized pure-kernel quadratic form;
- the fact that the associated finite operator maps every input into
  the span of the state vector (rank-at-most-one range property).

**Source-convention limitation:** the paper writes the complex kernel as
`Psi(Ω) Psi(Ω')`, but its positivity proof uses an absolute-square
identity. A complex version generally needs a conjugate in one factor.
Rather than silently changing the paper's formula, this module proves
only the finite real-valued specialization. The continuum and complex
Hilbert-space statement remains open for formalization.

### `CRPCRD/Cocycle.lean` — pointwise core of Proposition 4.4

For three nonzero-compatible local representatives over the complex
numbers, proves that consistency around a triple overlap forces
`g_ab * g_bc * g_ca = 1`.

This is the scalar algebraic identity only; it does not construct a
line bundle, an open cover, or continuous transition functions.

### `CRPCRD/Minimality.lean` — Definition 20.1 / Proposition 20.2

Formalizes the degree consequence of the minimal Hodge-only return rule:
- same one-form output type requires `n - 2 = 1`;
- for dimensions at least 2, this forces `n = 3`;
- in dimension 7, the Hodge dual of a 2-form has degree 5, not 1.

This is a conditional exclusion within the minimal Hodge-only rule.
It does not disprove the existence of a 7D vector cross product with
additional exceptional algebraic structure. The paper distinguishes
that broader construction from its minimal class.

## Not yet formalized

The coordinate nonzero-minor condition in Proposition 13.9 has not yet
been connected formally to abstract pairwise linear independence, and
the full three-vector span dimension conclusion remains open.

The papers contain many further results. In particular, the current
repository does not yet formalize the full main conditional theorem
package (Theorem 24.1), the global CRD dynamics, all quantum/decoherence
results, or the omnidirectional kernel and connection theory.

The next modules should be built theorem-by-theorem from the papers,
with assumptions and conditional status retained explicitly.

## Project setup

The project uses Lean 4 v4.19.0 and Mathlib v4.19.0.

With Lean and Lake installed:

```sh
lake update
lake exe cache get
lake build
```

No GitHub Actions workflow is required.

**Verification status:** files have been committed to GitHub, but a
Lean/Lake compiler has not yet been run against this repository.
Consequently, compilation success is not asserted.

Formal proof of a mathematical statement does not by itself establish
its physical interpretation or empirical validity.
