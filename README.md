# CRP-CRD Lean

Lean 4 formalization project for mathematical statements in the
Complementary Relational Principle (CRP) and Complementary Relational
Dynamics (CRD) papers.

## Formalized so far

### Theorem 13.7: same-type Hodge degree criterion

- The wedge product of two one-forms has degree 2.
- In dimension \\(n\\), its Hodge dual has degree \\(n-2\\).
- For \\(n \\ge 2\\), this output has degree 1 if and only if \\(n=3\\).

This is a conditional statement about form degrees. It does not prove
that physical space must be three-dimensional, nor derive a metric,
orientation, or Hodge star from CRP/CRD alone.

### Proposition 13.9 and Theorem 13.11: coordinate cross-product identities

The file `CRPCRD/CrossProduct.lean` defines vectors as coordinate
functions `Fin 3 → ℝ` and defines the usual cross product explicitly.
It proves:
- orthogonality of the cross product to each input;
- both vector triple-product identities (equations (153) and (154));
- membership of the two repeated cross products in the linear span
  of the original two vectors.

The nonzero conclusion under linear independence and the resulting
three-dimensional span statement in the full Proposition 13.9 are not
yet formalized.

### Definition 20.1 / Proposition 20.2: minimal Hodge-only return

The file `CRPCRD/Minimality.lean` formalizes the degree consequence
of the minimal Hodge-only return rule:
- same one-form output type requires degree `n - 2 = 1`;
- for dimensions at least 2, this forces `n = 3`;
- in dimension 7, the Hodge dual of a 2-form has degree 5, not 1.

This is a conditional exclusion within the minimal Hodge-only rule.
It does not disprove the existence of a 7D vector cross product with
additional exceptional algebraic structure. The paper explicitly
distinguishes that broader construction from its minimal class.

## Project setup

The project uses Lean 4 v4.19.0 and Mathlib v4.19.0.

With Lean and Lake installed:

```sh
lake update
lake exe cache get
lake build
```

## Next formalization steps

1. Complete Proposition 13.9: prove the cross product is nonzero when
   the two input vectors are linearly independent, then formalize the
   three-dimensional span conclusion.
2. Formalize selected omnidirectional relation-kernel results, starting
   with finite-dimensional versions where the hypotheses can be stated
   precisely.

Formal proof of a mathematical statement does not by itself establish
its physical interpretation or empirical validity.
