# CRP-CRD Lean

Lean 4 formalization project for the mathematical statements in the
Complementary Relational Principle (CRP) and Complementary Relational
Dynamics (CRD) papers.

## Current scope

The first formalized result is the degree-counting criterion from
Theorem 13.7 of **CRP/CRD Three-Dimensional Closure**:

- the wedge product of two one-forms has degree 2;
- in dimension \(n\), its Hodge dual has degree \(n-2\);
- for \(n \ge 2\), this output has degree 1 if and only if \(n=3\).

This is a conditional mathematical statement about form degrees. It does
not prove that physical space must be three-dimensional, and it does not
derive a metric, orientation, or Hodge star from CRP/CRD alone.

## Project setup

The project uses Lean 4 v4.19.0 and Mathlib v4.19.0.

With Lean and Lake installed:

```sh
lake update
lake exe cache get
lake build
```

## Planned formalization order

1. Three-dimensional Hodge degree criterion (Theorem 13.7).
2. Nondegenerate third-direction generation (Proposition 13.9).
3. Closure under repeated cross products (Theorem 13.11).
4. Minimal primitive-structure condition and the conditional 7D exclusion
   (Definition 20.1 / Proposition 20.2).
5. Omnidirectional relation-kernel results, with assumptions made explicit.

Each result will be formalized only to the extent that its hypotheses and
mathematical objects are represented in Lean. Physical interpretation and
empirical validity are separate questions.
