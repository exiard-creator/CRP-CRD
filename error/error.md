✖ [6804/6810] Building CRPCRD.FiniteOrthogonalVectorPythagoras
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteOrthogonalVectorPythagoras.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteOrthogonalVectorPythagoras.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteOrthogonalVectorPythagoras.c --json
[x] error: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:21:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNormedAddCommGroup', and it does not have executable code
[x] error: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:26:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'CRPCRD.finiteComplexCoordinateInner', and it does not have executable code
[x] error: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:48:16: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?g (∑ x ∈ ?s, ?f x)
ι : Type u_1
inst✝ : Fintype ι
x y : ι → ℂ
hxy : finiteComplexCoordinateInner x y = 0
hxy' : ∑ i, star (x i) * y i = 0
⊢ ∑ i, star (star (x i) * y i) = star (∑ i, star (x i) * y i)
info: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:60:12: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:56:31: unsolved goals
ι : Type u_1
inst✝ : Fintype ι
x y : ι → ℂ
hxy : finiteComplexCoordinateInner x y = 0
hxy' : ∑ i, star (x i) * y i = 0
hyx' : ∑ i, star (y i) * x i = 0
i : ι
hi : i ∈ Finset.univ
⊢ x i * star (x i + y i) + y i * star (x i + y i) =
    x i * star (x i) + x i * star (y i) + y i * star (x i) + y i * star (y i)
[x] error: .\.\.\.\CRPCRD\FiniteOrthogonalVectorPythagoras.lean:96:10: 'change' tactic failed, pattern
  ∑ k, star (v a k) * ∑ i ∈ s, v i k = 0
is not definitionally equal to target
  finiteComplexCoordinateInner (v a) (∑ i ∈ s, v i) = 0
error: Lean exited with code 1
✖ [6805/6810] Building CRPCRD.SingletCorrelation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\SingletCorrelation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.olean -i .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.ilean -c .\.\.lake\build\ir\CRPCRD\SingletCorrelation.c --json
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:44:4: 'norm_num' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:162:11: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:162:2: 'norm_num' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
info: .\.\.\.\CRPCRD\SingletCorrelation.lean:177:4: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\SingletCorrelation.lean:176:2: unsolved goals
case mk.fst
a b : Vec3
u v : ℂ
⊢ ↑(a 2) * ↑(b 2) * u + (↑(a 2) * ↑(b 0) * v - ↑(a 2) * Complex.I * ↑(b 1) * v) + ↑(b 2) * Complex.I * v * ↑(a 1) +
          (-(↑(b 2) * v * ↑(a 0)) - u * ↑(b 0) * Complex.I * ↑(a 1)) +
        u * ↑(b 0) * ↑(a 0) +
      (u * Complex.I * ↑(b 1) * ↑(a 0) - u * Complex.I ^ 2 * ↑(b 1) * ↑(a 1)) =
    ↑(a 2) * ↑(b 2) * u + (-(↑(a 2) * ↑(b 0) * Complex.I ^ 2 * v) - ↑(a 2) * Complex.I * ↑(b 1) * v) +
              ↑(b 2) * Complex.I * v * ↑(a 1) +
            (↑(b 2) * Complex.I ^ 2 * v * ↑(a 0) - u * ↑(b 0) * Complex.I * ↑(a 1)) +
          u * ↑(b 0) * ↑(a 0) +
        u * Complex.I * ↑(b 1) * ↑(a 0) +
      u * ↑(b 1) * ↑(a 1)
info: .\.\.\.\CRPCRD\SingletCorrelation.lean:179:4: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\SingletCorrelation.lean:178:2: unsolved goals
case mk.snd
a b : Vec3
u v : ℂ
⊢ -(↑(a 0) * Complex.I * ↑(b 1) * v) + ↑(a 0) * ↑(b 2) * u + ↑(a 0) * ↑(b 0) * v + Complex.I * ↑(a 1) * ↑(b 2) * u +
          Complex.I * ↑(a 1) * ↑(b 0) * v +
        (-(Complex.I * u * ↑(b 1) * ↑(a 2)) - Complex.I ^ 2 * ↑(a 1) * ↑(b 1) * v) +
      (↑(b 2) * v * ↑(a 2) - u * ↑(b 0) * ↑(a 2)) =
    -(↑(a 0) * Complex.I * ↑(b 1) * v) - ↑(a 0) * Complex.I ^ 2 * ↑(b 2) * u + ↑(a 0) * ↑(b 0) * v +
              Complex.I * ↑(a 1) * ↑(b 2) * u +
            (Complex.I * ↑(a 1) * ↑(b 0) * v - Complex.I * u * ↑(b 1) * ↑(a 2)) +
          Complex.I ^ 2 * u * ↑(b 0) * ↑(a 2) +
        ↑(a 1) * ↑(b 1) * v +
      ↑(b 2) * v * ↑(a 2)
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteOrthogonalVectorPythagoras
- CRPCRD.SingletCorrelation
error: build failed