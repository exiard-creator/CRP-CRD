✖ [6807/6809] Building CRPCRD.FinitePointerSpectrumBroadcast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePointerSpectrumBroadcast.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePointerSpectrumBroadcast.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePointerSpectrumBroadcast.c --json
warning: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:128:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteControlledPointerMatrix_offBlock_zero':
  [Fintype ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:154:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteEnvironmentRecords_perfectly_distinguishable_of_orthogonal':
  [DecidableEq ε]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq ε] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:280:16: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ x, ∏ i, ?f i (x i)
ι : Type u_1
inst✝⁵ : Fintype ι
inst✝⁴ : DecidableEq ι
K : Type u_3
R : Type u_4
inst✝³ : Fintype K
inst✝² : DecidableEq K
inst✝¹ : Fintype R
inst✝ : DecidableEq R
S : FiniteSpectrumBroadcastDensityData K R
k : K
⊢ ∑ x, ∏ r, (S.record r k).matrix (x r) (x r) = ∏ r, ∑ i, (S.record r k).matrix i i
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FinitePointerSpectrumBroadcast
error: build failed