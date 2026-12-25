✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:48:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteDensityDomainAffineReadoutFamily_sumFunctional_pure':
  [DecidableEq κ]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq κ] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:160:8: tactic 'split_ifs' failed, no if-then-else conditions to split
case h
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
hij : ¬i = j
x : ι
hx : x ∈ Finset.univ
⊢ Matrix.of (fun i' j' => if j = i' ∧ i = j' then 1 else 0) x x = 0
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:195:4: 'change 0 ≤ finiteDensityDomainAffineReadoutFamily_sumFunctional R hn (Matrix.vecMulVec ψ (star ψ))' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed