✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:48:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteDensityDomainAffineReadoutFamily_sumFunctional_pure':
  [DecidableEq κ]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq κ] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:159:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  {x | j = x ∧ i = x}
case neg
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
hij : ¬i = j
hset : {x | j = x ∧ i = x} = ∅
⊢ finiteAffineReadoutEffect finiteIdentityTraceAffineQuantumReadout i j = 1 i j
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:194:4: 'change 0 ≤ finiteDensityDomainAffineReadoutFamily_sumFunctional R hn (Matrix.vecMulVec ψ (star ψ))' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:217:74: unsolved goals
case a
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hprob : ∀ (ρ : FiniteGeneralDensityState ι), ∑ k, (R k).value ρ = 1
i j : ι
⊢ (∑ k, finiteAffineReadoutEffect (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn)) i j =
    { toFun := fun A => ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional A,
        map_add' := ⋯, map_smul' := ⋯ }
      (Matrix.stdBasisMatrix j i 1)
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed