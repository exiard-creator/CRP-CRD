✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:48:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteDensityDomainAffineReadoutFamily_sumFunctional_pure':
  [DecidableEq κ]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq κ] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:151:2: unsolved goals
case neg
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
hij : ¬i = j
hset : {x | j = x ∧ i = x} = ∅
⊢ {x | j = x ∧ i = x} = ∅
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:193:4: 'change 0 ≤ finiteDensityDomainAffineReadoutFamily_sumFunctional R hn (Matrix.vecMulVec ψ (star ψ))' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:218:2: 'change' tactic failed, pattern
  ∑ k,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional
        (Matrix.stdBasisMatrix j i 1) =
    (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.stdBasisMatrix j i 1)
is not definitionally equal to target
  (∑ k, finiteAffineReadoutEffect (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn)) i j =
    finiteAffineReadoutEffect (finiteDensityDomainAffineReadoutFamily_sumReadout R hn hprob) i j
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed