✖ [6803/6809] Building CRPCRD.FiniteHermitianRealLinearReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianRealLinearReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianRealLinearReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHermitianRealLinearReadout.c --json
warning: .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean:102:5: unused variable `R`
note: this linter can be disabled with `set_option linter.unusedVariables false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean:170:6: tactic 'rewrite' failed, motive is not type correct:
  fun _a =>
    finiteDensityAffineExtendedReadout R hn ⟨↑(1 / 2) • ↑A + ↑_a • ↑B, ⋯⟩ =
      1 / 2 * finiteDensityAffineExtendedReadout R hn A + _a * finiteDensityAffineExtendedReadout R hn B
Error: application type mismatch
  congrArg (fun x => star (((1 / 2) • ↑A + x • ↑B) j i)) (Complex.ofReal_sub 1 (1 / 2))
argument
  Complex.ofReal_sub 1 (1 / 2)
has type
  ↑(1 - 1 / 2) = ↑1 - ↑(1 / 2) : Prop
but is expected to have type
  ↑_a = ↑1 - ↑(1 / 2) : Prop

Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.

Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and 'Decidable' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well).
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
H K : FiniteHermitianRealTraceMatrix ι
τ : FiniteGeneralDensityState ι := finiteDensityMaximallyMixedState hn
A : FiniteTraceOneHermitianMatrix ι := finiteHermitianRealTraceNormalize hn H
B : FiniteTraceOneHermitianMatrix ι := finiteHermitianRealTraceNormalize hn K
D : FiniteTraceOneHermitianMatrix ι := finiteHermitianRealTraceNormalize hn (finiteHermitianRealTraceAdd H K)
M : FiniteTraceOneHermitianMatrix ι := ⟨↑(1 / 2) • ↑A + ↑(1 / 2) • ↑B, ⋯⟩
hM :
  finiteDensityAffineExtendedReadout R hn ⟨↑(1 / 2) • ↑A + ↑(1 - 1 / 2) • ↑B, ⋯⟩ =
    1 / 2 * finiteDensityAffineExtendedReadout R hn A + (1 - 1 / 2) * finiteDensityAffineExtendedReadout R hn B
⊢ finiteHermitianRealLinearReadout R hn (finiteHermitianRealTraceAdd H K) =
    finiteHermitianRealLinearReadout R hn H + finiteHermitianRealLinearReadout R hn K
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteHermitianRealLinearReadout
error: build failed