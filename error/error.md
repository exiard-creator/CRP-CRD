✖ [6803/6809] Building CRPCRD.FiniteHermitianRealLinearReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianRealLinearReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianRealLinearReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHermitianRealLinearReadout.c --json
warning: .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean:102:5: unused variable `R`
note: this linter can be disabled with `set_option linter.unusedVariables false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean:175:4: type mismatch, term
  hM
after simplification has type
  finiteDensityAffineExtendedReadout R hn ⟨(1 / 2) • ↑A + (1 / 2) • ↑B, ⋯⟩ =
    1 / 2 * finiteDensityAffineExtendedReadout R hn A + 1 / 2 * finiteDensityAffineExtendedReadout R hn B : Prop
but is expected to have type
  finiteDensityAffineExtendedReadout R hn ⟨↑(1 / 2) • ↑A + ↑(1 / 2) • ↑B, ⋯⟩ =
    1 / 2 * finiteDensityAffineExtendedReadout R hn A + 1 / 2 * finiteDensityAffineExtendedReadout R hn B : Prop
[x] error: .\.\.\.\CRPCRD\FiniteHermitianRealLinearReadout.lean:213:4: type mismatch
  hDA
has type
  finiteDensityAffineExtendedReadout R hn D =
    2 * (1 / 2 * finiteDensityAffineExtendedReadout R hn A + 1 / 2 * finiteDensityAffineExtendedReadout R hn B) +
      -R.value τ : Prop
but is expected to have type
  finiteDensityAffineExtendedReadout R hn D =
    finiteDensityAffineExtendedReadout R hn A + finiteDensityAffineExtendedReadout R hn B - R.value τ : Prop
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteHermitianRealLinearReadout
error: build failed