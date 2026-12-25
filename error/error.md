✖ [6806/6809] Building CRPCRD.FiniteDensityAffineReadoutEffect
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutEffect.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutEffect.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutEffect.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:41:2: 'congr 1' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:207:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  Q
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
Q : FiniteAffineQuantumReadout ι := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R
E : Matrix ι ι ℂ := finiteAffineReadoutEffect Q
ρ : FiniteGeneralDensityState ι
hnNat : 0 < Fintype.card ι
hn : 0 < ↑(Fintype.card ι)
hQ : Q = finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout_positiveDim R hn
⊢ ↑(R.value ρ) =
    (ρ.matrix * finiteAffineReadoutEffect (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R)).trace
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutEffect
error: build failed