✖ [6806/6809] Building CRPCRD.FiniteDensityAffineReadoutEffect
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutEffect.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutEffect.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutEffect.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:41:2: 'congr 1' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:53:2: unsolved goals
case pos
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
⊢ 0 ≤ finiteHermitianComplexifiedReadout R hn (Matrix.of fun x y => 0)
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:61:10: unknown constant 'Complex.ofReal_nonneg.mpr'
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:73:2: unsolved goals
case pos
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
⊢ finiteHermitianComplexifiedReadout R hn (Matrix.of fun x y => 0) ≤ 0
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:82:4: mod_cast has type
  s * R.value ρ ≤ s * 1 : Prop
but is expected to have type
  finitePureVectorNormSq ψ * R.value (finitePureVector_rankOneDensityState ψ hψ) ≤ finitePureVectorNormSq ψ : Prop
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:163:2: unsolved goals
case pos
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R S : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hRS : ∀ (ρ : FiniteGeneralDensityState ι), R.value ρ = S.value ρ
Q : FiniteAffineQuantumReadout ι := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn
T : FiniteAffineQuantumReadout ι := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout S hn
⊢ Q.functional (Matrix.of fun x y => 0) = T.functional (Matrix.of fun x y => 0)
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutEffect.lean:178:39: unsolved goals
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R S : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hRS : ∀ (ρ : FiniteGeneralDensityState ι), R.value ρ = S.value ρ
Q : FiniteAffineQuantumReadout ι := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout R hn
T : FiniteAffineQuantumReadout ι := finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout S hn
ψ : ι → ℂ
hψ : ¬ψ = 0
ρ : FiniteGeneralDensityState ι := finitePureVector_rankOneDensityState ψ hψ
s : ℝ := finitePureVectorNormSq ψ
hscale : Matrix.vecMulVec ψ (star ψ) = ↑(finitePureVectorNormSq ψ) • (finitePureVector_rankOneDensityState ψ hψ).matrix
hR : Q.functional ρ.matrix = ↑(R.value ρ)
hS : T.functional ρ.matrix = ↑(S.value ρ)
⊢ ↑(finitePureVectorNormSq ψ) • ↑(R.value ρ) = ↑s * ↑(R.value ρ)
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutEffect
error: build failed