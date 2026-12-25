✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:49:4: 'change' tactic failed, pattern
  ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional 0 = 0
is not definitionally equal to target
  (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.vecMulVec 0 (star 0)) = star 0 ⬝ᵥ 0
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:75:6: simp made no progress
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:124:4: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:130:28: unsolved goals
case a
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
⊢ ↑{x | j = x ∧ i = x}.card = 1 i j
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:151:6: invalid 'calc' step, left-hand side is
  ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional Aᴴ : ℂ
but is expected to be
  (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional) Aᴴ : ℂ
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:159:6: invalid 'calc' step, right-hand side is
  star (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional A) : ℂ
but is expected to be
  star ((∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional) A) : ℂ
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:163:4: 'change' tactic failed, pattern
  0 ≤
    ∑ k,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional (Matrix.vecMulVec ψ (star ψ))
is not definitionally equal to target
  0 ≤ (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.vecMulVec ψ (star ψ))
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:185:74: unsolved goals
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
    (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional)
      (Matrix.stdBasisMatrix j i 1)
warning: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:220:12: 'change dotProduct (star ψ) ψ = Matrix.trace (Matrix.vecMulVec ψ (star ψ))' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed