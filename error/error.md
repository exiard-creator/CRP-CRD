✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:48:2: unsolved goals
case pos
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hprob : ∀ (ρ : FiniteGeneralDensityState ι), ∑ k, (R k).value ρ = 1
⊢ ∑ c, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R c) hn).functional (Matrix.of fun x y => 0) = 0
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:74:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?a * ∑ i ∈ ?s, ?f i
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hprob : ∀ (ρ : FiniteGeneralDensityState ι), ∑ k, (R k).value ρ = 1
ψ : ι → ℂ
hψ : ¬ψ = 0
ρ : FiniteGeneralDensityState ι := finitePureVector_rankOneDensityState ψ hψ
hscale : Matrix.vecMulVec ψ (star ψ) = ↑(finitePureVectorNormSq ψ) • (finitePureVector_rankOneDensityState ψ hψ).matrix
hsumDensity : ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional ρ.matrix = 1
⊢ ↑(finitePureVectorNormSq ψ) *
      (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional)
        (finitePureVector_rankOneDensityState ψ hψ).matrix =
    ↑(finitePureVectorNormSq ψ)
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:104:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (Matrix.vecMulVec ψ (star ψ)).trace
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
ψ : ι → ℂ
htrace : (Matrix.vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ
⊢ 0 ≤ { toFun := Matrix.trace, map_add' := ⋯, map_smul' := ⋯ } (Matrix.vecMulVec ψ (star ψ))
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:118:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (Matrix.vecMulVec ψ (star ψ)).trace
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
ψ : ι → ℂ
htrace : (Matrix.vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ
⊢ { toFun := Matrix.trace, map_add' := ⋯, map_smul' := ⋯ } (Matrix.vecMulVec ψ (star ψ)) ≤ star ψ ⬝ᵥ ψ
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:124:28: unsolved goals
case a
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
⊢ ∑ x, Matrix.stdBasisMatrix j i 1 x x = 1 i j
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:144:6: invalid 'calc' step, left-hand side is
  ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional Aᴴ : ℂ
but is expected to be
  (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional) Aᴴ : ℂ
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:152:6: invalid 'calc' step, right-hand side is
  star (∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional A) : ℂ
but is expected to be
  star ((∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional) A) : ℂ
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:156:4: tactic 'apply' failed, failed to unify
  0 ≤ ∑ i ∈ ?s, ?f i
with
  0 ≤ (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.vecMulVec ψ (star ψ))
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hprob : ∀ (ρ : FiniteGeneralDensityState ι), ∑ k, (R k).value ρ = 1
ψ : ι → ℂ
⊢ 0 ≤ (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.vecMulVec ψ (star ψ))
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:176:74: unsolved goals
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
    ∑ c,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R c) hn).functional (Matrix.stdBasisMatrix j i 1)
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:205:16: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (finiteDensityDomainAffineReadoutFamily_sumFunctional R hn) (Matrix.vecMulVec ψ (star ψ))
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
hprob : ∀ (ρ : FiniteGeneralDensityState ι), ∑ k, (R k).value ρ = 1
ψ : ι → ℂ
⊢ (finiteDensityDomainAffineReadoutFamily_sumReadout R hn hprob).functional (Matrix.vecMulVec ψ (star ψ)) =
    finiteIdentityTraceAffineQuantumReadout.functional (Matrix.vecMulVec ψ (star ψ))
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed