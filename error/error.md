✖ [6807/6809] Building CRPCRD.FiniteDensityAffineReadoutPOVM
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityAffineReadoutPOVM.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityAffineReadoutPOVM.c --json
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:39:17: unsolved goals
ι : Type u_1
inst✝³ : Fintype ι
inst✝² : DecidableEq ι
κ : Type u_2
inst✝¹ : Fintype κ
inst✝ : DecidableEq κ
R : κ → FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
c : ℂ
A : Matrix ι ι ℂ
⊢ c * ∑ i, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R i) hn).functional A =
    (RingHom.id ℂ) c * ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional A
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:57:2: unsolved goals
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
⊢ ∑ x, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R x) hn).functional (Matrix.of fun x y => 0) = 0
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:86:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ i ∈ ?s, ?a * ?f i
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
      { toFun := fun A => ∑ k, (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional A,
          map_add' := ⋯, map_smul' := ⋯ }
        (finitePureVector_rankOneDensityState ψ hψ).matrix =
    ↑(finitePureVectorNormSq ψ)
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:139:28: unsolved goals
case pos
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
hij : i = j
⊢ 1 = 1 i j

case neg
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
i j : ι
hij : ¬i = j
⊢ 0 = ↑{x | j = x ∧ i = x}.card
[x] error: .\.\.\.\CRPCRD\FiniteDensityAffineReadoutPOVM.lean:196:2: 'change' tactic failed, pattern
  ∑ k, finiteAffineReadoutEffect (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn) i j =
    ∑ k,
      (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn).functional (Matrix.stdBasisMatrix j i 1)
is not definitionally equal to target
  (∑ k, finiteAffineReadoutEffect (finiteDensityDomainAffineReadout_toFiniteAffineQuantumReadout (R k) hn)) i j =
    finiteAffineReadoutEffect (finiteDensityDomainAffineReadoutFamily_sumReadout R hn hprob) i j
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDensityAffineReadoutPOVM
error: build failed