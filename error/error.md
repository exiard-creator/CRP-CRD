✖ [6807/6809] Building CRPCRD.FinitePointerSpectrumBroadcast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePointerSpectrumBroadcast.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePointerSpectrumBroadcast.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePointerSpectrumBroadcast.c --json
warning: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:129:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteControlledPointerMatrix_offBlock_zero':
  [Fintype ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:155:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteEnvironmentRecords_perfectly_distinguishable_of_orthogonal':
  [DecidableEq ε]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq ε] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:418:45: unsolved goals
case a.calc.step
X : Type u_3
inst✝¹ : Fintype X
inst✝ : DecidableEq X
A B : Matrix X X ℂ
hA : A.PosSemidef
hB : B.PosSemidef
C : Matrix X X ℂ
hC : A = Cᴴ * C
D : Matrix X X ℂ
hD : B = Dᴴ * D
E : Matrix (X × X) X ℂ := fun p i => C p.1 i * D p.2 i
hE : (Eᴴ * E).PosSemidef
i j : X
⊢ ∑ y, ∑ x, star (D (x, y).2 i) * star (C (x, y).1 i) * (C (x, y).1 j * D (x, y).2 j) =
    ∑ x, ∑ y, star (D (x, y).2 i) * star (C (x, y).1 i) * (C (x, y).1 j * D (x, y).2 j)
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:474:12: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∏ x ∈ insert r s, ?m.46477 x
case insert
ι : Type u_1
inst✝⁵ : Fintype ι
inst✝⁴ : DecidableEq ι
K : Type u_3
R : Type u_4
inst✝³ : Fintype K
inst✝² : DecidableEq K
inst✝¹ : Fintype R
inst✝ : DecidableEq R
S : FiniteSpectrumBroadcastDensityData K R
L : R → Matrix (K × (R → ι)) (K × (R → ι)) ℂ := finiteSpectrumBroadcastFragmentLiftSum S
r : R
s : Finset R
hrs : r ∉ s
ih : Matrix.PosSemidef fun a b => ∏ x ∈ s, L x a b
⊢ Matrix.PosSemidef fun a b => ∏ x ∈ insert r s, L x a b
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:514:4: tactic 'apply' failed, failed to unify
  ∑ x ∈ ?m.43464, ?m.43465 x = ?m.43465 a.1
with
  (∑ k, finiteSpectrumBroadcastBranchLift (S.record r k).matrix r k) a b = (S.record r a.1).matrix (a.2 r) (b.2 r)
ι : Type u_1
inst✝⁵ : Fintype ι
inst✝⁴ : DecidableEq ι
K : Type u_3
R : Type u_4
inst✝³ : Fintype K
inst✝² : DecidableEq K
inst✝¹ : Fintype R
inst✝ : DecidableEq R
S : FiniteSpectrumBroadcastDensityData K R
hpointer : ((Matrix.diagonal fun k => ↑(S.weight k)).submatrix (fun a => a.1) fun a => a.1).PosSemidef
hfragments : Matrix.PosSemidef fun a b => ∏ r, finiteSpectrumBroadcastFragmentLiftSum S r a b
h :
  (((Matrix.diagonal fun k => ↑(S.weight k)).submatrix (fun a => a.1) fun a => a.1) ⊙ fun a b =>
      ∏ r, finiteSpectrumBroadcastFragmentLiftSum S r a b).PosSemidef
r : R
a b : K × (R → ι)
hab : a.1 = b.1
⊢ (∑ k, finiteSpectrumBroadcastBranchLift (S.record r k).matrix r k) a b = (S.record r a.1).matrix (a.2 r) (b.2 r)
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FinitePointerSpectrumBroadcast
error: build failed