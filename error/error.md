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
info: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:390:9: The '∑ x in s, f x' notation is deprecated: please use '∑ x ∈ s, f x' instead:
∑ k ∈ s, finiteSpectrumBroadcastBranchLift (ι := ι) (S.record r k).matrix k
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:389:6: typeclass instance problem is stuck, it is often due to metavariables
  StarRing (?m.38038 s)
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:418:45: unsolved goals
case a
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
⊢ ∑ x, ∑ x_1, C x_1 j * (D x j * ((starRingEnd ℂ) (C x_1 i) * (starRingEnd ℂ) (D x i))) =
    ∑ x, ∑ x_1, C x j * (D x_1 j * ((starRingEnd ℂ) (C x i) * (starRingEnd ℂ) (D x_1 i)))
info: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:438:36: The '∏ x in s, f x' notation is deprecated: please use '∏ x ∈ s, f x' instead:
∏ r ∈ s, L r a b
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:447:12: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  fun x x => 1
case empty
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
B : Matrix Unit (K × (R → ι)) ℂ := fun x x => 1
hone : (fun x x => 1) = Bᴴ * B
⊢ Matrix.PosSemidef fun a b => ∏ r ∈ ∅, L r a b
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:450:12: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∏ x ∈ insert r s, ?m.45482 x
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
ih : Matrix.PosSemidef fun a b => ∏ r ∈ s, L r a b
⊢ Matrix.PosSemidef fun a b => ∏ r ∈ insert r s, L r a b
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:466:4: mod_cast has type
  0 ≤ S.weight k : Prop
but is expected to have type
  0 k ≤ (fun k => ↑(S.weight k)) k : Prop
[x] error: .\.\.\.\CRPCRD\FinitePointerSpectrumBroadcast.lean:491:4: unsolved goals
case pos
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
a b : K × (R → ι)
hab : a.1 = b.1
⊢ ∏ x, (S.record x b.1).matrix (a.2 x) (b.2 x) =
      ∏ x, (∑ k, finiteSpectrumBroadcastBranchLift (S.record x k).matrix x k) a b ∨
    S.weight b.1 = 0
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FinitePointerSpectrumBroadcast
error: build failed