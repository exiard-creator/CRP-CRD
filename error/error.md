✖ [6804/6809] Building CRPCRD.FiniteHermitianReadoutComplexification
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianReadoutComplexification.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianReadoutComplexification.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHermitianReadoutComplexification.c --json
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:40:59: unsolved goals
case a
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
A : Matrix ι ι ℂ
i j : ι
⊢ A i j =
    A i j * (1 / 2) + A i j * Complex.I ^ 2 * (-1 / 2) + (starRingEnd ℂ) (A j i) * (1 / 2) +
      (starRingEnd ℂ) (A j i) * Complex.I ^ 2 * (1 / 2)
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:49:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_isHermitian':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:61:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_isHermitian':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:72:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_adjoint':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:84:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_adjoint':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:96:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteHermitian_diagonal_im_eq_zero':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:159:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_add':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:170:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_add':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:181:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_real_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:192:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_real_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:203:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_complex_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:222:62: unsolved goals
case a
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
z : ℂ
A : Matrix ι ι ℂ
i j : ι
⊢ Complex.I * ↑z.re * A i j * (-1 / 2) + Complex.I * ↑z.re * (starRingEnd ℂ) (A j i) * (1 / 2) +
        Complex.I ^ 2 * ↑z.im * A i j * (-1 / 2) +
      Complex.I ^ 2 * ↑z.im * (starRingEnd ℂ) (A j i) * (-1 / 2) =
    Complex.I * ↑z.re * A i j * (-1 / 2) + Complex.I * ↑z.re * (starRingEnd ℂ) (A j i) * (1 / 2) +
        ↑z.im * A i j * (1 / 2) +
      ↑z.im * (starRingEnd ℂ) (A j i) * (1 / 2)
info: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:369:2: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:351:55: unsolved goals
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
z : ℂ
A : Matrix ι ι ℂ
⊢ ↑z.re * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)) +
        ↑z.re * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)) * Complex.I +
      (↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)) * ↑z.im * Complex.I -
        ↑z.im * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A))) =
    ↑z.re * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)) +
          ↑z.re * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)) *
            Complex.I +
        ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)) * ↑z.im * Complex.I +
      ↑z.im * ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)) * Complex.I ^ 2
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteHermitianReadoutComplexification
error: build failed