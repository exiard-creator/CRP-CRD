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
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:214:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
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
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:241:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
A B : Matrix ι ι ℂ
⊢ (finiteComplexifiedHermitianPart (A + B)).trace.re =
    (finiteHermitianRealTraceAdd
        { matrix := finiteComplexifiedHermitianPart A, hermitian := ⋯,
          traceReal := (finiteComplexifiedHermitianPart A).trace.re, trace_eq := ⋯ }
        { matrix := finiteComplexifiedHermitianPart B, hermitian := ⋯,
          traceReal := (finiteComplexifiedHermitianPart B).trace.re, trace_eq := ⋯ }).traceReal
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:254:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
A B : Matrix ι ι ℂ
⊢ (finiteComplexifiedSkewHermitianPart (A + B)).trace.re =
    (finiteHermitianRealTraceAdd
        { matrix := finiteComplexifiedSkewHermitianPart A, hermitian := ⋯,
          traceReal := (finiteComplexifiedSkewHermitianPart A).trace.re, trace_eq := ⋯ }
        { matrix := finiteComplexifiedSkewHermitianPart B, hermitian := ⋯,
          traceReal := (finiteComplexifiedSkewHermitianPart B).trace.re, trace_eq := ⋯ }).traceReal
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:265:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
r : ℝ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedHermitianPart (r • A)).trace.re =
    (finiteHermitianRealTraceSMul r
        { matrix := finiteComplexifiedHermitianPart A, hermitian := ⋯,
          traceReal := (finiteComplexifiedHermitianPart A).trace.re, trace_eq := ⋯ }).traceReal
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:276:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
r : ℝ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedSkewHermitianPart (r • A)).trace.re =
    (finiteHermitianRealTraceSMul r
        { matrix := finiteComplexifiedSkewHermitianPart A, hermitian := ⋯,
          traceReal := (finiteComplexifiedSkewHermitianPart A).trace.re, trace_eq := ⋯ }).traceReal
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:290:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  finiteComplexifiedHermitianPart (?z • ?A)
case matrix
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
z : ℂ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedHermitianPart_realTrace (z • A)).matrix =
    (finiteHermitianRealTraceAdd (finiteHermitianRealTraceSMul z.re (finiteComplexifiedHermitianPart_realTrace A))
        (finiteHermitianRealTraceSMul (-z.im) (finiteComplexifiedSkewHermitianPart_realTrace A))).matrix
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:293:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
z : ℂ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedHermitianPart (z • A)).trace.re =
    z.re * (finiteComplexifiedHermitianPart A).trace.re + -(z.im * (finiteComplexifiedSkewHermitianPart A).trace.re)
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:310:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  finiteComplexifiedSkewHermitianPart (?z • ?A)
case matrix
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
z : ℂ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedSkewHermitianPart_realTrace (z • A)).matrix =
    (finiteHermitianRealTraceAdd (finiteHermitianRealTraceSMul z.im (finiteComplexifiedHermitianPart_realTrace A))
        (finiteHermitianRealTraceSMul z.re (finiteComplexifiedSkewHermitianPart_realTrace A))).matrix
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:312:2: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
z : ℂ
A : Matrix ι ι ℂ
⊢ (finiteComplexifiedSkewHermitianPart (z • A)).trace.re =
    z.im * (finiteComplexifiedHermitianPart A).trace.re + z.re * (finiteComplexifiedSkewHermitianPart A).trace.re
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:356:55: unsolved goals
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
    ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)) * z +
      ↑(finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)) * Complex.I * z
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:399:4: unsolved goals
case matrix
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
A : Matrix ι ι ℂ
hneg :
  finiteHermitianRealLinearReadout R hn
      (finiteHermitianRealTraceSMul (-1) (finiteComplexifiedSkewHermitianPart_realTrace A)) =
    -finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)
hpackHermitian : finiteComplexifiedHermitianPart_realTrace Aᴴ = finiteComplexifiedHermitianPart_realTrace A
⊢ (finiteComplexifiedSkewHermitianPart_realTrace Aᴴ).matrix = -(finiteComplexifiedSkewHermitianPart_realTrace A).matrix
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:401:4: unsolved goals
case traceReal
ι : Type u_1
inst✝¹ : Fintype ι
inst✝ : DecidableEq ι
R : FiniteDensityDomainAffineReadout ι
hn : 0 < ↑(Fintype.card ι)
A : Matrix ι ι ℂ
hneg :
  finiteHermitianRealLinearReadout R hn
      (finiteHermitianRealTraceSMul (-1) (finiteComplexifiedSkewHermitianPart_realTrace A)) =
    -finiteHermitianRealLinearReadout R hn (finiteComplexifiedSkewHermitianPart_realTrace A)
hpackHermitian : finiteComplexifiedHermitianPart_realTrace Aᴴ = finiteComplexifiedHermitianPart_realTrace A
⊢ (finiteComplexifiedSkewHermitianPart Aᴴ).trace.re = -(finiteComplexifiedSkewHermitianPart A).trace.re
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteHermitianReadoutComplexification
error: build failed