✖ [6804/6809] Building CRPCRD.FiniteHermitianReadoutComplexification
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianReadoutComplexification.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHermitianReadoutComplexification.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHermitianReadoutComplexification.c --json
info: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:45:2: Try this: ring_nf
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
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:55:41: unknown constant 'Complex.conj_mul'
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:49:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_isHermitian':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:68:23: unknown constant 'Complex.conj_mul'
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:61:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_isHermitian':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:79:23: unknown constant 'Complex.conj_mul'
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:72:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_adjoint':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:91:23: unknown constant 'Complex.conj_mul'
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:84:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_adjoint':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:101:35: application type mismatch
  Complex.conj_eq_iff_im.mp (Eq.symm hdiag)
argument
  Eq.symm hdiag
has type
  A i i = star (A i i) : Prop
but is expected to have type
  (starRingEnd ℂ) (A i i) = A i i : Prop
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:158:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_add':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:169:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_add':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:180:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_real_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:191:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedSkewHermitianPart_real_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:213:4: unknown constant 'Complex.mul_comm'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:213:22: unknown constant 'Complex.mul_left_comm'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:213:45: unknown constant 'Complex.mul_assoc'
warning: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:202:0: automatically included section variable(s) unused in theorem 'CRPCRD.finiteComplexifiedHermitianPart_complex_smul':
  [Fintype ι]
  [DecidableEq ι]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype ι] [DecidableEq ι] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:228:4: unknown constant 'Complex.mul_comm'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:228:22: unknown constant 'Complex.mul_left_comm'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:228:45: unknown constant 'Complex.mul_assoc'
info: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:228:68: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:221:62: unsolved goals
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
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:238:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:239:2: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:251:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:252:2: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:262:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:263:2: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:273:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:274:2: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:288:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:289:2: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:308:8: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:309:2: no goals to be solved
info: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:366:2: Try this: ring_nf
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:355:55: unsolved goals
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
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:390:10: unknown constant 'CRPCRD.FiniteHermitianRealTraceMatrix.ext'
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:391:4: no goals to be solved
[x] error: .\.\.\.\CRPCRD\FiniteHermitianReadoutComplexification.lean:374:58: unsolved goals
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
hpack :
  finiteComplexifiedSkewHermitianPart_realTrace Aᴴ =
    finiteHermitianRealTraceSMul (-1) (finiteComplexifiedSkewHermitianPart_realTrace A)
⊢ finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace Aᴴ) =
    finiteHermitianRealLinearReadout R hn (finiteComplexifiedHermitianPart_realTrace A)
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteHermitianReadoutComplexification
error: build failed