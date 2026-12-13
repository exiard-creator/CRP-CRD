# Leanビルド診断ログと修正状況

## 現在の作業状態（2026-12-13）

このファイル後半の診断ログは、今回のソース修正を反映する前のローカルビルド結果です。以下の変更を main に反映しましたが、変更後のLean 4.19.0 / mathlib v4.19.0での再ビルドはまだ確認できていません。したがって、以下は「修正反映済み・ビルド未確認」であり、解消済みとは判定していません。

- `FiniteComplexPureKernel`: 複素数ノルム二乗の有限和をまとめる証明の余分な tactic を除去。
- `SingletCorrelation`: Pauli作用素の二乗で虚数単位の二乗を明示的に簡約。
- `FiniteAlternatingPairFactorization4`: 交代双線形写像の因数分解・一意性証明の簡約を調整。
- `FiniteAlternatingPairFactorizationGeneral`: 双線形写像の基底展開を、係数ベクトル自体を書き換えない証明に変更。
- `GaugeTransport`: 閉路ホロノミーの共役変換における積の結合順序を修正。
- `AbstractBranchWeightEquation`: 未解決識別子となっていた冗長な `NeBot` 宣言を除去。
- `FiniteDensityReadout`: Bloch座標とHermitian行列の往復証明を実数恒等式として整理。

`FiniteCHSHOperator` は、非可換積を結合順序で正規化してから involution 条件で整理するよう証明を再構成しました。この変更もビルド未確認です。次回ビルドログで残存状況を再確認し、未解決箇所を継続修正します。

GitHub Actionsは使用していません。

---

⚠ [6665/6767] Replayed CRPCRD.FiniteTransverseShearEvolution
warning: .\.\.\.\CRPCRD\FiniteTransverseShearEvolution.lean:57:5: unused variable `hzero`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6666/6767] Replayed CRPCRD.FiniteTransverseShearCreation
warning: .\.\.\.\CRPCRD\FiniteTransverseShearCreation.lean:47:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteTransverseShearCreation.lean:48:24: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6669/6767] Replayed CRPCRD.FiniteNodalCreation
warning: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:192:37: unused variable `z`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6670/6767] Replayed CRPCRD.FiniteStereoDisparity
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:45:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:67:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6671/6767] Replayed CRPCRD.FiniteTwoPathInterference
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:238:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6672/6767] Replayed CRPCRD.FiniteShearCreationExample
warning: .\.\.\.\CRPCRD\FiniteShearCreationExample.lean:48:49: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteShearCreationExample.lean:49:47: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6675/6767] Replayed CRPCRD.SingletUniqueness
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6676/6767] Replayed CRPCRD.FinitePureKernel
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:362:3: `Complex.abs` has been deprecated: use the norm instead
⚠ [6677/6767] Replayed CRPCRD.FiniteDecoherence
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:73:13: unused variable `hε`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6678/6767] Replayed CRPCRD.FiniteBroadcastRecords
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:94:15: unused variable `r`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6679/6767] Replayed CRPCRD.FiniteFisherInformation
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:90:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6681/6767] Replayed CRPCRD.FiniteRepeatableRecords
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
⚠ [6685/6767] Replayed CRPCRD.FiniteComplexPositiveKernel
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:215:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:215:6: 'ring_nf' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:235:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:235:6: 'ring_nf' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6689/6767] Replayed CRPCRD.FiniteBranchWeight
warning: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:134:37: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6691/6767] Replayed CRPCRD.FinitePullbackConnection
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6695/6767] Replayed CRPCRD.FiniteBlockMemory
warning: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:56:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6696/6767] Replayed CRPCRD.FiniteReturnEnergyLedger
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:79:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:80:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6698/6767] Replayed CRPCRD.FiniteNonlinearMemory
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:194:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:5: unused variable `hδ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:18: unused variable `hD₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:364:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
ℹ [6701/6767] Replayed CRPCRD.FiniteSpectralSectors
info: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:199:6: Try this: ring_nf
⚠ [6705/6767] Replayed CRPCRD.Finite3DRotationCovariance
warning: .\.\.\.\CRPCRD\Finite3DRotationCovariance.lean:44:44: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\Finite3DRotationCovariance.lean:44:44: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6712/6767] Replayed CRPCRD.FiniteFourDimensionalBivectorNoReturn
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:195:28: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:195:28: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:202:28: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:202:28: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:209:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:209:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:216:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:216:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:223:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:223:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:230:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:230:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:237:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:237:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:244:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:244:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:251:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:251:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:258:56: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:258:56: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:265:28: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:265:28: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:272:28: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFourDimensionalBivectorNoReturn.lean:272:28: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6714/6767] Replayed CRPCRD.FiniteFactorialPhaseContrast
warning: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:29:5: unused variable `k₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:207:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:214:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:222:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:230:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:249:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:277:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:286:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:295:2: Try this: ring_nf
⚠ [6715/6767] Replayed CRPCRD.FiniteGeneralDimensionalBivectorNoReturn
warning: .\.\.\.\CRPCRD\FiniteGeneralDimensionalBivectorNoReturn.lean:92:19: unused variable `hki`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteGeneralDimensionalBivectorNoReturn.lean:92:33: unused variable `hkj`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6718/6767] Replayed CRPCRD.FiniteObservationFiberClosure
warning: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:96:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6721/6767] Replayed CRPCRD.GeneralSymmetricImplicitConnection
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:424:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:429:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:552:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:601:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:711:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:804:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:875:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:882:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:961:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:968:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:1097:16: unused variable `hκ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6724/6767] Replayed CRPCRD.GeneralGroupTransportPullback
warning: .\.\.\.\CRPCRD\GeneralGroupTransportPullback.lean:41:0: automatically included section variable(s) unused in theorem 'CRPCRD.Omnidirectional.groupPullbackEdgeTransport_comp':
  [Group G]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Group G] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
⚠ [6726/6767] Replayed CRPCRD.FiniteNodalDegreeBalance
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:35:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:35:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:44:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:44:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:78:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6733/6767] Replayed CRPCRD.FinitePairwiseCocycleCounterexample
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:64:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6737/6767] Replayed CRPCRD.AbstractIndependence
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:81:45: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:103:45: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:125:45: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:81:45: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:103:45: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\AbstractIndependence.lean:125:45: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6738/6767] Building CRPCRD.FiniteComplexPureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPureKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:193:14: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:176:30: unsolved goals
case calc.step
N : ℕ
ψ f : Fin N → ℂ
⊢ (∑ j, ↑(Complex.normSq (ψ j))) * ∑ k, ψ k * f k = ↑(∑ j, Complex.normSq (ψ j)) * ∑ j, ψ j * f j
error: Lean exited with code 1
⚠ [6741/6767] Replayed CRPCRD.FiniteReferenceRoutedKernel
warning: .\.\.\.\CRPCRD\FiniteReferenceRoutedKernel.lean:221:15: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6742/6767] Replayed CRPCRD.FiniteComplexDirichlet
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6744/6767] Replayed CRPCRD.FiniteRotationCommutant
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:165:38: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:168:38: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:165:38: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:168:38: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:177:41: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:177:41: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:186:41: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:186:41: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:195:41: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteRotationCommutant.lean:195:41: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6745/6767] Replayed CRPCRD.FiniteThreeDimensionalBivectorClassification
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:33:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:43:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6749/6767] Building CRPCRD.SingletCorrelation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\SingletCorrelation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.olean -i .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.ilean -c .\.\.lake\build\ir\CRPCRD\SingletCorrelation.c --json
error: .\.\.\.\CRPCRD\SingletCorrelation.lean:40:39: unsolved goals
case mk.fst
a : Vec3
u v : ℂ
⊢ ↑(a 2) ^ 2 * u + (u * ↑(a 0) ^ 2 - u * Complex.I ^ 2 * ↑(a 1) ^ 2) = ↑(a 2) ^ 2 * u + u * ↑(a 0) ^ 2 + u * ↑(a 1) ^ 2

case mk.snd
a : Vec3
u v : ℂ
⊢ ↑(a 0) ^ 2 * v - Complex.I ^ 2 * ↑(a 1) ^ 2 * v + ↑(a 2) ^ 2 * v = ↑(a 0) ^ 2 * v + ↑(a 1) ^ 2 * v + ↑(a 2) ^ 2 * v
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:11: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:2: 'norm_num' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6753/6767] Building CRPCRD.FiniteAlternatingPairFactorization4
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorization4.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:98:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:108:36: unsolved goals
case h
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W
L : Bivector4 →ₗ[ℝ] W
hL : ∀ (u v : Vec4), L (wedge4 u v) = (R u) v
b : Bivector4
h01 : L bivector4_01 = (R basis4_0) basis4_1
h02 : L bivector4_02 = (R basis4_0) basis4_2
h03 : L bivector4_03 = (R basis4_0) basis4_3
h12 : L bivector4_12 = (R basis4_1) basis4_2
h13 : L bivector4_13 = (R basis4_1) basis4_3
h23 : L bivector4_23 = (R basis4_2) basis4_3
⊢ b 0 • (R basis4_0) basis4_1 + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 +
          b 3 • (R basis4_1) basis4_2 +
        b 4 • (R basis4_1) basis4_3 +
      b 5 • (R basis4_2) basis4_3 =
    b 0 • bivector4_01 0 • (R basis4_0) basis4_1 + b 0 • bivector4_01 1 • (R basis4_0) basis4_2 +
                      b 0 • bivector4_01 2 • (R basis4_0) basis4_3 +
                    b 0 • bivector4_01 3 • (R basis4_1) basis4_2 +
                  b 0 • bivector4_01 4 • (R basis4_1) basis4_3 +
                b 0 • bivector4_01 5 • (R basis4_2) basis4_3 +
              (b 1 • bivector4_02 0 • (R basis4_0) basis4_1 + b 1 • bivector4_02 1 • (R basis4_0) basis4_2 +
                      b 1 • bivector4_02 2 • (R basis4_0) basis4_3 +
                    b 1 • bivector4_02 3 • (R basis4_1) basis4_2 +
                  b 1 • bivector4_02 4 • (R basis4_1) basis4_3 +
                b 1 • bivector4_02 5 • (R basis4_2) basis4_3) +
            (b 2 • bivector4_03 0 • (R basis4_0) basis4_1 + b 2 • bivector4_03 1 • (R basis4_0) basis4_2 +
                    b 2 • bivector4_03 2 • (R basis4_0) basis4_3 +
                  b 2 • bivector4_03 3 • (R basis4_1) basis4_2 +
                b 2 • bivector4_03 4 • (R basis4_1) basis4_3 +
              b 2 • bivector4_03 5 • (R basis4_2) basis4_3) +
          (b 3 • bivector4_12 0 • (R basis4_0) basis4_1 + b 3 • bivector4_12 1 • (R basis4_0) basis4_2 +
                  b 3 • bivector4_12 2 • (R basis4_0) basis4_3 +
                b 3 • bivector4_12 3 • (R basis4_1) basis4_2 +
              b 3 • bivector4_12 4 • (R basis4_1) basis4_3 +
            b 3 • bivector4_12 5 • (R basis4_2) basis4_3) +
        (b 4 • bivector4_13 0 • (R basis4_0) basis4_1 + b 4 • bivector4_13 1 • (R basis4_0) basis4_2 +
                b 4 • bivector4_13 2 • (R basis4_0) basis4_3 +
              b 4 • bivector4_13 3 • (R basis4_1) basis4_2 +
            b 4 • bivector4_13 4 • (R basis4_1) basis4_3 +
          b 4 • bivector4_13 5 • (R basis4_2) basis4_3) +
      (b 5 • bivector4_23 0 • (R basis4_0) basis4_1 + b 5 • bivector4_23 1 • (R basis4_0) basis4_2 +
              b 5 • bivector4_23 2 • (R basis4_0) basis4_3 +
            b 5 • bivector4_23 3 • (R basis4_1) basis4_2 +
          b 5 • bivector4_23 4 • (R basis4_1) basis4_3 +
        b 5 • bivector4_23 5 • (R basis4_2) basis4_3)
error: Lean exited with code 1
✖ [6754/6767] Building CRPCRD.FiniteCHSHOperator
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCHSHOperator.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCHSHOperator.c --json
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:48:46: unsolved goals
R : Type u_1
inst✝ : Ring R
A₀ A₁ B₀ B₁ : R
hA₀ : A₀ * A₀ = 1
hA₁ : A₁ * A₁ = 1
hB₀ : B₀ * B₀ = 1
hB₁ : B₁ * B₁ = 1
hA₀B₀ : A₀ * B₀ = B₀ * A₀
hA₀B₁ : A₀ * B₁ = B₁ * A₀
hA₁B₀ : A₁ * B₀ = B₀ * A₁
hA₁B₁ : A₁ * B₁ = B₁ * A₁
⊢ A₀ * (B₀ * (A₀ * B₀)) +
      (A₀ * (B₁ * (A₀ * B₀)) +
        (A₁ * (B₀ * (A₀ * B₀)) +
          (-1 • (A₁ * (B₁ * (A₀ * B₀))) +
            (A₀ * (B₀ * (A₀ * B₁)) +
              (A₀ * (B₁ * (A₀ * B₁)) +
                (A₁ * (B₀ * (A₀ * B₁)) +
                  (-1 • (A₁ * (B₁ * (A₀ * B₁))) +
                    (A₀ * (B₀ * (A₁ * B₀)) +
                      (A₀ * (B₁ * (A₁ * B₀)) +
                        (A₁ * (B₀ * (A₁ * B₀)) +
                          (-1 • (A₁ * (B₁ * (A₁ * B₀))) +
                            (-1 • (A₀ * (B₀ * (A₁ * B₁))) +
                              (-1 • (A₀ * (B₁ * (A₁ * B₁))) +
                                (-1 • (A₁ * (B₀ * (A₁ * B₁))) + A₁ * (B₁ * (A₁ * B₁)))))))))))))))) =
    4 • 1 +
      (-1 • (A₀ * (A₁ * (B₀ * B₁))) + (A₁ * (A₀ * (B₀ * B₁)) + (A₀ * (A₁ * (B₁ * B₀)) + -1 • (A₁ * (A₀ * (B₁ * B₀))))))
error: Lean exited with code 1
✖ [6755/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:98:4: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:135:4: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:148:2: tactic 'rfl' failed, the left-hand side
  ∑ i,
    ∑ j,
      ((∑ i, u i • pairCoordinateBasisN i) i * (∑ i, v i • pairCoordinateBasisN i) j) •
        (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
is not definitionally equal to the right-hand side
  ∑ x, v x • (∑ x, u x • R (pairCoordinateBasisN x)) (pairCoordinateBasisN x)
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
u v : PairVecN n
⊢ ∑ i,
      ∑ j,
        ((∑ i, u i • pairCoordinateBasisN i) i * (∑ i, v i • pairCoordinateBasisN i) j) •
          (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j) =
    ∑ x, v x • (∑ x, u x • R (pairCoordinateBasisN x)) (pairCoordinateBasisN x)
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:193:5: unused variable `hzero`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
✖ [6756/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:310:4: invalid 'calc' step, left-hand side is
  h start * ((pathTransport g start vertices).1 * (h start)⁻¹) : G
but is expected to be
  h start * (pathTransport g start vertices).1 * (h start)⁻¹ : G
error: Lean exited with code 1
✖ [6757/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:310:10: unknown identifier 'NeBot'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:311:8: failed to synthesize
  atTop.NeBot

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Lean exited with code 1
✖ [6761/6767] Building CRPCRD.FiniteDensityReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityReadout.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: 'first
| ring
| trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: 'first
| ring
| trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: 'first
| ring
| trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: 'first
| ring
| trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: 'first
| ring
|
  trivial <;>
    first
    | ring
    | trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: 'first
| ring
|
  trivial <;>
    first
    | ring
    | trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: 'first
| ring
|
  trivial <;>
    first
    | ring
    | trivial' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:795:64: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:854:19: unsolved goals
case mk
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ 2 * (x / 2) = x ∧ 2 * (y / 2) = y ∧ (1 + z) / 2 - (1 - z) / 2 = z
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteComplexPureKernel
- CRPCRD.SingletCorrelation
- CRPCRD.FiniteAlternatingPairFactorization4
- CRPCRD.FiniteCHSHOperator
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.GaugeTransport
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteDensityReadout
error: build failed