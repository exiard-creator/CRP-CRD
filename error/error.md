# Lean ビルド診断・修正状況

> 状態更新: 2026-12-13（GitHub main のソース修正反映時点）
>
> **重要:** 下記の診断ログは修正前に取得されたローカルビルド結果です。今回のソース変更後に Lean 4.19.0 / mathlib v4.19.0 で再ビルドしていないため、修正箇所を「ビルド確認済み」とは扱いません。ログ中のエラー行は修正前の診断記録として保持しています。

## モジュール別の状態

| モジュール | 現在のソース状態 | 対応内容・残る確認 |
|---|---|---|
| `FiniteCHSHOperator` | ソース修正反映・ビルド未確認 | 非可換積の分配展開を先に行ってから、観測量間の可換性と involution 条件を簡約に適用する構成へ変更。 |
| `SingletCorrelation` | ソース修正反映・ビルド未確認 | Pauli作用素二乗の証明で、簡約後に存在しない `Complex.I_sq` の書き換えを行わない構成へ変更。 |
| `FiniteComplexPureKernel` | ソース修正反映・ビルド未確認 | 共役ノルム二乗の積因子への適用、有限和の重複 tactic、実数総和の複素数への coercion を明示的に修正。 |
| `FiniteAlternatingPairFactorization4` | ソース修正反映・ビルド未確認 | 交代性の書き換えと一意性の座標係数展開を簡約ベースに変更。 |
| `GaugeTransport` | ソース修正反映・ビルド未確認 | 可換群での閉路輸送の共役因子を `ac_rfl` と逆元簡約で整理。 |
| `AbstractBranchWeightEquation` | ソース修正反映・ビルド未確認 | `atTop` の非空性インスタンスを `NeBot (atTop : Filter ℕ)` として指定。 |
| `FiniteAlternatingPairFactorizationGeneral` | ソース修正反映・ビルド未確認 | 双線形写像の二重有限和展開で、不要な添字交換を除き、展開後の同一式を直接照合する構成へ変更。 |
| `FiniteDensityReadout` | ソース修正反映・ビルド未確認 | Bloch球から密度行列への往復証明で、`simp` 後に残る `True ∧ True` を誤って分解しない形へ変更。 |

**ビルド結果の扱い:** このファイル後半の診断ログは、今回の一連のソース修正より前に採取されたものです。したがって、ログに記録されたエラーを現在も再現するとは断定しません。一方、Lean 4.19.0 / mathlib v4.19.0 による修正後の再ビルドも実施できていないため、いずれのモジュールも「ビルド確認済み」ではありません。

### 警告のみ（このログ上ではビルドエラーではない）

以下は警告または情報メッセージであり、上記8件のビルドエラーとは区別する。警告には未使用変数、不要な tactic、到達不能 tactic、非推奨 API などが含まれる。

- `FiniteNodalCreation`
- `FiniteStereoDisparity`
- `FiniteTwoPathInterference`
- `FiniteShearCreationExample`
- `SingletUniqueness`
- `FinitePureKernel`
- `FiniteDecoherence`
- `FiniteBroadcastRecords`
- `FiniteFisherInformation`
- `FiniteRepeatableRecords`
- `FiniteComplexPositiveKernel`
- `FiniteBranchWeight`
- `FinitePullbackConnection`
- `FiniteBlockMemory`
- `FiniteReturnEnergyLedger`
- `FiniteNonlinearMemory`
- `FiniteFourDimensionalBivectorNoReturn`
- `FiniteFactorialPhaseContrast`
- `FiniteGeneralDimensionalBivectorNoReturn`
- `FiniteObservationFiberClosure`
- `GeneralSymmetricImplicitConnection`
- `FiniteNodalDegreeBalance`
- `FinitePairwiseCocycleCounterexample`
- `FiniteTransverseShearEvolution`
- `FiniteTransverseShearCreation`
- `Finite3DRotationCovariance`
- `AbstractIndependence`
- `FiniteReferenceRoutedKernel`
- `FiniteComplexDirichlet`
- `FiniteRotationCommutant`
- `FiniteThreeDimensionalBivectorClassification`
- `GeneralGroupTransportPullback`

## ビルド確認状況

- 修正ソース反映済み: 5モジュール
- 未修正のエラー: 3モジュール
- 今回の修正後にビルド確認済み: 0モジュール
- プロジェクト全体のビルド: 未確認

---

## 修正前のローカルビルド診断ログ

⚠ [6654/6767] Replayed CRPCRD.FiniteNodalCreation
warning: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:192:37: unused variable `z`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6655/6767] Replayed CRPCRD.FiniteStereoDisparity
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:45:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:67:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6656/6767] Replayed CRPCRD.FiniteTwoPathInterference
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:238:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6657/6767] Replayed CRPCRD.FiniteShearCreationExample
warning: .\.\.\.\CRPCRD\FiniteShearCreationExample.lean:48:49: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteShearCreationExample.lean:49:47: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6660/6767] Replayed CRPCRD.SingletUniqueness
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6661/6767] Replayed CRPCRD.FinitePureKernel
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:362:3: `Complex.abs` has been deprecated: use the norm instead
⚠ [6662/6767] Replayed CRPCRD.FiniteDecoherence
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:73:13: unused variable `hε`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6663/6767] Replayed CRPCRD.FiniteBroadcastRecords
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:94:15: unused variable `r`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6664/6767] Replayed CRPCRD.FiniteFisherInformation
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:90:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6666/6767] Replayed CRPCRD.FiniteRepeatableRecords
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
⚠ [6670/6767] Replayed CRPCRD.FiniteComplexPositiveKernel
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:215:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:215:6: 'ring_nf' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:235:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:235:6: 'ring_nf' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6674/6767] Replayed CRPCRD.FiniteBranchWeight
warning: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:134:37: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6676/6767] Replayed CRPCRD.FinitePullbackConnection
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6680/6767] Replayed CRPCRD.FiniteBlockMemory
warning: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:56:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6681/6767] Replayed CRPCRD.FiniteReturnEnergyLedger
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:79:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:80:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6683/6767] Replayed CRPCRD.FiniteNonlinearMemory
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:194:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:5: unused variable `hδ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:18: unused variable `hD₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:364:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
ℹ [6686/6767] Replayed CRPCRD.FiniteSpectralSectors
info: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:199:6: Try this: ring_nf
⚠ [6694/6767] Replayed CRPCRD.FiniteFourDimensionalBivectorNoReturn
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
⚠ [6695/6767] Replayed CRPCRD.FiniteFactorialPhaseContrast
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
⚠ [6696/6767] Replayed CRPCRD.FiniteGeneralDimensionalBivectorNoReturn
warning: .\.\.\.\CRPCRD\FiniteGeneralDimensionalBivectorNoReturn.lean:92:19: unused variable `hki`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteGeneralDimensionalBivectorNoReturn.lean:92:33: unused variable `hkj`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6698/6767] Replayed CRPCRD.FiniteObservationFiberClosure
warning: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:96:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6701/6767] Replayed CRPCRD.GeneralSymmetricImplicitConnection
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
⚠ [6704/6767] Replayed CRPCRD.FiniteNodalDegreeBalance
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
⚠ [6710/6767] Replayed CRPCRD.FinitePairwiseCocycleCounterexample
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:64:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6721/6767] Replayed CRPCRD.FiniteTransverseShearEvolution
warning: .\.\.\.\CRPCRD\FiniteTransverseShearEvolution.lean:57:5: unused variable `hzero`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6722/6767] Replayed CRPCRD.FiniteTransverseShearCreation
warning: .\.\.\.\CRPCRD\FiniteTransverseShearCreation.lean:47:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteTransverseShearCreation.lean:48:24: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6726/6767] Building CRPCRD.FiniteCHSHOperator
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCHSHOperator.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCHSHOperator.c --json
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:50:2: `noncomm_ring` simp lemmas don't apply; try `abel` instead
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
⊢ (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) * (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) =
    4 * 1 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀)
error: Lean exited with code 1
⚠ [6728/6767] Replayed CRPCRD.Finite3DRotationCovariance
warning: .\.\.\.\CRPCRD\Finite3DRotationCovariance.lean:44:44: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\Finite3DRotationCovariance.lean:44:44: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6733/6767] Replayed CRPCRD.AbstractIndependence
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
⚠ [6735/6767] Replayed CRPCRD.FiniteReferenceRoutedKernel
warning: .\.\.\.\CRPCRD\FiniteReferenceRoutedKernel.lean:221:15: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6736/6767] Replayed CRPCRD.FiniteComplexDirichlet
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6739/6767] Replayed CRPCRD.FiniteRotationCommutant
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
⚠ [6740/6767] Replayed CRPCRD.FiniteThreeDimensionalBivectorClassification
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:33:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:43:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6741/6767] Replayed CRPCRD.GeneralGroupTransportPullback
warning: .\.\.\.\CRPCRD\GeneralGroupTransportPullback.lean:41:0: automatically included section variable(s) unused in theorem 'CRPCRD.Omnidirectional.groupPullbackEdgeTransport_comp':
  [Group G]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Group G] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
✖ [6747/6767] Building CRPCRD.SingletCorrelation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\SingletCorrelation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.olean -i .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.ilean -c .\.\.lake\build\ir\CRPCRD\SingletCorrelation.c --json
error: .\.\.\.\CRPCRD\SingletCorrelation.lean:43:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  Complex.I ^ 2
case mk.fst
a : Vec3
u v : ℂ
⊢ ↑(a 2) * (↑(a 2) * u + (↑(a 0) - Complex.I * ↑(a 1)) * v) +
      (↑(a 0) - Complex.I * ↑(a 1)) * ((↑(a 0) + Complex.I * ↑(a 1)) * u - ↑(a 2) * v) =
    (↑(a 0) * ↑(a 0) + ↑(a 1) * ↑(a 1) + ↑(a 2) * ↑(a 2)) * u
error: .\.\.\.\CRPCRD\SingletCorrelation.lean:43:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  Complex.I ^ 2
case mk.snd
a : Vec3
u v : ℂ
⊢ (↑(a 0) + Complex.I * ↑(a 1)) * (↑(a 2) * u + (↑(a 0) - Complex.I * ↑(a 1)) * v) -
      ↑(a 2) * ((↑(a 0) + Complex.I * ↑(a 1)) * u - ↑(a 2) * v) =
    (↑(a 0) * ↑(a 0) + ↑(a 1) * ↑(a 1) + ↑(a 2) * ↑(a 2)) * v
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:11: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:2: 'norm_num' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6751/6767] Building CRPCRD.FiniteComplexPureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPureKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:86:10: type mismatch, term
  Eq.symm Complex.normSq_eq_conj_mul_self
after simplification has type
  (starRingEnd ℂ) ?m.6660 * ?m.6660 = ↑(Complex.normSq ?m.6660) : Prop
but is expected to have type
  (starRingEnd ℂ) θ * θ = ↑(Complex.normSq θ) ∨ ψ i = 0 ∨ ψ j = 0 : Prop
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:192:14: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:175:30: unsolved goals
case calc.step
N : ℕ
ψ f : Fin N → ℂ
⊢ (∑ j, ↑(Complex.normSq (ψ j))) * ∑ k, ψ k * f k = ↑(∑ j, Complex.normSq (ψ j)) * ∑ j, ψ j * f j
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:267:2: type mismatch
  Eq.symm (Complex.ofReal_sum Finset.univ fun i => Complex.normSq (ψ i))
has type
  ∑ i, ↑(Complex.normSq (ψ i)) = ↑(∑ i, Complex.normSq (ψ i)) : Prop
but is expected to have type
  ℂ = ℝ : Prop
error: Lean exited with code 1
✖ [6754/6767] Building CRPCRD.FiniteAlternatingPairFactorization4
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorization4.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:98:6: tactic 'rewrite' failed, motive is not type correct:
  fun _a =>
    {
          toFun := fun b =>
            b 0 • (R ![1, 0, 0, 0]) ![0, 1, 0, 0] + b 1 • (R ![1, 0, 0, 0]) ![0, 0, 1, 0] +
                    b 2 • (R ![1, 0, 0, 0]) ![0, 0, 0, 1] +
                  b 3 • (R ![0, 1, 0, 0]) ![0, 0, 1, 0] +
                b 4 • (R ![0, 1, 0, 0]) ![0, 0, 0, 1] +
              b 5 • (R ![0, 0, 1, 0]) ![0, 0, 0, 1],
          map_add' := ⋯, map_smul' := ⋯ }
        ![(u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1,
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1,
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
            (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
              (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2] =
      v 0 •
              (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
                ![1, 0, 0, 0] +
            v 1 •
              (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
                ![0, 1, 0, 0] +
          v 2 •
            (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
              ![0, 0, 1, 0] +
        v 3 •
          (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1]) ![0, 0, 0, 1]
Error: application type mismatch
  @Eq.ndrec (Bivector4 → W)
    (fun b =>
      b 0 • _a + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 + b 3 • (R basis4_1) basis4_2 +
          b 4 • (R basis4_1) basis4_3 +
        b 5 • (R basis4_2) basis4_3)
    (fun toFun => ∀ (x y : Bivector4), toFun (x + y) = toFun x + toFun y) (alternatingPairFactor4._proof_3 R)
argument
  alternatingPairFactor4._proof_3 R
has type
  ∀ (b c : Bivector4),
    (b + c) 0 • (R basis4_0) basis4_1 + (b + c) 1 • (R basis4_0) basis4_2 + (b + c) 2 • (R basis4_0) basis4_3 +
            (b + c) 3 • (R basis4_1) basis4_2 +
          (b + c) 4 • (R basis4_1) basis4_3 +
        (b + c) 5 • (R basis4_2) basis4_3 =
      b 0 • (R basis4_0) basis4_1 + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 +
              b 3 • (R basis4_1) basis4_2 +
            b 4 • (R basis4_1) basis4_3 +
          b 5 • (R basis4_2) basis4_3 +
        (c 0 • (R basis4_0) basis4_1 + c 1 • (R basis4_0) basis4_2 + c 2 • (R basis4_0) basis4_3 +
              c 3 • (R basis4_1) basis4_2 +
            c 4 • (R basis4_1) basis4_3 +
          c 5 • (R basis4_2) basis4_3) : Prop
but is expected to have type
  ∀ (x y : Bivector4),
    (fun b =>
          b 0 • _a + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 + b 3 • (R basis4_1) basis4_2 +
              b 4 • (R basis4_1) basis4_3 +
            b 5 • (R basis4_2) basis4_3)
        (x + y) =
      (fun b =>
            b 0 • _a + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 + b 3 • (R basis4_1) basis4_2 +
                b 4 • (R basis4_1) basis4_3 +
              b 5 • (R basis4_2) basis4_3)
          x +
        (fun b =>
            b 0 • _a + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 + b 3 • (R basis4_1) basis4_2 +
                b 4 • (R basis4_1) basis4_3 +
              b 5 • (R basis4_2) basis4_3)
          y : Prop

Explanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that 'congrArg' implies that 'm a = m b', which can be used with lemmas such as 'Eq.mpr' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.

Possible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and 'Decidable' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well).
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] W
hzero : ∀ (u : Vec4), (R u) u = 0
hskew : ∀ (u v : Vec4), (R u) v = -(R v) u
u v : Vec4
h00 : (R basis4_0) basis4_0 = 0
h11 : (R basis4_1) basis4_1 = 0
h22 : (R basis4_2) basis4_2 = 0
h33 : (R basis4_3) basis4_3 = 0
h01 : (R basis4_0) basis4_1 = -(R basis4_1) basis4_0
h02 : (R basis4_0) basis4_2 = -(R basis4_2) basis4_0
h03 : (R basis4_0) basis4_3 = -(R basis4_3) basis4_0
h12 : (R basis4_1) basis4_2 = -(R basis4_2) basis4_1
h13 : (R basis4_1) basis4_3 = -(R basis4_3) basis4_1
h23 : (R basis4_2) basis4_3 = -(R basis4_3) basis4_2
⊢ {
        toFun := fun b =>
          b 0 • (R ![1, 0, 0, 0]) ![0, 1, 0, 0] + b 1 • (R ![1, 0, 0, 0]) ![0, 0, 1, 0] +
                  b 2 • (R ![1, 0, 0, 0]) ![0, 0, 0, 1] +
                b 3 • (R ![0, 1, 0, 0]) ![0, 0, 1, 0] +
              b 4 • (R ![0, 1, 0, 0]) ![0, 0, 0, 1] +
            b 5 • (R ![0, 0, 1, 0]) ![0, 0, 0, 1],
        map_add' := ⋯, map_smul' := ⋯ }
      ![(u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
        (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
        (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 0 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 0,
        (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1,
        (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 1 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 1,
        (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 2 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 3 -
          (u 0 • ![1, 0, 0, 0] + u 1 • ![0, 1, 0, 0] + u 2 • ![0, 0, 1, 0] + u 3 • ![0, 0, 0, 1]) 3 *
            (v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] + v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1]) 2] =
    v 0 •
            (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
              ![1, 0, 0, 0] +
          v 1 •
            (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
              ![0, 1, 0, 0] +
        v 2 •
          (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1])
            ![0, 0, 1, 0] +
      v 3 •
        (u 0 • R ![1, 0, 0, 0] + u 1 • R ![0, 1, 0, 0] + u 2 • R ![0, 0, 1, 0] + u 3 • R ![0, 0, 0, 1]) ![0, 0, 0, 1]
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:132:2: tactic 'rfl' failed, the left-hand side
  b 0 • (R basis4_0) basis4_1 + b 1 • (R basis4_0) basis4_2 + b 2 • (R basis4_0) basis4_3 +
        b 3 • (R basis4_1) basis4_2 +
      b 4 • (R basis4_1) basis4_3 +
    b 5 • (R basis4_2) basis4_3
is not definitionally equal to the right-hand side
  b 0 • (alternatingPairFactor4 R) bivector4_01 + b 1 • (alternatingPairFactor4 R) bivector4_02 +
          b 2 • (alternatingPairFactor4 R) bivector4_03 +
        b 3 • (alternatingPairFactor4 R) bivector4_12 +
      b 4 • (alternatingPairFactor4 R) bivector4_13 +
    b 5 • (alternatingPairFactor4 R) bivector4_23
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
    b 0 • (alternatingPairFactor4 R) bivector4_01 + b 1 • (alternatingPairFactor4 R) bivector4_02 +
            b 2 • (alternatingPairFactor4 R) bivector4_03 +
          b 3 • (alternatingPairFactor4 R) bivector4_12 +
        b 4 • (alternatingPairFactor4 R) bivector4_13 +
      b 5 • (alternatingPairFactor4 R) bivector4_23
error: Lean exited with code 1
✖ [6755/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:307:44: unsolved goals
V : Type u_1
G : Type u_2
inst✝¹ : Group G
inst✝ : CommGroup G
h : V → G
g : V → V → G
start : V
vertices : List V
hclosed : (pathTransport g start vertices).2 = start
⊢ h start * ((pathTransport g start vertices).1 * (h start)⁻¹) = (pathTransport g start vertices).1
error: Lean exited with code 1
✖ [6756/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:310:45: type mismatch
  Filter.atTop_neBot
has type
  Filter.atTop.NeBot : Prop
but is expected to have type
  atTop.NeBot : Prop
error: Lean exited with code 1
✖ [6759/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:98:4: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:135:4: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:151:2: tactic 'apply' failed, failed to unify
  Finset.sum ?m.62352 ?m.62348 = Finset.sum ?m.62352 ?m.62349
with
  ∑ x,
      ((∑ i, u i • pairCoordinateBasisN i) x * (∑ i, v i • pairCoordinateBasisN i) j) •
        (R (pairCoordinateBasisN x)) (pairCoordinateBasisN j) =
    v j • (∑ x, u x • R (pairCoordinateBasisN x)) (pairCoordinateBasisN j)
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
u v : PairVecN n
j : Fin n
hj : j ∈ Finset.univ
⊢ ∑ x,
      ((∑ i, u i • pairCoordinateBasisN i) x * (∑ i, v i • pairCoordinateBasisN i) j) •
        (R (pairCoordinateBasisN x)) (pairCoordinateBasisN j) =
    v j • (∑ x, u x • R (pairCoordinateBasisN x)) (pairCoordinateBasisN j)
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:200:5: unused variable `hzero`
note: this linter can be disabled with `set_option linter.unusedVariables false`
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
info: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:856:20: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:854:19: unsolved goals
case mk.right
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ True ∧ True
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteCHSHOperator
- CRPCRD.SingletCorrelation
- CRPCRD.FiniteComplexPureKernel
- CRPCRD.FiniteAlternatingPairFactorization4
- CRPCRD.GaugeTransport
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteDensityReadout
error: build failed