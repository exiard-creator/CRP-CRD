# 追加修正記録（2026-12-13・最新ビルドログ対応）

## 最新ログで確認した失敗

今回のローカルビルドでは、次の8モジュールにエラーが記録されていた。

- `FiniteCHSHOperator`: 交差可換性の仮定が非可換積の正規化に適用されず、展開後の積が未整理。
- `GaugeTransport`: `Group` と `CommGroup` の型クラス推論差により、`calc` の中間式が一致しない。
- `FiniteComplexPureKernel`: 複素数への実数総和の写像、および最後の積の結合順序が未整理。
- `SingletCorrelation`: `simp` 後には `Complex.I ^ 2` が残っておらず、後続の `rw` が適用不能。
- `FiniteAlternatingPairFactorization4`: `simp_all` が再帰深度上限に到達。
- `AbstractBranchWeightEquation`: `atTop` の `NeBot` インスタンスの型指定が一致しない。
- `FiniteAlternatingPairFactorizationGeneral`: 二重和の展開順が不適切で、和の交換後の簡約も進まない。
- `FiniteDensityReadout`: Bloch 座標の往復で残る等式は真だが、`trivial` では閉じられず、実数の環計算が必要。

## 今回の追加修正

上記8箇所を再修正した。

| モジュール | 追加対応 |
|---|---|
| `FiniteCHSHOperator` | 展開後に交差可換性を逆向きの書き換えとして適用してから、各観測量の involution 条件で非可換環計算を行う形へ変更。 |
| `GaugeTransport` | `calc` の中間式を介さず、可換群の積交換と逆元消去を `simp [mul_comm]` で直接処理。 |
| `FiniteComplexPureKernel` | 実数ノルム二乗の複素数総和を `Finset.sum_mul` でまとめ、最終式では積の結合律を簡約に追加。 |
| `SingletCorrelation` | `Complex.I_sq` を後から書き換える方式をやめ、`ring_nf [Complex.I_sq]` で複素数の多項式恒等式を正規化。 |
| `FiniteAlternatingPairFactorization4` | 全仮定を走査する `simp_all` を避け、必要な10個の対角ゼロ・交代性の等式だけを `simp only` に渡す。 |
| `AbstractBranchWeightEquation` | `Filter.atTop_neBot` から局所インスタンスを推論させ、フィルター型の二重指定を避ける。 |
| `FiniteAlternatingPairFactorizationGeneral` | 二重和を第1入力 `u`、第2入力 `v` の順に基底展開し、`Finset.sum_comm` による不必要な添字交換を除去。 |
| `FiniteDensityReadout` | Bloch 座標の往復で残る実数等式を `ring` で証明。 |

## 検証状態

- 上記の追加修正は GitHub `main` に反映済み。
- **この追加修正後の Lean ビルドは未実施・未確認。成功とは判定していない。**
- 直近ログに含まれる warning は error と区別する。warning の整理はビルドエラー解消後に行う。
- GitHub Actions は使用していない。今後も実行・変更しない。

## 追加修正コミット

- `FiniteCHSHOperator`: `8822b475c3564ffb6607a618e485121834a9d6fd`
- `GaugeTransport`: `4088cc9e66022c3fc0acfc8e2fd6f5af575f67df`
- `FiniteComplexPureKernel`: `1e104a918254d68907b5e7cd0ba86c7974f33228`（その後、有限和の因数分解 rewrite の向きを修正。追加コミット: `58245a0e7c6176f6f64b5a1f23d6d4d2957a7150`）
- `SingletCorrelation`: `81edc913cd7817a6e6e9ff44e726f56de57b5655`
- `FiniteAlternatingPairFactorization4`: `9dd1536f790bb29a8d32ce6f7d1ea99c211b8750`
- `AbstractBranchWeightEquation`: `c4e636aeef49fc81cdb603f1e6a242779aa37fd5`
- `FiniteAlternatingPairFactorizationGeneral`: `a7d98aba73e31e6a786ed284773e273b87df9f1d`
- `FiniteDensityReadout`: `26cae94273449b0ebbe0c2ee5b58a31dfdf42461`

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
✖ [6738/6767] Building CRPCRD.FiniteCHSHOperator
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
⊢ B₀ * (A₀ * (B₀ * A₀)) +
      (B₁ * (A₀ * (B₀ * A₀)) +
        (B₀ * (A₁ * (B₀ * A₀)) +
          (-1 • (B₁ * (A₁ * (B₀ * A₀))) +
            (B₀ * (A₀ * (B₁ * A₀)) +
              (B₁ * (A₀ * (B₁ * A₀)) +
                (B₀ * (A₁ * (B₁ * A₀)) +
                  (-1 • (B₁ * (A₁ * (B₁ * A₀))) +
                    (B₀ * (A₀ * (B₀ * A₁)) +
                      (B₁ * (A₀ * (B₀ * A₁)) +
                        (B₀ * (A₁ * (B₀ * A₁)) +
                          (-1 • (B₁ * (A₁ * (B₀ * A₁))) +
                            (-1 • (B₀ * (A₀ * (B₁ * A₁))) +
                              (-1 • (B₁ * (A₀ * (B₁ * A₁))) +
                                (-1 • (B₀ * (A₁ * (B₁ * A₁))) + B₁ * (A₁ * (B₁ * A₁)))))))))))))))) =
    4 • 1 +
      (-1 • (A₀ * (A₁ * (B₀ * B₁))) + (A₁ * (A₀ * (B₀ * B₁)) + (A₀ * (A₁ * (B₁ * B₀)) + -1 • (A₁ * (A₀ * (B₁ * B₀))))))
error: Lean exited with code 1
⚠ [6739/6767] Replayed CRPCRD.FiniteReferenceRoutedKernel
warning: .\.\.\.\CRPCRD\FiniteReferenceRoutedKernel.lean:221:15: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6740/6767] Replayed CRPCRD.FiniteComplexDirichlet
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteComplexDirichlet.lean:98:18: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6742/6767] Replayed CRPCRD.FiniteRotationCommutant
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
⚠ [6743/6767] Replayed CRPCRD.FiniteThreeDimensionalBivectorClassification
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:33:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:43:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteThreeDimensionalBivectorClassification.lean:121:31: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6747/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:310:4: invalid 'calc' step, left-hand side is
  h start * (pathTransport g start vertices).1 *
    @Inv.inv G
      (@InvOneClass.toInv G
        (@DivInvOneMonoid.toInvOneClass G (@DivisionMonoid.toDivInvOneMonoid G DivisionCommMonoid.toDivisionMonoid)))
      (h start) : G
but is expected to be
  h start * (pathTransport g start vertices).1 *
    @Inv.inv G
      (@InvOneClass.toInv G
        (@DivInvOneMonoid.toInvOneClass G (@DivisionMonoid.toDivInvOneMonoid G Group.toDivisionMonoid)))
      (h start) : G
error: Lean exited with code 1
✖ [6749/6767] Building CRPCRD.FiniteComplexPureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPureKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:193:18: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:176:30: unsolved goals
case calc.step
N : ℕ
ψ f : Fin N → ℂ
⊢ (∑ j, ↑(Complex.normSq (ψ j))) * ∑ k, ψ k * f k = ↑(∑ j, Complex.normSq (ψ j)) * ∑ j, ψ j * f j
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:170:47: unsolved goals
case h
N : ℕ
ψ f : Fin N → ℂ
hpair : ∑ j, ψ j * finiteComplexPureKernelOperator ψ f j = ↑(∑ j, Complex.normSq (ψ j)) * ∑ j, ψ j * f j
i : Fin N
⊢ ((∑ i, ↑(Complex.normSq (ψ i))) * ∑ j, ψ j * f j) * (starRingEnd ℂ) (ψ i) =
    (∑ i, ↑(Complex.normSq (ψ i))) * ((∑ j, ψ j * f j) * (starRingEnd ℂ) (ψ i))
error: Lean exited with code 1
✖ [6752/6767] Building CRPCRD.SingletCorrelation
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
✖ [6756/6767] Building CRPCRD.FiniteAlternatingPairFactorization4
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorization4.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:98:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: Lean exited with code 1
✖ [6757/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:310:37: type mismatch
  Filter.atTop_neBot
has type
  Filter.atTop.NeBot : Prop
but is expected to have type
  atTop.NeBot : Prop
error: Lean exited with code 1
✖ [6760/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:98:4: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:135:4: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:150:2: simp made no progress
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:197:5: unused variable `hzero`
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
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:856:20: tactic 'assumption' failed
case mk.left
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ 2 * (x / 2) = x
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:856:20: tactic 'assumption' failed
case mk.right
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ 2 * (y / 2) = y ∧ (1 + z) / 2 - (1 - z) / 2 = z
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteCHSHOperator
- CRPCRD.GaugeTransport
- CRPCRD.FiniteComplexPureKernel
- CRPCRD.SingletCorrelation
- CRPCRD.FiniteAlternatingPairFactorization4
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteDensityReadout
error: build failed