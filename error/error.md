# Leanビルド診断ログと修正状況

## 現在の作業状態（2026-12-13）

以下の診断ログは、今回の追加修正を反映する前のビルド結果です。ログ上の失敗は8モジュールです。今回、ログの型・式・tactic診断に基づき、該当ソースを再修正しました。**修正後のLean 4.19.0 / mathlib v4.19.0での再ビルドは未確認**です。

今回の追加修正：
- `FiniteComplexPureKernel`: 実数値ノルム二乗の総和を複素数へ写す箇所に `Complex.ofReal_sum` を明示。
- `SingletCorrelation`: `Complex.I_sq` の簡約を重複させず、初回の `simp` に統合。
- `FiniteAlternatingPairFactorization4`: 対角ゼロ条件と交代条件を同時に使う形へ整理。前回の過剰な `simp` によるheartbeat超過を避ける。
- `FiniteCHSHOperator`: 非可換積を左結合形に正規化してから交差可換性・involution条件を適用。
- `FiniteAlternatingPairFactorizationGeneral`: 入力の第2成分、第1成分の順に線形性で展開。
- `GaugeTransport`: 可換群の閉路ホロノミー共役式を可換性で直接簡約。
- `AbstractBranchWeightEquation`: `atTop` の非空フィルター型クラスを `Filter.NeBot` と明示。
- `FiniteDensityReadout`: trace-one条件を使う座標恒等式を `ring_nf` で整理。

この段階では、上記のいずれも修正後ビルドで解消したとは判定していません。ログ後半は今回の変更前の記録として保持しています。GitHub Actionsは使用していません。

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
✖ [6747/6767] Building CRPCRD.FiniteComplexPureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPureKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPureKernel.lean:176:30: unsolved goals
case calc.step
N : ℕ
ψ f : Fin N → ℂ
⊢ (∑ j, ↑(Complex.normSq (ψ j))) * ∑ k, ψ k * f k = ↑(∑ j, Complex.normSq (ψ j)) * ∑ j, ψ j * f j
error: Lean exited with code 1
✖ [6750/6767] Building CRPCRD.SingletCorrelation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\SingletCorrelation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.olean -i .\.\.lake\build\lib\lean\CRPCRD\SingletCorrelation.ilean -c .\.\.lake\build\ir\CRPCRD\SingletCorrelation.c --json
error: .\.\.\.\CRPCRD\SingletCorrelation.lean:43:4: simp made no progress
error: .\.\.\.\CRPCRD\SingletCorrelation.lean:43:4: simp made no progress
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:11: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\SingletCorrelation.lean:158:2: 'norm_num' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6754/6767] Building CRPCRD.FiniteAlternatingPairFactorization4
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorization4.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorization4.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorization4.lean:99:2: tactic 'simp' failed, nested error:
(deterministic) timeout at `simp`, maximum number of heartbeats (200000) has been reached
Use `set_option maxHeartbeats <num>` to set the limit.

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Lean exited with code 1
✖ [6755/6767] Building CRPCRD.GaugeTransport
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
✖ [6756/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:310:8: failed to synthesize
  atTop.NeBot

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Lean exited with code 1
✖ [6759/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:98:4: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:135:4: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:145:45: unsolved goals
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
u v : PairVecN n
⊢ ∑ x, v x • (∑ x, u x • R (pairCoordinateBasisN x)) (pairCoordinateBasisN x) =
    ∑ i,
      ∑ j,
        ((∑ i, u i • pairCoordinateBasisN i) i * (∑ i, v i • pairCoordinateBasisN i) j) •
          (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
warning: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:193:5: unused variable `hzero`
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
info: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:847:33: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:847:33: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:845:36: unsolved goals
case mk.left
a d re im : ℝ
trace_one : a + d = 1
positive : re ^ 2 + im ^ 2 ≤ a * d
⊢ 1 / 2 + a * (1 / 2) + d * (-1 / 2) = a

case mk.right
a d re im : ℝ
trace_one : a + d = 1
positive : re ^ 2 + im ^ 2 ≤ a * d
⊢ 1 / 2 + a * (-1 / 2) + d * (1 / 2) = d
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:854:19: unsolved goals
case mk
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ 2 * (x / 2) = x ∧ 2 * (y / 2) = y ∧ (1 + z) / 2 - (1 - z) / 2 = z
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteCHSHOperator
- CRPCRD.FiniteComplexPureKernel
- CRPCRD.SingletCorrelation
- CRPCRD.FiniteAlternatingPairFactorization4
- CRPCRD.GaugeTransport
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteDensityReadout
error: build failed