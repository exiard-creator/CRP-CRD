# ビルドエラーの修正状況

> **このログの位置づけ:** 以下の診断はコミット `579a13137537bd194c4d354bb6ffac6ee7adbf68` 時点のビルド結果です。その後、コミット `5913f02a0cbab494b2c7af56248aa7346fb03c6e` でLeanファイル27個に修正を反映しています。そのため、下記の元ログを現在の未修正エラー一覧として扱うことはできません。
>
> **判定基準:** 「修正反映済み」はソースコードへの修正コミットを確認した状態であり、Leanによる再ビルド成功を意味しません。再ビルド結果を受け取るまでは「ビルド確認済み」とは判定しません。

| モジュール | 現在の判定 |
|---|---|
| `CRPCRD.FiniteSpectralSectors` | 修正反映済み（noncomputable を反映）。再ビルド未確認 |
| `CRPCRD.AbstractBranchWeightEquation` | 修正反映済み（nhds の参照を修正）。再ビルド未確認 |
| `CRPCRD.FiniteDimensionalIsometryExtension` | 修正反映済み（内積の記法・適用を修正）。再ビルド未確認 |
| `CRPCRD.FiniteDimensionalOrthogonalUnit` | 修正反映済み（内積の記法・構文を修正）。再ビルド未確認 |
| `CRPCRD.FiniteGeneralDimensionalStabilizer` | 修正反映済み（座標場合分け・固定ベクトル証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteAlternatingPairFactorizationGeneral` | 修正反映済み（基底展開・双線形写像の証明を再構成）。再ビルド未確認 |
| `CRPCRD.FiniteCurvatureEnergy` | 修正反映済み（内積の型推論・ペアリングを修正）。再ビルド未確認 |
| `CRPCRD.GaugeTransport` | 修正反映済み（経路輸送の成分ごとの等式を修正）。再ビルド未確認 |
| `CRPCRD.AbstractRepeatableRecords` | 修正反映済み（複素数の等式・絶対値の証明を修正）。再ビルド未確認 |
| `CRPCRD.FinitePointerCommutant` | 修正反映済み（線形写像の等式適用を修正）。再ビルド未確認 |
| `CRPCRD.FiniteComplexPositiveKernel` | 修正反映済み（複素数の実部・二次形式の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteBroadcastRecords` | ソース確認済み（`sorry`・`admit`・`axiom` なし）。今回の修正差分対象外。再ビルド未確認 |
| `CRPCRD.FiniteCHSHOperator` | 修正反映済み（作用素の交換関係を整理）。再ビルド未確認 |
| `CRPCRD.FiniteVectorCalculus` | 修正反映済み（線形性・スカラー倍の証明を整理）。再ビルド未確認 |
| `CRPCRD.FiniteTwoPathInterference` | 修正反映済み（冗長タクティク・ゼロ値の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteDensityReadout` | 修正反映済み（絶対値境界・構造体等式の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteContinuity` | 修正反映済み（存在しない Finset 補集合 simp を除去）。再ビルド未確認 |
| `CRPCRD.ObservationKernel` | 修正反映済み（型クラス前提の重複を整理）。再ビルド未確認 |
| `CRPCRD.FiniteSimplicialCurvature` | 修正反映済み（交代性の向きを修正）。再ビルド未確認 |
| `CRPCRD.CrossProduct` | 修正反映済み（非負性の証明を変更）。再ビルド未確認 |
| `CRPCRD.GeneralTwoFormPullback` | 修正反映済み（正次数の前提と零評価の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteHolonomyFeedback` | 修正反映済み（時刻ゼロの接続等式を明示）。再ビルド未確認 |
| `CRPCRD.GeneralSymmetricImplicitConnection` | 修正反映済み（実数の共役・不等式の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteBranchWeight` | 修正反映済み（冗長タクティク・ノルム等式を修正）。再ビルド未確認 |
| `CRPCRD.CoordinateExteriorDerivative` | 修正反映済み（precompL の適用と対称性の証明を修正）。再ビルド未確認 |
| `CRPCRD.FiniteNodalDegreeBalance` | 修正反映済み（平方根を含む定義を noncomputable 化）。再ビルド未確認 |
| `CRPCRD.GeneralGroupPathLaws` | 修正反映済み（予約語・逆経路の証明を修正）。再ビルド未確認 |
| `CRPCRD.GeneralGroupQuadrilateralHolonomy` | 修正反映済み（証明終了後の余分なタクティクを除去）。再ビルド未確認 |

## 2026年12月13日の追加確認

- Lean設定をコミット `b1ee622` 時点の `main` で確認しました。`lean-toolchain` は `leanprover/lean4:v4.19.0`、ビルド設定は `lakefile.toml`（mathlib `v4.19.0`）です。`lakefile.lean` は存在せず、設定ファイルは `lakefile.toml` です。その後の `dd6e238`、`affb725`、本ログ更新コミットはREADME・作業記録のみの変更です。
- 元ログはコミット `579a131` 時点の診断であり、コミット `5913f02` で27個のLeanファイルに修正が反映された後のビルド結果ではありません。したがって、元ログの各診断を現在の未修正エラーとして再掲しません。
- `CRPCRD/FiniteBroadcastRecords.lean` をソース確認し、`sorry`・`admit`・`axiom` は見つかりませんでした。コンパイル成功を意味するものではありません。
- この作業環境には `lean` / `lake` 実行ファイルがなく、Lean 4.19.0 の再ビルドは実行できていません。27ファイルの修正反映状態は維持し、ビルド確認済みとは扱いません。
- README（日英）で `FiniteTwoPathInterference` と `FiniteStereoDisparity` の説明にあった矛盾・重複を修正しました（コミット `dd6e238`、`affb725`）。

## 次回ビルドでの確認事項

1. 上表の「修正反映済み」モジュールを再ビルドし、旧ログの診断が解消したか確認する。
2. 新しいエラーが出たモジュールは「未修正」に変更し、該当箇所を修正する。
3. `FiniteBroadcastRecords` は今回の27ファイル差分に含まれていないため、優先して再確認する。
4. 警告はビルド失敗の原因となったエラーと分けて管理する。

---

# 元のビルドログ

✖ [6657/6767] Building CRPCRD.FiniteSpectralSectors
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSpectralSectors.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSpectralSectors.c --json
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:178:4: failed to compile definition, compiler IR check failed at 'CRPCRD.Omnidirectional.finiteModeHeatEvolution._rarg'. Error: depends on declaration 'Real.exp', which has no executable code; consider marking definition as 'noncomputable'
info: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:199:6: Try this: ring_nf
error: Lean exited with code 1
⚠ [6658/6767] Replayed CRPCRD.FinitePullbackConnection
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6660/6767] Replayed CRPCRD.FiniteBlockMemory
warning: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:56:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6661/6767] Replayed CRPCRD.FiniteReturnEnergyLedger
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:79:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:80:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6663/6767] Replayed CRPCRD.FiniteNonlinearMemory
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:194:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:5: unused variable `hδ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:18: unused variable `hD₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:364:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6665/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:304:11: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:308:51: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:337:40: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:368:40: unknown constant 'Filter.nhds'
error: Lean exited with code 1
✖ [6669/6767] Building CRPCRD.FiniteDimensionalIsometryExtension
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalIsometryExtension.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:67:12: application type mismatch
  inner ℂ ((finiteDimensional_extendIsometryEquiv S L) x)
argument
  (finiteDimensional_extendIsometryEquiv S L) x
has type
  E : Type u_1
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:68:62: application type mismatch
  inner ℂ x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Type : Type 1
error: Lean exited with code 1
✖ [6670/6767] Building CRPCRD.FiniteDimensionalOrthogonalUnit
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalOrthogonalUnit.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:53:22: expected token
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:20:31: application type mismatch
  inner ℂ e
argument
  e
has type
  E : Type u_1
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:44:21: application type mismatch
  inner ℂ e
argument
  e
has type
  E : Type u_1
but is expected to have type
  Type : Type 1
error: Lean exited with code 1
✖ [6671/6767] Building CRPCRD.FiniteGeneralDimensionalStabilizer
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGeneralDimensionalStabilizer.c --json
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:140:2: unsolved goals
case neg
n : ℕ
i j : Fin n
hij : i ≠ j
k : Fin n
hki : ¬k = i
hkj : ¬k = j
⊢ coordinatePlaneQuarterTurn i j (coordinateBasisN j) k = (-coordinateBasisN i) k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:143:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:260:19: unsolved goals
n : ℕ
hn : 4 ≤ n
T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n
halt : ∀ (u v : VecN n), (T u) v = -(T v) u
hequiv01 :
  ∀ (u v : VecN n),
    (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ u)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v) =
      coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T u) v)
hequiv2k :
  ∀ (k : Fin n),
    3 ≤ ↑k →
      ∀ (u v : VecN n),
        (T (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u)) (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v) =
          coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k ((T u) v)
e0 : VecN n := coordinateBasisN ⟨0, ⋯⟩
e1 : VecN n := coordinateBasisN ⟨1, ⋯⟩
h01ne : ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
hR0 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨0, ⋯⟩) = coordinateBasisN ⟨1, ⋯⟩
hR1 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨1, ⋯⟩) = -coordinateBasisN ⟨0, ⋯⟩
⊢ (T (coordinateBasisN ⟨0, ⋯⟩)) (coordinateBasisN ⟨1, ⋯⟩) = (T e0) e1
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:280:7: unsolved goals
n : ℕ
hn : 4 ≤ n
T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n
halt : ∀ (u v : VecN n), (T u) v = -(T v) u
hequiv01 :
  ∀ (u v : VecN n),
    (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ u)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v) =
      coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T u) v)
hequiv2k :
  ∀ (k : Fin n),
    3 ≤ ↑k →
      ∀ (u v : VecN n),
        (T (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u)) (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v) =
          coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k ((T u) v)
e0 : VecN n := coordinateBasisN ⟨0, ⋯⟩
e1 : VecN n := coordinateBasisN ⟨1, ⋯⟩
h01ne : ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
hR0 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨0, ⋯⟩) = coordinateBasisN ⟨1, ⋯⟩
hR1 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨1, ⋯⟩) = -coordinateBasisN ⟨0, ⋯⟩
hleft : (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ e0)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ e1) = (T e0) e1
hfix01 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T e0) e1) = (T e0) e1
k : Fin n
hk : 3 ≤ ↑k
h : ⟨0, ⋯⟩ = k
hv : 0 = ↑k
⊢ False
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:285:7: unsolved goals
n : ℕ
hn : 4 ≤ n
T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n
halt : ∀ (u v : VecN n), (T u) v = -(T v) u
hequiv01 :
  ∀ (u v : VecN n),
    (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ u)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v) =
      coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T u) v)
hequiv2k :
  ∀ (k : Fin n),
    3 ≤ ↑k →
      ∀ (u v : VecN n),
        (T (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u)) (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v) =
          coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k ((T u) v)
e0 : VecN n := coordinateBasisN ⟨0, ⋯⟩
e1 : VecN n := coordinateBasisN ⟨1, ⋯⟩
h01ne : ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
hR0 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨0, ⋯⟩) = coordinateBasisN ⟨1, ⋯⟩
hR1 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨1, ⋯⟩) = -coordinateBasisN ⟨0, ⋯⟩
hleft : (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ e0)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ e1) = (T e0) e1
hfix01 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T e0) e1) = (T e0) e1
k : Fin n
hk : 3 ≤ ↑k
h0 : coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k (coordinateBasisN ⟨0, ⋯⟩) = coordinateBasisN ⟨0, ⋯⟩
h : ⟨1, ⋯⟩ = k
hv : 1 = ↑k
⊢ False
error: Lean exited with code 1
⚠ [6672/6767] Built CRPCRD.FiniteFactorialPhaseContrast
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
✖ [6673/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:75:2: ring failed, ring expressions not equal
n : ℕ
b : ↥(PairBivectorN n)
k l : Fin n
⊢ ↑b k l * (1 / 2) + ↑b l k * (-1 / 2) +
      (∑ x,
          ∑ x_1,
            ↑b x x_1 *
              ((if l = x_1 then if k = x then 1 else 0 else 0) - if k = x_1 then if l = x then 1 else 0 else 0)) *
        (-1 / 2) =
    0
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:90:4: failed to synthesize
  MulAction ℝ W
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:110:2: ring failed, ring expressions not equal
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
u v : PairVecN n
⊢ 1 = 0
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:176:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ i, ∑ j, (u i * v j - u j * v i) • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
hzero : ∀ (u : PairVecN n), (R u) u = 0
hskew : ∀ (u v : PairVecN n), (R u) v = -(R v) u
u v : PairVecN n
hfirst : ∑ i, ∑ j, (u i * v j) • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j) = (R u) v
hsecond : ∑ i, ∑ j, (u j * v i) • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j) = -(R u) v
htotal : ∑ i, ∑ j, (u i * v j - u j * v i) • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j) = (R u) v - -(R u) v
⊢ { toFun := fun b => 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j), map_add' := ⋯,
        map_smul' := ⋯ }
      ⟨fun i j => u i * v j - u j * v i, ⋯⟩ =
    (R u) v
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:186:36: unsolved goals
case h
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
L : ↥(PairBivectorN n) →ₗ[ℝ] W
hL : ∀ (u v : PairVecN n), L (pairWedgeN u v) = (R u) v
b : ↥(PairBivectorN n)
⊢ 2⁻¹ • ∑ x, ∑ x_1, ↑b x x_1 • (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    2⁻¹ •
      ∑ x,
        ∑ x_1,
          ↑b x x_1 •
            { toFun := fun b => 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j),
                map_add' := ⋯, map_smul' := ⋯ }
              (pairWedgeN (pairCoordinateBasisN x) (pairCoordinateBasisN x_1))
error: Lean exited with code 1
⚠ [6674/6767] Replayed CRPCRD.FiniteFisherInformation
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:90:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6676/6767] Replayed CRPCRD.FiniteRepeatableRecords
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
⚠ [6678/6767] Replayed CRPCRD.FinitePureKernel
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:362:3: `Complex.abs` has been deprecated: use the norm instead
⚠ [6679/6767] Replayed CRPCRD.FiniteDecoherence
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:73:13: unused variable `hε`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6680/6767] Building CRPCRD.FiniteCurvatureEnergy
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCurvatureEnergy.c --json
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:32:12: application type mismatch
  inner ℝ (d a)
argument
  d a
has type
  F : Type u_2
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:32:30: application type mismatch
  inner ℝ a
argument
  a
has type
  A : Type u_1
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:39:9: function expected at
  FiniteCurvatureAdjunction
term has type
  ?m.5505
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:52:12: application type mismatch
  inner ℝ curvature
argument
  curvature
has type
  F : Type u_2
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:54:19: function expected at
  inner ℝ ?m.10914
term has type
  ?m.10911
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:50:9: function expected at
  FiniteCurvatureAdjunction
term has type
  ?m.8934
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:54:66: unsolved goals
x✝ : Sort u_3
FiniteCurvatureAdjunction : x✝
A : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup A
inst✝² : InnerProductSpace ℝ A
inst✝¹ : NormedAddCommGroup F
inst✝ : InnerProductSpace ℝ F
D : sorry
η coupling : ℝ
curvature : F
source : A
⊢ sorry = -η * ‖sorry‖ ^ 2 + coupling * sorry
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:70:12: application type mismatch
  inner ℝ curvature
argument
  curvature
has type
  F : Type u_2
but is expected to have type
  Type : Type 1
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:68:9: function expected at
  FiniteCurvatureAdjunction
term has type
  ?m.13454
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:73:6: unknown identifier 'finiteCurvatureEnergyPairing'
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:72:51: unsolved goals
x✝ : Sort u_3
FiniteCurvatureAdjunction : x✝
A : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup A
inst✝² : InnerProductSpace ℝ A
inst✝¹ : NormedAddCommGroup F
inst✝ : InnerProductSpace ℝ F
D : sorry
η coupling : ℝ
hη : 0 < η
curvature : F
source : A
⊢ sorry ≤ -(η / 2) * ‖sorry‖ ^ 2 + coupling ^ 2 / (2 * η) * ‖source‖ ^ 2
error: Lean exited with code 1
⚠ [6681/6767] Replayed CRPCRD.SingletUniqueness
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6682/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:126:32: application type mismatch
  congrArg Prod.snd (ih next)
argument
  ih next
has type
  pathTransport (gaugeTransform h g) next rest =
    let p := pathTransport g next rest;
    (h p.2 * p.1 * (h next)⁻¹, p.2) : Prop
but is expected to have type
  pathTransport (gaugeTransform h g) start (next :: rest) =
    let p := pathTransport g start (next :: rest);
    (h p.2 * p.1 * (h start)⁻¹, p.2) : Prop
error: .\.\.\.\CRPCRD\GaugeTransport.lean:186:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  pathTransport g (pathTransport g next rest).2 (reversePathVertices next rest)
case cons
V : Type u_1
G : Type u_2
inst✝ : Group G
g : V → V → G
hinv : ∀ (i j : V), g j i = (g i j)⁻¹
next : V
rest : List V
ih :
  ∀ (start : V),
    pathTransport g (pathTransport g start rest).2 (reversePathVertices start rest) =
      ((pathTransport g start rest).1⁻¹, start)
start : V
⊢ ((pathTransport g (pathTransport g (pathTransport g start (next :: rest)).2 (reversePathVertices next rest)).2
            [start]).1 *
        (pathTransport g (pathTransport g start (next :: rest)).2 (reversePathVertices next rest)).1,
      (pathTransport g (pathTransport g (pathTransport g start (next :: rest)).2 (reversePathVertices next rest)).2
          [start]).2) =
    ((pathTransport g start (next :: rest)).1⁻¹, start)
error: .\.\.\.\CRPCRD\GaugeTransport.lean:212:2: no goals to be solved
error: .\.\.\.\CRPCRD\GaugeTransport.lean:241:2: type mismatch
  hinv start next
has type
  g next start = (g start next)⁻¹ : Prop
but is expected to have type
  1 * g next start = (1 * g start next)⁻¹ : Prop
error: .\.\.\.\CRPCRD\GaugeTransport.lean:303:4: invalid 'calc' step, left-hand side is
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
✖ [6683/6767] Building CRPCRD.AbstractRepeatableRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractRepeatableRecords.c --json
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:57:36: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:65:28: linarith failed to find a contradiction
s a : ℂ
h : s = s * a
ha : a.abs < 1
hprod : s * (1 - a) = 0
haone : 1 - a = 0
⊢ False failed
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:66:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:67:29: try 'simp at ha' instead of 'simpa using ha'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
error: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:68:4: type mismatch
  lt_irrefl 1 this
has type
  False : Prop
but is expected to have type
  s = 0 : Prop
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
error: Lean exited with code 1
✖ [6684/6767] Building CRPCRD.FinitePointerCommutant
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePointerCommutant.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePointerCommutant.c --json
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:34:53: application type mismatch
  congrFun hcomm
argument
  hcomm
has type
  P.map ∘ₗ H = H ∘ₗ P.map : Prop
but is expected to have type
  ?m.5976 = ?m.5977 : Prop
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:46:53: application type mismatch
  congrFun hcomm
argument
  hcomm
has type
  P.map ∘ₗ H = H ∘ₗ P.map : Prop
but is expected to have type
  ?m.8388 = ?m.8389 : Prop
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:67:47: unsolved goals
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℂ V
P : FinitePointerProjector V
H : V →ₗ[ℂ] V
hrange : ∀ (v : V), P.map v = v → P.map (H v) = H v
hkernel : ∀ (v : V), P.map v = 0 → P.map (H v) = 0
v : V
hidem : P.map (P.map v) = P.map v
hdecomp : v = P.map v + (v - P.map v)
hker : P.map (v - P.map v) = 0
⊢ P.map (H (P.map v + (v - P.map v))) =
    P.map (H (P.map (P.map v + (v - P.map v)) + (P.map v + (v - P.map v) - P.map (P.map v + (v - P.map v)))))
error: Lean exited with code 1
⚠ [6685/6767] Replayed CRPCRD.FiniteStereoDisparity
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:45:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:67:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6686/6767] Building CRPCRD.FiniteComplexPositiveKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPositiveKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:150:4: invalid 'calc' step, left-hand side is
  √(w.value i) * (K.kernel i i).re * √(w.value i) : ℝ
but is expected to be
  (↑√(w.value i) * ↑(K.kernel i i).re * ↑√(w.value i)).re : ℝ
info: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:215:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:211:58: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
w : FiniteNonnegativeWeights N
i j : Fin N
⊢ ↑√(w.value j) * star (K.kernel i j) * ↑√(w.value i) = star (K.kernel i j) * star ↑√(w.value j) * star ↑√(w.value i)
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:227:56: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
w : FiniteNonnegativeWeights N
c : Fin N → ℂ
i : Fin N
hi : i ∈ Finset.univ
j : Fin N
hj : j ∈ Finset.univ
⊢ star (c i) * ↑√(w.value i) * K.kernel i j * ↑√(w.value j) * c j =
    star (c i) * K.kernel i j * ↑√(w.value j) * c j * star ↑√(w.value i)
error: Lean exited with code 1
✖ [6687/6767] Building CRPCRD.FiniteBroadcastRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBroadcastRecords.c --json
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:94:15: unused variable `r`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:110:2: unsolved goals
case pos
K R : ℕ
r : Fin R
j l k : Fin K
hjl : j ≠ l
hj : k = j
hl : k ≠ l
⊢ ¬j = l
error: Lean exited with code 1
✖ [6689/6767] Building CRPCRD.FiniteCHSHOperator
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
✖ [6692/6767] Building CRPCRD.FiniteVectorCalculus
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteVectorCalculus.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteVectorCalculus.c --json
error: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:78:49: unsolved goals
case fst
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dy F.2.2 + -1 • r • D.dz F.2.1 = r • (D.dy F.2.2 + -1 • D.dz F.2.1)

case snd.fst
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dz F.1 + -1 • r • D.dx F.2.2 = r • (D.dz F.1 + -1 • D.dx F.2.2)

case snd.snd
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dx F.2.1 + -1 • r • D.dy F.1 = r • (D.dx F.2.1 + -1 • D.dy F.1)
error: Lean exited with code 1
⚠ [6693/6767] Replayed CRPCRD.FiniteObservationFiberClosure
warning: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:96:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6699/6767] Building CRPCRD.FiniteTwoPathInterference
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteTwoPathInterference.c --json
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:238:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:310:49: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:371:2: unsolved goals
case mpr.intro.calc.step
A δ : ℝ
hA : 0 < A
hturns : ¬∃ n, δ = 2 * ↑n * Real.pi
hsin : Real.sin (δ / 2) = 0
n : ℤ
hn : ↑n * Real.pi = δ / 2
⊢ 2 * (↑n * Real.pi) = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:422:4: type mismatch, term
  darkFringeState_shifted_readout_ne_zero hA u hu
after simplification has type
  ¬(twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 = 0 : Prop
but is expected to have type
  ¬(twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 =
      (twoPathPhaseShift u 0).1 + (twoPathPhaseShift u 0).2 : Prop
error: Lean exited with code 1
⚠ [6702/6767] Built CRPCRD.FiniteNodalCreation
warning: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:192:37: unused variable `z`
note: this linter can be disabled with `set_option linter.unusedVariables false`
⚠ [6703/6767] Replayed CRPCRD.FinitePairwiseCocycleCounterexample
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:64:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6706/6767] Building CRPCRD.FiniteDensityReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityReadout.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:416:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
scale : ℝ := 1 / (4 * (1 + |β| + |A|))
hden : 0 < 4 * (1 + |β| + |A|)
hscale : 0 < scale
hβ : |β| ≤ 1 + |β| + |A|
hAabs : |A| ≤ 1 + |β| + |A|
hsAbs : |scale * β| ≤ 1 / 4
htAbs : |scale * A| ≤ 1 / 4
a✝ : (scale * β) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:418:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
scale : ℝ := 1 / (4 * (1 + |β| + |A|))
hden : 0 < 4 * (1 + |β| + |A|)
hscale : 0 < scale
hβ : |β| ≤ 1 + |β| + |A|
hAabs : |A| ≤ 1 + |β| + |A|
hsAbs : |scale * β| ≤ 1 / 4
htAbs : |scale * A| ≤ 1 / 4
hsSq : (scale * β) ^ 2 ≤ 1 / 16
a✝ : (scale * A) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:559:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
scale : ℝ := 1 / (4 * (1 + |α| + |β| + |γ|))
hden : 0 < 4 * (1 + |α| + |β| + |γ|)
hscale : 0 < scale
hα : |α| ≤ 1 + |α| + |β| + |γ|
hβ' : |β| ≤ 1 + |α| + |β| + |γ|
hαAbs : |scale * α| ≤ 1 / 4
hβAbs : |scale * β| ≤ 1 / 4
a✝ : (scale * α) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:561:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
scale : ℝ := 1 / (4 * (1 + |α| + |β| + |γ|))
hden : 0 < 4 * (1 + |α| + |β| + |γ|)
hscale : 0 < scale
hα : |α| ≤ 1 + |α| + |β| + |γ|
hβ' : |β| ≤ 1 + |α| + |β| + |γ|
hαAbs : |scale * α| ≤ 1 / 4
hβAbs : |scale * β| ≤ 1 / 4
hαSq : (scale * α) ^ 2 ≤ 1 / 16
a✝ : (scale * β) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:572:23: application type mismatch
  Or.inl hβprod
argument
  hβprod
has type
  scale * β = 0 : Prop
but is expected to have type
  scale * β ≠ 0 : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:573:21: application type mismatch
  Or.inr hβprod
argument
  hβprod
has type
  ¬scale * β = 0 : Prop
but is expected to have type
  scale * α ≠ 0 : Prop
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:791:64: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:842:4: no applicable extensionality theorem found for
  FiniteHermitianDensity2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:852:8: tactic 'assumption' failed
case mk
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ 2 * (x / 2) = x ∧ 2 * (y / 2) = y ∧ (1 + z) / 2 - (1 - z) / 2 = z
error: Lean exited with code 1
✖ [6707/6767] Building CRPCRD.FiniteContinuity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteContinuity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteContinuity.c --json
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:166:8: unknown constant 'Finset.compl'
error: Lean exited with code 1
✖ [6716/6767] Building CRPCRD.ObservationKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\ObservationKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.ilean -c .\.\.lake\build\ir\CRPCRD\ObservationKernel.c --json
error: .\.\.\.\CRPCRD\ObservationKernel.lean:113:45: failed to synthesize
  AddMonoidHomClass (V →ₗ[R] W) V W

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\ObservationKernel.lean:119:10: failed to synthesize
  AddMonoidHomClass (V →ₗ[R] V) V V

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\ObservationKernel.lean:119:19: failed to synthesize
  AddMonoidHomClass (V →ₗ[R] W) V W

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\ObservationKernel.lean:118:43: unsolved goals
R : Type u_1
V : Type u_2
W : Type u_3
T : Type u_4
inst✝⁷ : Semiring R
inst✝⁶ : AddCommMonoid V
inst✝⁵ : Module R V
inst✝⁴ : AddCommMonoid W
inst✝³ : Module R W
inst✝² : Ring R
inst✝¹ : AddCommGroup V
inst✝ : AddCommGroup W
U : T → V →ₗ[R] V
B : V →ₗ[R] W
σ₁ σ₂ : V
tstar : T
hinitial : B σ₁ = B σ₂
hfuture : B ((U tstar) σ₁) ≠ B ((U tstar) σ₂)
hdiff : B ((U tstar) σ₁) - B ((U tstar) σ₂) ≠ 0
⊢ AddMonoidHomClass (V →ₗ[R] W) V W

R : Type u_1
V : Type u_2
W : Type u_3
T : Type u_4
inst✝⁷ : Semiring R
inst✝⁶ : AddCommMonoid V
inst✝⁵ : Module R V
inst✝⁴ : AddCommMonoid W
inst✝³ : Module R W
inst✝² : Ring R
inst✝¹ : AddCommGroup V
inst✝ : AddCommGroup W
U : T → V →ₗ[R] V
B : V →ₗ[R] W
σ₁ σ₂ : V
tstar : T
hinitial : B σ₁ = B σ₂
hfuture : B ((U tstar) σ₁) ≠ B ((U tstar) σ₂)
hdiff : B ((U tstar) σ₁) - B ((U tstar) σ₂) ≠ 0
⊢ AddMonoidHomClass (V →ₗ[R] V) V V
error: .\.\.\.\CRPCRD\ObservationKernel.lean:142:51: application type mismatch
  LinearMap.mem_ker.mpr hzero
argument
  hzero
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:157:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?m.87090 (?x - ?y)
case mp
R : Type u_1
V : Type u_2
W : Type u_3
inst✝⁷ : Semiring R
inst✝⁶ : AddCommMonoid V
inst✝⁵ : Module R V
inst✝⁴ : AddCommMonoid W
inst✝³ : Module R W
inst✝² : Ring R
inst✝¹ : AddCommGroup V
inst✝ : AddCommGroup W
B : V →ₗ[R] W
σ₁ σ₂ : V
h : B σ₁ = B σ₂
⊢ B (σ₁ - σ₂) = 0
error: .\.\.\.\CRPCRD\ObservationKernel.lean:160:6: type mismatch
  LinearMap.mem_ker.mp h
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:157:8: application type mismatch
  LinearMap.map_sub B
argument
  B
has type
  @LinearMap R R inst✝⁷ inst✝⁷ (RingHom.id R) V W inst✝⁶ inst✝⁴ inst✝⁵ inst✝³ : Type (max u_2 u_3)
but is expected to have type
  @LinearMap ?m.87057 ?m.87058 ?m.87061 ?m.87062 ?m.87067 ?m.87059 ?m.87060 AddCommGroup.toAddCommMonoid
    AddCommGroup.toAddCommMonoid ?m.87065 ?m.87066 : Type (max ?u.87040 ?u.87039)
error: Lean exited with code 1
✖ [6719/6767] Building CRPCRD.FiniteSimplicialCurvature
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSimplicialCurvature.c --json
error: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:50:54: unsolved goals
V : Type u_1
A : DiscreteConnection V
hA : ∀ (x y : V), A y x = -A x y
i j k l : V
⊢ -A i l + A i j + A k l + A j k = A i j + A k l + A j k + A l i
error: Lean exited with code 1
✖ [6720/6767] Building CRPCRD.CrossProduct
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CrossProduct.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.olean -i .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.ilean -c .\.\.lake\build\ir\CRPCRD\CrossProduct.c --json
error: .\.\.\.\CRPCRD\CrossProduct.lean:198:2: failed to prove positivity/nonnegativity/nonzeroness
error: Lean exited with code 1
✖ [6754/6767] Building CRPCRD.GeneralTwoFormPullback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTwoFormPullback.c --json
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:389:2: 'change' tactic failed, pattern
  ((ω c) fun x => 0) = 0
is not definitionally equal to target
  (pullbackDifferentialForm (fun x => c) ω x) v = 0 v
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:411:50: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
error: Lean exited with code 1
✖ [6756/6767] Building CRPCRD.FiniteHolonomyFeedback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHolonomyFeedback.c --json
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:177:4: type mismatch, term
  hinc
after simplification has type
  discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) 0)
        start vertices =
    τ * discretePathIntegral (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) start vertices : Prop
but is expected to have type
  discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral A₀ start vertices =
    τ * discretePathIntegral (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) start vertices : Prop
error: Lean exited with code 1
✖ [6757/6767] Building CRPCRD.GeneralSymmetricImplicitConnection
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralSymmetricImplicitConnection.c --json
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:226:4: linarith failed to find a contradiction
case a
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
κ₀ τ : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
dx dy : E
hrel : dx = dy + τ • K dy
hself : inner dy dy = ‖dy‖ ^ 2
hk : κ₀ * ‖dy‖ ^ 2 ≤ inner (K dy) dy
hτk : 0 ≤ τ * κ₀
hscaled : τ * (κ₀ * ‖dy‖ ^ 2) ≤ τ * inner (K dy) dy
a✝ : (1 + τ * κ₀) * ‖dy‖ ^ 2 > ‖dy‖ ^ 2 + (starRingEnd ℝ) τ * inner (K dy) dy
⊢ False failed
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:422:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:427:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:550:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:599:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:709:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:802:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:873:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:880:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:959:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:966:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:1095:16: unused variable `hκ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
✖ [6758/6767] Building CRPCRD.FiniteBranchWeight
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBranchWeight.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBranchWeight.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBranchWeight.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBranchWeight.c --json
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:51:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:106:6: linarith failed to find a contradiction
case mp.fst.h1.h
x : RealPair
h : pairNormSq x = 0
h₁ : x.1 ^ 2 = 0
h₂ : x.2 ^ 2 = 0
a✝ : x.1 < (0, 0).1
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:107:6: linarith failed to find a contradiction
case mp.snd.h1.h
x : RealPair
h : pairNormSq x = 0
h₁ : x.1 ^ 2 = 0
h₂ : x.2 ^ 2 = 0
a✝ : x.2 < (0, 0).2
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:121:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:133:42: unsolved goals
x : RealPair
⊢ x.1 * x.1 + x.2 * x.2 = x.1 ^ 2 + x.2 ^ 2
error: Lean exited with code 1
✖ [6759/6767] Building CRPCRD.CoordinateExteriorDerivative
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.olean -i .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.ilean -c .\.\.lake\build\ir\CRPCRD\CoordinateExteriorDerivative.c --json
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:111:4: type mismatch
  ContinuousLinearMap.precompL ℝ ?m.21412
has type
  (ℝ →L[?m.20772] ?m.20773) →L[?m.20772]
    ?m.20774 →L[?m.20772] ℝ →L[?m.20772] ?m.20775 : Type (max ?u.20770 ?u.20767 ?u.20768)
but is expected to have type
  (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ : Type (max u_2 u_1)
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:147:4: type mismatch
  ContinuousLinearMap.precompL ℝ ?m.27319
has type
  (ℝ →L[?m.26679] ?m.26680) →L[?m.26679]
    ?m.26681 →L[?m.26679] ℝ →L[?m.26679] ?m.26682 : Type (max ?u.26677 ?u.26674 ?u.26675)
but is expected to have type
  (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ : Type (max u_2 u_1)
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:188:67: unsolved goals
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
χ : E → ℝ
x u v : E
hχ : ContDiffAt ℝ 2 χ x
hs : IsSymmSndFDerivAt ℝ χ x
⊢ ((fderiv ℝ (exactRealOneForm χ) x) u) v - ((fderiv ℝ (exactRealOneForm χ) x) v) u = 0
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:226:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ((fderiv ℝ (fderiv ℝ χ) x) u) v
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
A : CoordinateRealOneForm E
χ : E → ℝ
x u v : E
hA : DifferentiableAt ℝ A x
hExact : DifferentiableAt ℝ (exactRealOneForm χ) x
hχ : ContDiffAt ℝ 2 χ x
hs : IsSymmSndFDerivAt ℝ χ x
⊢ ((fderiv ℝ A x) u) v + ((fderiv ℝ (exactRealOneForm χ) x) u) v -
      (((fderiv ℝ A x) v) u + ((fderiv ℝ (exactRealOneForm χ) x) v) u) =
    coordinateExteriorDerivative A x u v
error: Lean exited with code 1
✖ [6761/6767] Building CRPCRD.FiniteNodalDegreeBalance
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalDegreeBalance.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalDegreeBalance.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteNodalDegreeBalance.c --json
error: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:19:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:23:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:33:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:33:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:42:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:42:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:55:4: not a positivity goal
warning: .\.\.\.\CRPCRD\FiniteNodalDegreeBalance.lean:76:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: Lean exited with code 1
⚠ [6762/6767] Built CRPCRD.GeneralGroupTransportPullback
warning: .\.\.\.\CRPCRD\GeneralGroupTransportPullback.lean:41:0: automatically included section variable(s) unused in theorem 'CRPCRD.Omnidirectional.groupPullbackEdgeTransport_comp':
  [Group G]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Group G] in theorem ...
note: this linter can be disabled with `set_option linter.unusedSectionVars false`
✖ [6763/6767] Building CRPCRD.GeneralGroupPathLaws
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralGroupPathLaws.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralGroupPathLaws.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralGroupPathLaws.c --json
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:40:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  discretePathEndpoint (discretePathEndpoint ?start ?vertices) (discretePathReverseVertices ?start ?vertices)
case cons
V : Type u_1
G : Type u_2
inst✝ : Group G
A : GroupEdgeTransport V G
hA : ∀ (x y : V), A y x = (A x y)⁻¹
next : V
rest : List V
ih :
  ∀ (start : V),
    groupPathTransport A (discretePathEndpoint start rest) (discretePathReverseVertices start rest) =
      (groupPathTransport A start rest)⁻¹
start : V
⊢ groupPathTransport A
        (discretePathEndpoint (discretePathEndpoint start (next :: rest)) (discretePathReverseVertices next rest))
        [start] *
      groupPathTransport A (discretePathEndpoint start (next :: rest)) (discretePathReverseVertices next rest) =
    (groupPathTransport A start (next :: rest))⁻¹
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:58:2: unsolved goals
case right.hA
V : Type u_1
G : Type u_2
inst✝ : Group G
A : GroupEdgeTransport V G
hA : ∀ (x y : V), A y x = (A x y)⁻¹
start : V
vertices : List V
⊢ ∀ (x y : V), A y x = A x y ^ (-1)
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:97:71: unsolved goals
case hA
V : Type u_1
G : Type u_2
inst✝ : Group G
A : GroupEdgeTransport V G
hA : ∀ (x y : V), A y x = (A x y)⁻¹
ψ : V → G
start : V
vertices : List V
⊢ ∀ (x y : V), A y x = A x y ^ (-1)
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:125:67: unsolved goals
case hA
V : Type u_1
G : Type u_2
inst✝ : Group G
A : GroupEdgeTransport V G
hA : ∀ (x y : V), A y x = (A x y)⁻¹
ψ : V → G
start : V
vertices : List V
next : V
⊢ ∀ (x y : V), A y x = (A x y)⁻¹
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:136:17: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:136:23: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:138:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:139:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:140:40: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:141:48: unexpected token 'have'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:146:15: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:149:43: unexpected token ':='; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:153:43: unexpected token ':='; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:156:42: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:163:17: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:163:23: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:165:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:166:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:167:40: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:176:29: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:176:35: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:178:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:179:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:181:15: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:192:17: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:192:23: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:193:49: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:195:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:196:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:198:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:199:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:200:40: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\GeneralGroupPathLaws.lean:203:67: unexpected identifier; expected ':'
error: Lean exited with code 1
✖ [6765/6767] Building CRPCRD.GeneralGroupQuadrilateralHolonomy
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralGroupQuadrilateralHolonomy.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralGroupQuadrilateralHolonomy.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralGroupQuadrilateralHolonomy.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralGroupQuadrilateralHolonomy.c --json
error: .\.\.\.\CRPCRD\GeneralGroupQuadrilateralHolonomy.lean:153:2: no goals to be solved
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteSpectralSectors
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteDimensionalIsometryExtension
- CRPCRD.FiniteDimensionalOrthogonalUnit
- CRPCRD.FiniteGeneralDimensionalStabilizer
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteCurvatureEnergy
- CRPCRD.GaugeTransport
- CRPCRD.AbstractRepeatableRecords
- CRPCRD.FinitePointerCommutant
- CRPCRD.FiniteComplexPositiveKernel
- CRPCRD.FiniteBroadcastRecords
- CRPCRD.FiniteCHSHOperator
- CRPCRD.FiniteVectorCalculus
- CRPCRD.FiniteTwoPathInterference
- CRPCRD.FiniteDensityReadout
- CRPCRD.FiniteContinuity
- CRPCRD.ObservationKernel
- CRPCRD.FiniteSimplicialCurvature
- CRPCRD.CrossProduct
- CRPCRD.GeneralTwoFormPullback
- CRPCRD.FiniteHolonomyFeedback
- CRPCRD.GeneralSymmetricImplicitConnection
- CRPCRD.FiniteBranchWeight
- CRPCRD.CoordinateExteriorDerivative
- CRPCRD.FiniteNodalDegreeBalance
- CRPCRD.GeneralGroupPathLaws
- CRPCRD.GeneralGroupQuadrilateralHolonomy
error: build failed