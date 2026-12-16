# Lean ビルドエラー修正記録

## 運用方針

- `error/error.md` に記録された実際のビルド出力を起点に、エラーを一件ずつ追跡する。
- 原論文の該当定義・式・定理とLean側の定義・仮定・証明を照合してから修正する。
- 定理の仮定を削る、結論を弱める、`sorry` / `admit` / 根拠のない公理を使う、または証明を自明化する修正は禁止。
- 修正をコミットしただけでは解決扱いにしない。利用者の次回ローカルビルドでエラーが消えたことを確認して初めて「ビルド確認済み」とする。
- GitHub Actionsは使用しない。

## 基準となる今回のビルド

- 対象: `error/error.md`
- 取得時点のGit blob SHA: `9d96663659664cf79e60ebdd379a9654eb19874a`
- Lean: `leanprover--lean4---v4.19.0`
- ビルド結果: 6767 targets中、以下5モジュールで失敗。全体は `error: build failed`。
- 注意: ここに記すエラーは上記SHAのビルド出力に対する記録。以後のソース変更は、このビルドでは未検証。

## エラー別の追跡記録

### 1. `CRPCRD.FiniteCHSHOperator`

- ビルド位置: 51行付近。
- 実際の診断: `unsolved goals`。残った式には、例えば `A₀ * (A₁ * (B₀ * B₁))` と `A₁ * (A₀ * (B₀ * B₁))` などが含まれていた。
- 現行証明: 展開後に4つの交差可換仮定を `simp_rw` し、`noncomm_ring [hA₀, hA₁, hB₀, hB₁]` を実行。
- 原因の切り分け: 交差可換性の仮定を一度書き換えるだけでは、積の内部に入れ子になったA/B因子の並び替えが全て正規化されていない。残ったゴールは単なる可換環の多項式整理ではなく、A側とB側の因子を相互に交換する関係を必要とする。
- 修正内容: 未修正。交差可換関係を各積の位置で適用する方法を検討し、論文のCHSH二乗恒等式と照合してから編集する。
- 確認状態: 未解決・未修正。

### 2. `CRPCRD.FiniteComplexPureKernel`

- ビルド位置: 170、176、193行付近。
- 実際の診断:
  - 170行: 実数の `Complex.normSq` の総和を複素数へ持ち上げた係数と、複素スカラー作用の係数が一致することをLeanが解決できない。
  - 176行: `(∑ j, ↑(normSq ...)) * ∑ k, ψ k * f k` と `↑(∑ j, normSq ... ) * ∑ j, ψ j * f j` の間に未解決ゴール。
  - 193行: `no goals to be solved`。直前の簡約でゴールが消えた後に追加のタクティクが実行されている。
- 現行証明: `Finset.sum_mul` と `Complex.ofReal_sum` による和の持ち上げ、および因子分解後の関数外延性を使用。
- 原因の切り分け: 総和の添字名の違い自体は本質ではないが、実数値総和の複素数へのキャストと、複素数上のスカラー作用の型が証明中で明示的に揃っていない。また最終段階では `smul` の係数を複素数として明示的に変換する必要がある。
- 修正内容: 未修正。元論文の複素共役の向きと既存の `ψ = conj(Ψ_source)` というパラメータ規約は維持し、実数総和の複素数への写像を明示した証明に整理する。
- 確認状態: 未解決・未修正。

### 3. `CRPCRD.FiniteAlternatingPairFactorization4`

- ビルド位置: 104、138行付近。
- 実際の診断:
  - 104行: `rw [h00, ...]` が `R basis4_0 basis4_0` を目標式内に見つけられない。
  - 138行: `rfl` では `alternatingPairFactor4 R bivector4_01 = R basis4_0 basis4_1` を証明できない。
- 現行証明: 座標展開と `simp only` の後、対角項・反対称項をrewrite。唯一性側では基底二重ベクトルに対する因子写像の値を `rfl` としている。
- 原因の切り分け: 展開・簡約後の式が、rewriteに用いる仮定の左辺と同じ構文になっていない。さらに `bivector4_01` 等の定義は、因子写像の値がそのまま定義展開だけで基底値に簡約される形ではないため、`rfl` は不適切。
- 修正内容: 未修正。基底ベクトルと基底二重ベクトルの定義を確認し、座標ごとの関数外延性または専用の基底評価補題で構成を示す。
- 確認状態: 未解決・未修正。

### 4. `CRPCRD.AbstractBranchWeightEquation`

- ビルド位置: 310–311行。
- 実際の診断: 310行の `NeBot` が unknown identifier。続く311行で `atTop.NeBot` のインスタンス合成に失敗。
- 現行証明: `haveI : NeBot (Filter.atTop : Filter ℕ) := Filter.atTop_neBot`。
- 原因: 型クラス名の名前空間が誤っている。`NeBot` ではなくフィルターの名前空間に属する型クラスを指定する必要がある。
- 修正内容: `NeBot` を `Filter.NeBot` に修正し、フィルターの型クラスを完全修飾した。
- 変更コミット: `52c67ab56ba9a84d2004be5d4a2e9502f01c6dfa`
- 確認状態: ソース修正済み・ローカルビルド未確認。

### 5. `CRPCRD.FiniteDensityReadout`

- ビルド位置: 854–856行。
- 実際の診断: `simp` の後に残る目標は `True ∧ True`。その後の `constructor <;> ring` は、算術等式ではなくTrueの証明に対して実行されて失敗。
- 現行証明: 構造体を場合分けし、変換定義をsimpした後、さらにconstructorとringを実行。
- 原因: `simp` が座標の往復等式を簡約し、既に真となった命題へ変換している。後続タクティクがゴールの形に合っていない。
- 修正内容: `simp [blochBallToHermitianDensity, hermitianDensityToBlochBall]` の後に残していた余分な `constructor <;> ring` を削除した。今回の診断ではsimp後の目標が `True ∧ True` なので、追加のconstructorは不要。
- 変更コミット: `900b3909e326788a4367478c29d358ba8df46960`
- 確認状態: ソース修正済み・ローカルビルド未確認。

## 更新履歴

### 2026-12-13 — 初版作成

- 最新取得した `error/error.md` のSHAと5件のビルド失敗を登録。
- 各エラーの実際の診断と、Leanソース上の原因候補を区別して記載。
- まだ変更を行っていない3件は未修正と明記。修正候補2件もビルド未確認として区別。


## 追加更新 — 2026-12-13

- `AbstractBranchWeightEquation.lean`: 名前空間の誤りを修正（`NeBot` → `Filter.NeBot`）。極限一意性の定理や仮定は変更していない。
- `FiniteDensityReadout.lean`: simp後に残っていた不要なタクティクを削除。座標変換の定義・定理文は変更していない。
- 上記2件はソースに反映済みだが、利用者のローカルビルドでの成功は未確認。
- 残り3件（CHSH、有限複素純粋カーネル、4次元交代ペア因子分解）は、診断とソースの不一致を調べてから修正する。未解決のまま完了扱いにしない。


### 2026-12-13 — 追加の原因分析と修正

#### 原論文との照合

- 三次元閉包論文の Theorem 13.1（印刷ページ34、式(143)–(144)）は、双線形・交代的な関係 (R) が第2外積空間を介して一意に線形因子分解されるという普遍性を述べる。4次元コードはこの主張の座標実現として扱い、任意次元・任意の物理関係へ主張を拡張しない。
- 同論文の Theorem 16.7（印刷ページ39、式(179)–(181)）は、テンソル積上の演算子 (C) に対して (C^2=4I-[A_0,A_1]\otimes[B_0,B_1]) を述べる。Leanモジュールのコメントどおり、現コードはA/B部分代数が可換な単一環内の対応恒等式であり、テンソル積構成やノルム上界までは証明していない。

#### 6. `FiniteCHSHOperator.lean` の修正

- ビルド出力に残った積は、A/B交差因子の順序がB-Aになっていた。
- 目標の交換正規形をA因子の後にB因子が並ぶ形とするため、交差可換仮定を逆向きに適用する必要がある。
- `simp_rw [hA₀B₀.symm, hA₀B₁.symm, hA₁B₀.symm, hA₁B₁.symm]` に変更した。 involution仮定と定理文は変更していない。
- 変更コミット: `f1354d020a58c6ba218efe830c74703860cd424f`
- 状態: ソース修正済み・ローカルビルド未確認。

#### 7. `FiniteAlternatingPairFactorization4.lean` の修正

- 因子写像を展開した後に、内側の双線形写像 `R` に対する `map_add` / `map_smul` が展開されていなかったため、対角評価 `h00` などの書換え対象が現れていなかった。
- 因子写像・wedge・基底を展開する簡約に `map_add` と `map_smul` を追加した。
- 一意性側の6つの基底評価は、定義的等式ではないため `rfl` をやめ、対応する基底ベクトル・基底二重ベクトルの定義を用いた `simp` に置き換えた。
- 変更コミット: `a37ab9c017d4e842bf2089414f7b95022f502c2b` および `33e14d1ab6295a54b966fda028b8bb55dbd63529`
- 状態: ソース修正済み・ローカルビルド未確認。簡約が意図どおり全ての基底評価を展開するか、次回ビルドで確認する。

#### 残件

- `FiniteComplexPureKernel.lean` は未修正。複素数への実数総和の持ち上げと、複素スカラー作用の係数を明示的に一致させる証明を再構成する。
- 上記の4モジュールの編集は、いずれも今回の基準ビルド後の変更であり、成功を確認したものではない。


## 最新ビルド追跡 — 2026-12-14

### 今回受領したビルド

- `error/error.md` のGit blob SHA: `2318f2fac6c38a34c7f275f3e2c4cd8fc9b62827`
- Lean 4.19.0。6767 targetsのビルドが実行された。
- 失敗モジュールは引き続き5件:
  1. `FiniteCHSHOperator`
  2. `FiniteComplexPureKernel`
  3. `FiniteAlternatingPairFactorization4`
  4. `AbstractBranchWeightEquation`
  5. `FiniteDensityReadout`

### 最新ログで判明したこと

- `FiniteCHSHOperator`: 前回追加した `simp_rw` は、今回の展開後の目標では適用箇所がなく `simp made no progress`。書換えが必ず進む前提にしていたのが誤り。
- `FiniteComplexPureKernel`: 実数値の `normSq` 総和を複素数へ持ち上げる箇所で、総和のキャスト同士が一致していない。さらに最終的な関数外延性後にも、実数スカラー作用と複素数乗算の一致が未解決。以前の修正では解決していない。
- `FiniteAlternatingPairFactorization4`: 展開後の右辺には、基底ベクトルの座標関数へ線形写像を適用した形が残り、`h00` 等の `R basis_i basis_i` へ到達していない。単純な `map_add` / `map_smul` だけでは関数としての線形写像の加法・スカラー作用が展開されていなかった。
- `AbstractBranchWeightEquation`: `Filter.NeBot` のローカルインスタンス宣言を置いても `atTop.NeBot` が合成できていない。名前空間だけが原因という前回の診断は不十分だった。
- `FiniteDensityReadout`: 以前の `simp` 単独では、3つの座標往復等式が残る。各座標等式を実数の環計算で個別に証明する必要がある。

### 今回のソース変更（このビルドの後）

- `FiniteCHSHOperator.lean`: 交差可換性の `simp_rw` を `try simp_rw` に変更。簡約が適用されないケースでタクティクが停止しないようにした。代数恒等式そのものは維持。
  - コミット: `8a35d00aeb34b4eafb240775ed0ccc58031940f6`
- `FiniteDensityReadout.lean`: Bloch座標の3つの往復等式を `ring` で個別に証明する形に変更。構造体の妥当性条件や命題は変更していない。
  - コミット: `a7e3a63a64c2681da69d634b6b8907a5465311ef`
- `FiniteComplexPureKernel.lean`: 実数総和の複素数への持ち上げを `Complex.ofReal_sum` の明示的な等式と `congrArg` で示す形に変更。最終段階はスカラー作用を展開してから総和キャストを書き換え、環計算する形に変更。
  - コミット: `99b0719e08e6c589badd7040a81977b0fe71017c`、`f2bfaa1b80c64e9eafb3a7fcd201d874598deb00`
- `FiniteAlternatingPairFactorization4.lean`: 入れ子の線形写像の適用を展開するため `LinearMap.add_apply` と `LinearMap.smul_apply` を追加。
  - コミット: `ab46240d11229c9ffd3f5839406d0337a6d45dee`
- `AbstractBranchWeightEquation.lean`: 今回は追加編集なし。型クラスの根本原因が未特定のため、別の型クラス名へ機械的に置き換えることは避けた。

### 論文との照合

- 三次元閉包論文 Theorem 13.1（印刷ページ34、式(143)–(144)）は、双線形かつ交代的な二入力関係の第2外積空間を介した一意な線形因子分解を述べる。4次元コードの証明は、この有限座標モデルの再構成・一意性に限定する。
- 第二論文 Theorem 16.7（印刷ページ40、式(178)–(181)）は、テンソル積上の量子演算子についてCHSH恒等式と上界を述べる。現行Leanモジュールは可換するA/B部分の単一環モデルの二乗恒等式であり、テンソル積の構成やノルム評価を証明したとは扱わない。

### 状態

今回の4つの修正はソース反映済みだが、ローカルビルド未確認。AbstractBranchWeightEquationは未修正・未解決。次の `error.md` で各変更を個別に再判定する。

## 2026-12-14 更新ビルドの確認

- `error/error.md` の blob SHA: `dc95810963b7cd60ad54e618cca899d1f6fc4039`
- このビルドでは、以前の5モジュールのうち4モジュールは失敗一覧から消え、`CRPCRD.FiniteDensityReadout` だけが失敗している。
- 残った診断は `FiniteDensityReadout.lean:855:4` の「`FiniteBlochBallState` に適用可能な extensionality theorem がない」。
- 原因: 当該構造体に利用可能な ext 定理が定義されていない状態で `ext` を呼んでいた。
- 対応: `ext` を除き、構造体等式を `congr 1` で分解して座標式を `ring` で処理する形に変更。
- 修正コミット: `0431b6a871c76e83e342a571e9ef6ad1a3eca079`
- この修正後のモジュールビルドは未実行。次回の `lake build CRPCRD.FiniteDensityReadout` で確認する。
- 今回のログでは、警告は対象外。README / SOURCE_AUDIT の build pending 表記は全体ビルド成功まで維持する。


### 2026-12-14 — FiniteDensityReadout 個別ビルド成功

- 利用者から、修正コミット `0431b6a871c76e83e342a571e9ef6ad1a3eca079` を含む状態で `lake build CRPCRD.FiniteDensityReadout` が成功したとの報告を受領。
- これにより、直近の5モジュールの失敗対象はすべて個別ビルドで通過したことを確認した。
- `FiniteDensityReadout` の修正は、構造体等式を `congr 1` で分解し、座標等式を環計算で処理するもの。定理文・構造体の条件は変更していない。
- これは個別モジュールの成功確認であり、プロジェクト全体の `lake build` 成功を意味しない。
- 次の確認: プロジェクトルートで `lake build` を実行し、全体ビルド結果を確認する。全体成功までは README / SOURCE_AUDIT の完了表記を変更しない。


## 2026-12-14 — 全体ビルド再確認

- 最新 `error/error.md` のGit blob SHA: `fd415d481a7317285f97299eec0e7e277017e67a`
- 全体ビルド: 6767 targets中で失敗。警告は今回の修正対象外。
- `FiniteDensityReadout` は失敗一覧から消えた。利用者からも `lake build CRPCRD.FiniteDensityReadout` 成功の報告を受領済み。
- ただし、全体ビルドでは次の6モジュールが失敗:
  1. `FiniteCHSHOperator`
  2. `AbstractBranchWeightEquation`
  3. `FiniteComplexPureKernel`
  4. `FiniteDiagonalPOVM`
  5. `FiniteUnitaryFeedback`
  6. `FiniteAlternatingPairFactorization4`

### 今回の診断概要

- `FiniteCHSHOperator`: 51行付近で未解決ゴール。残存式は4つの非可換積 `A₀(A₁(B₀B₁))`、`A₁(A₀(B₀B₁))`、および `B₀,B₁` を逆順にした対応項。現在の `try simp_rw` と `noncomm_ring` では交差可換性を必要な形で使えていない。
- `AbstractBranchWeightEquation`: 311行で `atTop.NeBot` の型クラス合成失敗が継続。前回の `Filter.NeBot` 指定では解決していない。
- `FiniteComplexPureKernel`: 192行の `congrArg` は、総和の積を積の総和へ変換する段階を飛ばしており、期待型と一致しない。176行の総和因子分解と199行のスカラー作用・キャスト変換も未解決。
- `FiniteDiagonalPOVM`: `FiniteHermitianDensity2` が構造体ではなく未解決の型変数として現れ、フィールド記法・構造体リテラル・補題参照が連鎖的に失敗。40行の `finiteHermitianDensity_a_nonneg` も未知識別子。さらに76・82行などに `sorry` 警告が出ているため、未完成の証明を残さない方針に従い、単なるビルド修正だけでなく定義・依存関係と証明の完全性を確認する必要がある。
- `FiniteUnitaryFeedback`: 27行で `Real.cos` を使う定義の実行可能性エラー（noncomputable指定の要否）。74・296行で `FiniteHermitianDensity2` のext定理不在。99行simp no progress、139行 positivity goal不一致、150行 no goals、163行 `mul_le_mul` の不等式仮定型不一致、168行以降に多数の `λ` 構文エラーが連鎖している。構文エラーの先頭を直してから後続診断を再取得する必要がある。
- `FiniteAlternatingPairFactorization4`: 105行で、目標側の基底ベクトルが `![1,0,0,0]` 等へ展開されている一方、仮定 `h00` 等は `basis4_0` 等のままなので rewrite できない。

### 作業上の扱い

- 今回の全体ビルドは失敗。成功扱いにしない。
- 5件から6件に増えたのは、全体ビルドで新たに `FiniteDiagonalPOVM` と `FiniteUnitaryFeedback` が失敗したため。これらを既存5件の修正失敗と混同しない。
- 個別モジュールごとに診断を解消し、各 `lake build CRPCRD.<Module>` の成功を確認してから次へ進む。
- 現時点では、全体ビルド成功前のREADME / SOURCE_AUDITの完了表記変更は行わない。
