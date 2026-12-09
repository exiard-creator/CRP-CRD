# CRP-CRO Lean

Complementary Relational Principle（CRP）および Complementary Relational Oynamics（CRD）に関する論文中の数学的命題を、Lean 4で形式化するプロジェクトです。

## 参照論文

1. **Yoshida, “Complementary Relational Dynamics and Three-Dimensional Closure: From the CRP to Pair Exchange, Phase Flux, and Same-Type Hodge Return” (2026年9月4日)**  
   DOI: [10.5281/zenodo.22313447](https://doi.org/10.5281/zenodo.22313447)

   CRP/CRDの枠組みを定式化し、対の交換、複素構造、量子論と整合する時間発展、測定、および三次元Hodge閉包との条件付きの数学的関係を扱う。空間次元に関する結論は、明示された幾何学的条件と自然性の仮定に基づく条件付きの結果であり、物理空間の存在や次元を無条件に導くものではない。

2. **Yoshida, “Omnidirectional Complementary Relational Dynamics: Sphere-Indexed Kernels, Gauge Transport, Memory, and Two-Turn Return” (2026年9月21日)**  
   DOI：提供されたPDFには記載なし。

   方向で添字付けされた状態と関係カーネルを導入し、ゲージ輸送、ホロノミー、角度方向の縮約、時間メモリ、多視点再構成、カーネル・接続の連成力学、およびSU(2)による二回転帰還を扱う。

## 形式化済みの内容

### 三次元閉包

- `CRPCRD/SpatialClosure.lean` — 定理13.7の次数計算部分。2形式のHodge双対の次数は `n - 2` であり、`n ≥ 2` のもとで1となるのは `n = 3` の場合に限られる。
- `CRPCRD/CrossProduct.lean` — `Fin 3 → ℝ` 上の座標外積、両入力との直交性、2つのベクトル三重積恒等式（式153・154）、および反復外積が元の2ベクトルの張る空間に属すること。
- `CRPCRD/NondegenerateGeneration.lean` — 座標外積が非ゼロであることと、少なくとも1つの2×2座標小行列式が非ゼロであることの同値性。直交性、および入力がゼロまたはスカラー倍の関係にある場合の外積の消失。
- `CRPCRD/ThirdDirection.lean` — 非ゼロ小行列式の条件のもとで、生成された外積が入力2ベクトルの線形結合では表せないこと。命題13.9の証明にある直交性を用いた議論に対応する。
- `CRPCRD/LinearIndependence.lean` — 非ゼロ座標小行列式から入力2ベクトルの係数独立性を導き、さらに `(A, B, A × B)` が3係数による独立性条件を満たすことを証明する。

係数による独立性条件をMathlibの `LinearIndependent` に接続し、
`(A, B, A × B)` を添字付き族として扱う定理を追加した。
`finrank_span_tripleFamily3_of_nonzero_coordinate_minor` により、
この族の張る部分空間の次元が3であることも形式化した。
残る課題は、論文の仮定である「AとBが抽象的に線形独立」から、
現在の座標計算で用いている「非ゼロの座標小行列式が存在する」
という条件への橋渡しである。

### その他の結果

- `CRPCRD/Minimality.lean` — 命題20.2で用いられるHodge次数の帰結。定理13.1・13.4の原始構造を追加しない自然性分類、および命題20.2全体は形式化していない。
- `CRPCRD/FinitePureKernel.lean` — 命題4.2に関連する有限実数値の場合の部分的な代数。二乗形式によるスカラー量の非負性と、定義された有限作用素の値域が状態ベクトルの張る空間に含まれること。
- `CRPCRD/Cocycle.lean` — 命題4.4に関連するスカラー量の帰結。局所値が非ゼロであることと代表元に関する等式から、遷移スカラーの積に関する関係を導く。

## 既知の論文上・形式化上の制約

命題4.2の複素関係カーネルは
`Ψ(Ω) Ψ(Ω')` と記載されている一方、同じ箇所の非負性の証明では絶対値の二乗に相当する恒等式が用いられている。一般の複素数値状態では、共役因子または別の規約がなければ、印刷された式とその恒等式は一致しない。この形式化では原文の式を黙って変更せず、現在の結果を有限実数値の場合に限定している。

定理24.1の条件付き結論全体、自然性に関する分類定理、CRDの大域的力学、連続的な関係カーネルと接続の理論、命題4.4の線束構成全体は、まだ形式化されていない。

## 検証状況

Lean 4：`v4.19.0`  
Mathlib：`v4.19.0`

リポジトリ全体に対するLean/Lakeのビルド検証は未実施であり、コンパイル成功は確認されていない。

形式証明が保証するのは、形式化された仮定のもとでの数学的命題であり、それだけで物理的解釈や実験的妥当性が確立されるわけではない。

## 詳細な照合記録

各命題とLean実装の対応、および未形式化部分については [SOURCE_AUDIT.md](SOURCE_AUDIT.md) を参照。
