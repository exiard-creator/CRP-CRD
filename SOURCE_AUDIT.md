# SOURCE_AUDIT — 論文定理対応表

## 基準・検証・運用

- **全体ビルド確認済み基準:** commit `989fdf4`。Muse報告では `CRPCRD.FiniteGeneralMixedInstrument` が exit 0・エラー0、全体ビルドも成功。
- **証明の完全性:** Leanソースを対象に検索した範囲で `sorry` / `admit` および独自 `axiom` 宣言はなし。論文・コメント中の語の出現は宣言として数えない。
- **再現手順:** `git checkout 989fdf4` → `lake exe cache get` → `lake build`。
- **運用ルール:** 新しい定理が通っても文章ログを本ファイルへ追記しない。該当する対応表の1行だけを更新する。旧版の詳細作業ログは `SOURCE_AUDIT_LOG.md` に原文のまま保存する。
- **状態の意味:** `証明済み`＝その行に記したLean版の主張がコードに存在し、基準commitの全体ビルドで検証済み。`一部`＝有限モデル・部分結論・追加仮定などに限定。`保留`＝明示的に保留中。`未着手`＝対応するLean定理なし。

## 対応表

| 定理番号 | Leanファイル名・定理名 | 有限版／一般 | 仮定 | 状態 | 論文との差異 |
|---|---|---|---|---|---|
| 全方向 2.2 | FiniteAngularHodgeDegree.lean / indexed_two_form_same_type_iff_three | 有限版 | n≥2、方向添字付き2形式、物理次元 | 一部 | Hodge作用素の構成ではなく次数計算 |
| 全方向 3.1 | PairExchange.lean / pairExchange_square, pairExchange_normSq, pairRotation_compose | 有限版 | 実2成分、交換作用素 | 一部 | ℝ²の座標モデル。半角リフトの選択までは含まない |
| 全方向 3.2 | TwoTurnReturn.lean / halfAngleLift_two_pi, halfAngleLift_four_pi, ordinary_and_frame_two_turn_distinction | 有限版 | 2成分複素スピノル、半角作用 | 一部 | SU(2)→SO(3)の位相的二重被覆・束構成は未形式化 |
| 全方向 3.3 | TwoTurnReturn.lean / halfAngleLift_four_pi | 有限版 | 2成分複素スピノル、半角作用 | 一部 | spin束からの導出・基本群の持ち上げは未形式化 |
| 全方向 3.4 | TwoTurnReturn.lean / spinorReferenceIntensityAt_two_pi_ne_four_pi_iff_pairing_ne_zero, spinorReferenceIntensityAt_two_turn_return | 有限版 | 参照スピノルと交差項 | 証明済み | 有限スピノル強度モデルに限定 |
| 全方向 4.2 | FiniteComplexPureKernel.lean / finiteComplexPureKernel_positive, finiteComplexPureKernel_quadratic_eq_normSq | 有限版 | 有限添字、複素特徴ベクトル | 一部 | rank-one pure kernel。一般正値核・連続積分作用素は別 |
| 全方向 4.3 | FiniteComplexPositiveKernel.lean / finiteWeightedSampleKernel_positive, finiteWeightedSampleKernel_quadratic_eq, finiteWeightedSampleKernel_two_step_quadratic_eq, finiteWeightedSampleKernel_three_step_quadratic_eq, finiteWeightedSampleKernel_list_quadratic_eq, finiteWeightedSamplePositiveKernelChain_trace_eq（未検証） | 有限版 | 有限添字、正値Hermite核、非負重み | 一部 | 二段・三段および任意有限段のサンプリング合成則に加え、任意有限段後のトレースを各座標の重み積で表す有限合成公式。測度収束・連続極限は未形式化 |
| 全方向 4.4 | FiniteOverlapGluing.lean, Cocycle.lean, GeneralCocycleGluing.lean / finiteTransitionCocycle_is_coboundary, triple_overlap_cocycle_from_nonzero_local_value, generalTransitionCocycle_reference_factorization | 一般＋有限版 | 群値遷移、三重コサイクル、必要な非零条件 | 一部 | 開被覆・線束・連続遷移関数の貼り合わせは未構成 |
| 全方向 5.1 | SingleReadout.lean / scalarLinearMap_not_injective_of_finrank_gt_one, singleScalarReadout_not_injective | 一般 | 次元2以上の有限次元ベクトル空間、線形スカラー読出し | 一部 | トレース級作用素上の一般強度写像とは異なる |
| 全方向 6.2 | FiniteMultiviewPromotion.lean / finiteMultiview_normal_equation_unique_minimizer | 有限版 | 有限次元、自己共役正定値情報作用素、正規方程式 | 一部 | 有限最小二乗再構成。視線データ・一般幾何の構成は限定的 |
| 全方向 6.4 | FiniteMultiviewPromotion.lean / finiteMultiview_error_bound_squared, finiteMultiview_normal_equation_exists_unique, finiteMultiview_normal_equation_is_unique_minimizer, finiteMultiviewObjective_coercive_quadratic_growth（未検証） | 有限版 | 有限次元、自己共役情報作用素、正のcoercivity下界、正規方程式 | 一部 | 有限線形再構成の残差誤差評価と一意最小化に加え、任意候補点で目的関数ギャップが再構成誤差の二乗をcoercivity定数で下から評価する有限二次成長評価を形式化。確率的遮蔽モデル全体は未形式化 |
| 全方向 7.1 | FiniteTwoPathInterference.lean / twoPathIntensity_expansion, twoPathPhaseShift_intensity_expansion | 有限版 | 2経路複素振幅、位相シフト | 証明済み | 2経路有限制限に限る |
| 全方向 8.3 | FiniteReferenceRoutedKernel.lean, GeneralTransportedRelationalComparison.lean, GeneralPathTransportedKernel.lean / finiteTransportedRelationalAmplitude_gauge_invariant, groupTransportedRelationalComparison_gauge_invariant, groupPathTransport_gauge_covariant | 一般＋有限版 | 有限経路、群値輸送、端点ゲージ変換 | 一部 | 連続線束・接続1形式・連続ホロノミーは未構成 |
| 全方向 8.4 | — / — | 未形式化 | — | 未着手 | 対応するLean定理なし |
| 全方向 8.5 | FiniteReferenceRoutedKernel.lean / finiteReferenceRoutedKernel_positive, finiteWeightedReferenceRoutedKernel_positive | 有限版 | 有限方向集合、参照経路、単位輸送位相 | 一部 | 参照ファイバーへ移した有限Gram核の正値性。連続束の一般論ではない |
| 全方向 8.6 | — / — | 未形式化 | — | 未着手 | 対応するLean定理なし |
| 全方向 8.7 | — / — | 未形式化 | — | 未着手 | 対応するLean定理なし |
| 全方向 9.1 | FiniteObservationFiberClosure.lean / observationFiber_iff_exactReducedEvolution, observationFiber_iff_exactReducedEvolutionFamily | 一般 | 任意の状態型・読出し写像・進化写像、ファイバー不変性 | 証明済み | 集合論的同値。連続性・線形性は仮定しない |
| 全方向 9.2 | FiniteObservationFiberClosure.lean, ObservationKernel.lean / twoState_prediction_error_lower_bound, twoStatePredictionErrorLowerBound | 一般 | ノルム空間、同一読出しの2状態、任意の決定論的予測器 | 証明済み | 2状態に対する一般ノルム下界 |
| 全方向 9.3 | FiniteDirichlet.lean, FiniteComplexDirichlet.lean / finiteDirectionalDirichletForm_nonneg, finiteComplexRelationalDirichlet_nonneg, equal_intensity_different_relational_dissipation, finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement, finiteComplexRelationalDirichlet_eq_zero_iff_connected_constant, finiteComplexRelationalDirichlet_eq_zero_iff_undirected_connected_constant, finiteComplexRelationalDirichlet_eq_zero_iff_componentwise_constant（未検証） | 有限版 | 有限グラフ、非負辺重み、複素振幅、正結合係数 | 一部 | 有向強連結性を要する既存特徴付けを、辺のいずれかの向きが正ならよい無向支持連結性へ拡張。大域連結性を仮定せず、各連結成分内での零エネルギー振幅一定性を必要十分条件として形式化。球面連続作用素は未形式化 |
| 全方向 9.4 | FiniteSpectralSectors.lean / finiteModeDirichletEnergy_eq_retained_add_tail, finiteModeDiscardedTailEnergy_nonneg, finiteModeCoupling_preserves_spectral_sector, finiteModeRetainedEnergy_heat_eq_iff_no_active_positive_mode, finiteModeRetainedEnergy_heat_spectral_band_bound（未検証）, finiteModeHeatEnergy_loss_eq_retained_add_discarded（未検証） | 有限版 | 有限モード、対角固有値、有限選択モード、保持スペクトル帯の上下界 | 一部 | 有限熱発展における保持モードエネルギーの等号条件、選択モードだけに課すスペクトル帯の二側指数評価、および全エネルギー減少量の保持・破棄セクターへの厳密分解と各減少量の非負性まで形式化。球面調和関数・Funk–Hecke作用素・連続スペクトル定理は未構成 |
| 全方向 9.5 | FiniteSpectralSectors.lean / finiteModeCoupling_commutes_cutoff_iff_no_cross_terms, finiteModeHeatEvolution_commutes_cutoff, finiteModeCoupling_commutes_heatEvolution_iff_block_diagonal（未検証） | 有限版 | 有限モード、任意実固有値・実結合行列、全時刻・全減衰係数での熱発展との可換性 | 一部 | 有限モード切断の自律性に加え、対角熱半群との全パラメータ可換性と異なる固有値間の結合消失の必要十分条件を形式化。縮退固有空間内の結合は許容。連続角度進化は未形式化 |
| 全方向 9.6 | AnisotropicMemoryEstimate.lean / anisotropicMemoryKernel_norm_bound, anisotropicInitialForcing_norm_bound, anisotropicMemoryResponse_finite_bound | 一般 | ノルム上界、結合ブロック・未解決伝播の有界性 | 一部 | 有限離散累積評価。連続時間の積分核ではない |
| 全方向 10.1 | FiniteBlockMemory.lean / finiteBlock_resolved_exact_memory, finiteResolvedMemory_eq_finite_convolution, finiteNonautonomousVectorResolvedMemory_eq_finite_convolution, finiteNonautonomousVectorResolvedMemory_prefix_ext, finiteNonautonomousResolvedPropagator_compose_horizons, finiteNonautonomousVectorResolvedMemory_split_at_horizon（未検証） | 有限版 | 有限ブロック線形発展、初期未解決成分、時変係数行列 | 一部 | 有限離散メモリ畳み込みに加え、時変係数下の因果性・時間順伝播の二時点合成・任意区間分割則を形式化。連続Mori–Zwanzig式ではない |
| 全方向 10.2 | — / — | 未形式化 | — | 未着手 | 方向・時間の二重積分核に対応するLean定理なし |
| 全方向 10.3 | FiniteNonlinearMemory.lean / finiteNonlinearTrajectory_memory_decomposition, finiteNonlinearUnresolved_uniform_sensitivity, finiteNonlinearUnresolved_finite_horizon_sensitivity, finiteNonlinearUnresolved_finite_horizon_sensitivity_varying_input, finiteNonlinearUnresolved_varying_coefficients_error_bound_explicit, finiteNonlinearUnresolvedErrorEnvelope_split_at_horizon（未検証）, finiteNonlinearUnresolvedErrorEnvelope_mono_of_input_bound（未検証） | 有限版 | 有限時間列、過去履歴依存、時変係数・入力誤差包絡 | 一部 | 連続Volterra方程式とFréchet微分核は未形式化。有限離散版では時変係数下の誤差包絡を任意区間で厳密分割し、初期誤差と各時刻の入力誤差の伝播を分離。さらに非負の伝播係数・入力ゲインのもとで、初期誤差上界と入力誤差包絡に関する単調性を形式化 |
| 全方向 10.4 | FiniteReturnEnergyLedger.lean / finiteResolvedReturnWork_eq_unresolved_energy_change, finiteResolvedReturnWork_nonpos_of_unresolved_energy_nondecreasing | 有限版 | 直交分解、全エネルギー収支、初期未解決成分条件 | 一部 | 有限直交エネルギー台帳。Navier–Stokes PDE解は未形式化 |
| 全方向 11.1 | FiniteUnitaryFeedback.lean, FiniteVectorConnectionFeedback.lean, FiniteVectorKernelConnectionDynamics.lean / finiteKernelConnectionEvolution_preserves_positivity, finiteKernelConnectionEvolution_preserves_trace, finiteVectorKernelConnectionEvolution_uniform_bound | 有限版 | 有限次元密度行列、離散更新、減衰係数・読出し上界 | 一部 | 離散有限次元の不変性・上界。連続trace-class ODEの大域適切性は未形式化 |
| 全方向 11.2 | FinitePullbackConnection.lean, GeneralGroupTransportPullback.lean, GeneralOneFormPullback.lean, GeneralTwoFormPullback.lean / discretePullbackConnection_gauge, discretePathIntegral_pullback, pullbackOneForm_gauge_shift, pullbackTwoForm_comp | 一般＋有限版 | 微分可能写像、Fréchet微分、有限経路輸送 | 一部 | 1形式・2形式の引戻しはあるが曲率・ホロノミー積分の全体等式は未完 |
| 全方向 12.2 | TypedGlobalUpdate.lean, TypedLocalToGlobalClosure.lean, FinitePairwiseKernelCounterexample.lean, FinitePairwiseCocycleCounterexample.lean / typedGlobalUpdate_closed, step_covariant | 有限版＋型抽象 | 更新写像の型整合、有限点対反例 | 一部 | 大域閉包の必要条件・反例と型構造。物理的閉包写像の構成は未完 |
| 全方向 14.1 | FiniteFactorialPhaseContrast.lean / finiteFactorialPhase_contrast, finiteDoubleOddContrast_eq_doubleOddPart | 有限版 | 4条件の準備符号・ループ向き・残差 | 証明済み | 有限4セルdouble-odd contrastモデル |
| 全方向 15.1 | TypedGlobalUpdate.lean, FiniteUnitaryFeedback.lean / typedGlobalUpdate_closed, finiteKernelConnectionEvolution_preserves_positivity | 有限版＋型抽象 | 更新写像の合成型、有限状態の不変性 | 一部 | 閉kernel-connection flow全体の連続時間構成は未形式化 |
| 三次元閉包 4.8 | ComplementaryZeroReadout.lean / complementaryPair_readout_zero, complementaryPairReadout_eq_zero_iff | 有限版 | 実2成分の非零相補ペア、和読出し | 証明済み | 有限2成分モデル |
| 三次元閉包 4.9 | ComplementaryZeroReadout.lean / complementaryPairReadout_not_injective, nonzero_complementary_pair_zero_readout | 有限版 | 実2成分相補ペア、スカラー読出し | 証明済み | 有限2成分モデル |
| 三次元閉包 6.2 | ObservationKernel.lean, FiniteObservationFiberClosure.lean / futureReadout_test, invariantKernel_iff_futureReadouts_zero, observationFiber_iff_exactReducedEvolution | 一般 | 状態写像・読出し写像・時間進化、ファイバー条件 | 証明済み | 集合論的必要十分条件。物理的進化の存在は仮定 |
| 三次元閉包 6.3 | ObservationKernel.lean / invariantKernel_hides_future_readout, sameFiber_future_separation | 一般 | 線形写像、核の不変性、将来読出し | 証明済み | 線形写像モデルの核条件 |
| 三次元閉包 7.2 | PairExchange.lean / pairExchange_square, pairExchange_normSq | 有限版 | 実2成分、交換作用素 | 証明済み | ℝ²の座標モデル |
| 三次元閉包 7.3 | PairExchange.lean / skew2_generator_is_pair_exchange, skew2_generator_parameter_unique | 有限版 | 実2×2反対称生成子、ノルム保存 | 一部 | 有限2×2行列の分類。一般Hilbert空間上の連続生成子は未形式化 |
| 三次元閉包 7.4 | PairExchange.lean / pairExchangeFlow_add, pairExchangeFlow_normSq | 有限版 | 実2成分、三角関数による連続パラメータ流 | 証明済み | ℝ²の交換流モデル |
| 三次元閉包 8.2 | FiniteGeneratorFactorization.lean / finiteSpatialGenerator_factorization, finiteSpatialGenerator_unique | 有限版 | 有限実行列、直交複素構造・反対称性・交換条件 | 一部 | 有界作用素の定義域不変性・一般Hilbert空間は未形式化 |
| 三次元閉包 8.3 | — / — | 未形式化 | — | 未着手 | 複素一次場方程式の一般導出に対応するLean定理なし |
| 三次元閉包 8.5 | — / — | 未形式化 | — | 未着手 | 平面波位相の一般導出に対応するLean定理なし |
| 三次元閉包 8.6 | — / — | 未形式化 | — | 未着手 | 線形分散からの波動方程式導出は未形式化 |
| 三次元閉包 8.8 | — / — | 未形式化 | — | 未着手 | Stoneの定理・強連続ユニタリ群は未形式化 |
| 三次元閉包 8.10 | — / — | 未形式化 | — | 未着手 | 2階局所生成子のEuclid選択は未形式化 |
| 三次元閉包 8.11 | — / — | 未形式化 | — | 未着手 | Galilei共変性による運動係数決定は未形式化 |
| 三次元閉包 8.13 | FiniteBranchWeight.lean / finitePairQuadratic_rotationInvariant_eq_normSq | 有限版 | 実2成分、回転不変・正規化二次形式 | 証明済み | 有限ペア平面上の二次形式 |
| 三次元閉包 8.14 | FiniteDimensionalBranchWeightQuadratic.lean, AbstractBranchWeightQuadratic.lean, FiniteBranchWeight.lean / finitePairInner_polarization, finitePairInner_lagrange_identity | 有限版＋一般代数 | 二次性・加法性・回転不変性など | 一部 | 有限二次形式・分極は証明済み。一般Hilbert空間のBorn公理全体ではない |
| 三次元閉包 8.17 | FiniteDensityAffineReadoutEffect.lean, FiniteAffineQuantumReadout.lean / finiteDensityDomainAffineReadout_theorem_817, finiteAffineReadoutEffect_posSemidef | 有限版 | 有限次元密度状態、アフィン性・正値性 | 証明済み | 有限次元の効果表現 |
| 三次元閉包 8.18 | FiniteDensityAffineReadoutPOVM.lean, FiniteGeneralQuantumMeasurement.lean / finiteDensityDomainAffineReadouts_toFiniteGeneralPOVM, finiteGeneralPOVMReadout_sum | 有限版 | 有限個の正規化アフィン読出し、正効果 | 証明済み | 有限次元POVM構成 |
| 三次元閉包 8.19 | FiniteGeneralNaimarkIsometry.lean / finiteGeneralNaimarkLinearIsometry, finiteGeneralNaimarkUnitary_compression | 有限版 | 有限次元POVM・有限補助空間 | 証明済み | 有限次元Naimark実現 |
| 三次元閉包 8.20 | FiniteGeneralKrausInstrument.lean, FiniteGeneralMixedInstrument.lean, FiniteGeneralNaimarkIsometry.lean / finiteGeneralKrausInstrumentCompose_joint_event_probability_eq_effectTrace, finiteGeneralMixedOutcomeProbability_two_stage_chain_rule, finiteGeneralMixedOutcomeProbability_three_stage_chain_rule, finiteGeneralMixedOutcomeProbability_four_stage_chain_rule, finiteGeneralPOVMLudersChannel_seven_stage_compose_eq_product_kraus, finiteGeneralPOVMLudersChannel_eight_stage_compose_eq_product_kraus, finiteGeneralPOVMLudersChannel_nine_stage_compose_eq_product_kraus, finiteGeneralSelectiveMatrix_seven_stage_finite_event_compose, finiteGeneralSelectiveMatrix_eight_stage_finite_event_compose, finiteGeneralSelectiveMatrix_nine_stage_finite_event_compose, finiteGeneralMixedOutcomeWeight_seven_stage_sdiff_additivity_arbitrary_matrix, finiteGeneralMixedOutcomeWeight_eight_stage_sdiff_additivity_arbitrary_matrix, finiteGeneralMixedOutcomeWeight_eight_stage_last_event_mono_arbitrary_posSemidef, finiteGeneralMixedOutcomeWeight_nine_stage_sdiff_additivity_arbitrary_matrix | 有限版 | 有限型・有限一般POVM/Kraus演算子・有限イベント・必要に応じ任意行列/正半定値入力 | 一部 | 段階数違いは本行に統合。有限逐次instrumentの合成・周辺化・トレース双対性はあるが、連続一般理論ではない |
| 三次元閉包 8.21 | FiniteDecoherence.lean, FiniteMultiBranchDecoherence.lean / finiteReducedOffDiagonal_eq_zero_of_orthogonal, finiteReducedOffDiagonal_abs_le, finiteMultiBranchReducedKernel_posSemidef, finiteMultiBranchReducedEntry_eq_zero_iff_overlap_eq_zero, finiteMultiBranch_all_offDiagonal_zero_iff_populated_records_pairwise_orthogonal（未検証） | 有限版 | 有限枝、系・装置状態の内積、非零枝振幅、記録状態の相互直交性 | 一部 | 有限部分トレースと重なり減衰モデル |
| 三次元閉包 8.22 | FinitePointerCommutant.lean / finitePointerProjector_commutes_iff_invariant, finitePointerProjector_commutation_eliminates_cross_sector_blocks | 有限版 | 有限次元行列、冪等射影、生成子との可換性 | 保留 | 有限射影の像・核不変性と可換性まで。連続ユニタリ群・スペクトルによるポインター分類は保留 |
| 三次元閉包 8.23 | FiniteProductPointerCoupling.lean, FiniteControlledInteractionExponential.lean / finiteProductPointer_idempotent_commutant_coordinate_classification, finiteControlledInteraction_exponential_eq_blockPropagator | 有限版 | 有限積結合、対角ポインター、有限次元Hamiltonian | 一部 | 有限次元制御発展のみ。一般の相互作用スペクトル分類は未完 |
| 三次元閉包 8.24 | FinitePointerCommutant.lean, FiniteDecoherence.lean / finitePointerProjector_complete_commuting_family_block_decomposition, finiteReducedOffDiagonal_eq_zero_of_orthogonal | 有限版 | 有限射影族、直交性・可換性 | 一部 | 有限ブロック分解と直交時のコヒーレンス消失 |
| 三次元閉包 8.26 | FiniteRepeatableRecords.lean / finiteRepeatableRecord_orthogonal_general | 有限版 | 有限純状態・ユニタリ相互作用・識別可能記録 | 証明済み | 有限次元記録モデル |
| 三次元閉包 8.28 | FiniteBroadcastRecords.lean / finiteBroadcastReducedCoherence_eq_zero_of_fragment_orthogonal, finiteBroadcastPointerProjector_complete, finiteBroadcastReducedCoherence_eq_zero_iff_some_fragment_orthogonal, finiteBroadcast_allOffDiagonal_zero_iff_each_populated_pair_separated（未検証）, finiteBroadcastReducedCoherence_norm_le_amplitude_product（未検証）, finiteBroadcastReducedCoherence_totalDiagonalTrace_eq_one（未検証） | 有限版 | 有限枝・有限断片、非零枝振幅、複素記録重なり積 | 一部 | 各 populated 枝対ごとに少なくとも1断片が直交記録を持つことと全非対角コヒーレンス消失の同値、および各断片の記録重なりがノルム1以下の場合の残留コヒーレンス上界、および枝振幅・記録自己重なりの正規化条件下での縮約後対角トレース保存。操作的客観性の連続一般論は未形式化 |
| 三次元閉包 8.29 | FinitePureBranchingBroadcast.lean / finitePureBranching_partialTrace_eq_spectrumBroadcast, finiteMixedBranching_partialTrace_eq_spectrumBroadcast, finiteUnrestrictedMixedBranching_partialTrace_eq_mixture, finiteUnrestrictedMixedBranchingGlobalMatrix_densityState（未検証） | 有限版 | 有限枝・有限環境・有限混合添字、各成分の正規化振幅・記録、直交破棄記録、非負かつ正規化された混合重み | 一部 | 共通保持記録を要求しない有限古典混合について、全体系の密度状態性まで形式化。連続・無限次元のスペクトル放送は未形式化 |
| 三次元閉包 8.33 | — / — | 未形式化 | — | 未着手 | 対応するLean定理なし |
| 三次元閉包 9.3 | FiniteComplexPureKernel.lean, FiniteDiagonalDephasing.lean / finiteComplexPureKernel_pairwise_eq_support, finiteDiagonalReduction_offDiagonal, finiteDiagonalReduction_idempotent, finiteDiagonalReduction_eq_iff_diagonal_eq（未検証） | 有限版 | 有限複素振幅・完全dephasing写像 | 一部 | 有限関係行列の保存・対角化、および完全dephasing後の一致と対角成分一致の同値。一般の量子チャネル分類ではない |
| 三次元閉包 9.4 | FinitePureStateRay.lean / finiteComplexPureKernel_pairwise_eq_iff_commonPhase | 有限版 | 有限複素ベクトル、少なくとも一方が非零 | 証明済み | 有限座標でのray再構成 |
| 三次元閉包 9.7 | FiniteDiagonalDephasing.lean / finiteDiagonalReduction_idempotent, finiteDiagonalReduction_not_injective_on_pureKernels | 有限版 | 有限次元行列、対角dephasing | 一部 | 有限dephasingの不可逆性。一般作用素空間の圧縮論ではない |
| 三次元閉包 9.9 | TypedLocalToGlobalClosure.lean, TypedGlobalUpdate.lean / step_covariant, typedGlobalUpdate_closed | 一般型抽象 | 状態型・昇格写像・埋込み・進化写像の型整合 | 一部 | 型整合・共変合成のみ。物理的closure mapの存在は未構成 |
| 三次元閉包 10.1 | — / — | 未形式化 | — | 未着手 | Robertson–Schrödinger不等式の一般証明に対応するLean定理なし |
| 三次元閉包 10.2 | — / — | 未形式化 | — | 未着手 | 正準不確定性との一般両立系は未形式化 |
| 三次元閉包 10.3 | FiniteCCRObstruction.lean / finiteMatrix_canonical_commutator_impossible | 有限版 | 有限次元行列、有限トレース | 一部 | 有限次元での正準交換関係の不可能性のみ。平行移動共変性からの導出ではない |
| 三次元閉包 10.4 | FiniteCanonicalUncertainty.lean / finiteNoSimultaneousSharpness_of_commutator_scalar | 有限版 | 有限次元、交換子が非零スカラー恒等作用 | 一部 | 同時鋭さの有限次元障害 |
| 三次元閉包 10.7 | FiniteFisherInformation.lean / finiteMomentumVariance_decomposition, finiteMomentumVariance_ge_amplitudeFisher, finiteCramerRao_positionVariance_mul_fisher_ge_one | 有限版 | 有限確率分布・正の重み・有限モーメント | 一部 | 有限Fisher情報・分散評価。連続密度の全主張ではない |
| 三次元閉包 11.1 | FiniteHermitianReadoutComplexification.lean, FiniteHermitianRealLinearReadout.lean / finiteHermitianComplexifiedReadout_add, finiteHermitianRealLinearReadout_eq_on_density | 有限版 | 有限Hermitian行列、実線形読出し | 一部 | 有限行列の位相四分成分表現 |
| 三次元閉包 12.2 | FiniteGraphSchrodingerPropagation.lean, FiniteHermitianCurrent.lean / finiteWeightedGraphP123_totalPairWeightDerivative_zero, finiteQuantumTotalDensityDerivative_zero | 有限版 | 有限グラフ、Hermitian結合行列 | 証明済み | 有限グラフ上の総ペア重み保存 |
| 三次元閉包 12.3 | FiniteGraphSchrodingerPropagation.lean, FiniteContinuity.lean, FiniteHermitianCurrent.lean / finiteWeightedGraphP123_regionBalance, finiteDensityDerivative_sum_eq_neg_cutFlux, finiteQuantumDensityRate_eq_neg_boundaryFlux | 有限版 | 有限グラフ、反対称辺電流、有限頂点領域 | 証明済み | 有限グラフ局所収支・境界流束 |
| 三次元閉包 12.4 | FiniteGraphSchrodingerPropagation.lean / finiteGraphP124_firstPossibleTransferOrder, finiteGraphP124_matrixPower_eq_zero_below_distance | 有限版 | 有限グラフ、自己共役生成子、グラフ距離 | 一部 | 有限グラフの到達次数・指数展開尾部評価 |
| 三次元閉包 12.5 | — / — | 未形式化 | — | 未着手 | 正則格子から連続Laplace作用素への誤差評価は未形式化 |
| 三次元閉包 12.8 | — / — | 未形式化 | — | 未着手 | 振幅ゼロでの連続位相未定義性に対応するLean定理なし |
| 三次元閉包 13.1 | FiniteAlternatingPairFactorizationGeneral.lean / alternatingPairFactorN_existsUnique, alternatingPairFactorN_unique | 一般 | 実ベクトル空間、双線形・交代写像 | 証明済み | 一般代数の普遍性。外積空間の解析的構成は有限座標表現 |
| 三次元閉包 13.4 | FiniteThreeDimensionalBivectorClassification.lean, FiniteTwoDimensionalReturn.lean, FiniteGeneralDimensionalStabilizer.lean, GeneralHodgeDegree.lean / equivariant_bivector3_map_is_scalar_hodge_of_proper_rotations, finiteDimensional_alternating_equivariant_return_eq_zero_2, coordinate_stabilizer_equivariant_bilinear_return_vanishes | 有限版＋一般次数計算 | 有限次元座標、回転共変性、Hodge次数 | 一部 | 2・4・一般n次元の有限安定化群部分。任意内積空間の自然性分類全体は未完 |
| 三次元閉包 13.7 | SpatialClosure.lean, GeneralHodgeDegree.lean / sameTypeHodgeClosure_iff_threeDimensions, hodge_two_form_same_type_iff_three_dimensional | 一般次数計算 | n≥2、2形式のHodge補次数 | 一部 | 次数の算術的帰結のみ。Hodge星作用素そのものは未構成 |
| 三次元閉包 13.9 | CrossProduct.lean, LinearIndependence.lean, AbstractIndependence.lean / cross3_is_nonzero_and_orthogonal, finrank_span_tripleFamily3_of_pairIndependent3, proposition13_9_coordinate_model | 有限版 | ℝ³、入力2ベクトルの線形独立性 | 証明済み | 標準座標外積の非退化性 |
| 三次元閉包 13.10 | CrossProduct.lean / cross3_eq_zero_iff_parallel, cross3_ne_zero_of_independent_pair | 有限版 | ℝ³、2ベクトル | 証明済み | 標準座標外積での退化同値 |
| 三次元閉包 13.11 | CrossProduct.lean / repeated_cross_products_stay_in_span, cross3_left_mem_span, cross3_right_mem_span | 有限版 | ℝ³、外積の反復 | 証明済み | 標準座標外積の反復閉包 |
| 三次元閉包 14.1 | FiniteStereoDisparity.lean / stereoDisparityAfterExchange_eq_neg, stereoDisparity_doubleExchange | 有限版 | 整流ピンホールモデル、f・B・Z | 証明済み | 有限座標ステレオモデル |
| 三次元閉包 15.1 | FiniteTwoPathInterference.lean / darkFringeState_readout_eq_zero, darkFringeState_components_ne_zero | 有限版 | 2経路、等振幅反対位相、A>0 | 証明済み | 2経路複素振幅モデル |
| 三次元閉包 15.3 | FiniteTwoPathInterference.lean / darkFringeState_shifted_readout_angle_ne_zero_iff_not_integer_turns, darkFringeState_shifted_intensity_angle | 有限版 | 2経路、単位位相シフト | 証明済み | 有限2経路位相回復モデル |
| 三次元閉包 16.1 | FiniteTensorCompositionUniversalProperty.lean, FiniteTensorCoordinates.lean / finiteTensorCompositionExtension_unique, finitePureTensorInner_factorizes | 有限版 | 有限次元複素振幅空間、双線形合成 | 一部 | 有限テンソル基底の普遍性。一般Hilbertテンソル積の構成全体ではない |
| 三次元閉包 16.3 | FiniteProjectorRangeOrthogonality.lean / finiteCoordinateProjector_comp_eq_zero_iff_ranges_orthogonal, finiteCoordinateProjector_complement_weight_add | 有限版 | 有限次元直交射影 | 証明済み | 有限座標射影族 |
| 三次元閉包 16.4 | FiniteQubitPauliDirection.lean / finiteQubitPauliDirection_existsUnique | 有限版 | 2×2 Hermitian、trace zero、involution | 証明済み | 有限2準位Pauli方向分類 |
| 三次元閉包 16.5 | SingletUniqueness.lean, FiniteQubitTensorSU2Action.lean / common_three_spin_kernel_eq_singlet_line, finiteQubitStandardPairingSinglet_invariant | 有限版 | 2量子ビット、3生成子共通核 | 一部 | SU(2)全作用に対する全域一意性ではなく生成子核・有限作用 |
| 三次元閉包 16.6 | SingletCorrelation.lean, FiniteSingletProbabilities.lean / singletPauliExpectation_eq_neg_dot3, singletBinaryJointProbability_correlation, singletBinaryJointProbability_nonneg, singletBinaryJointProbability_first_marginal, singletBinaryJointProbability_second_marginal | 有限版 | 2量子ビットシングレット、単位測定方向 | 証明済み | 有限2量子ビットPauliモデル |
| 三次元閉包 16.7 | BellCHSH.lean, FiniteCHSHOperator.lean / chsh_deterministic_abs_eq_two, chsh_local_average_abs_le_two, singletPauliCHSH3_abs_le_two_sqrt_two | 有限版 | 二値観測量、単位測定方向、シングレット状態 | 一部 | 特定有限モデルのTsirelson達成。一般作用素ノルム証明は未形式化 |
| 三次元閉包 17.2 | TypedGlobalUpdate.lean, TypedLocalToGlobalClosure.lean / typedGlobalUpdate_closed, step_covariant | 一般型抽象 | 読出し・昇格・再挿入・進化写像の型整合 | 一部 | 写像合成の型・共変性のみ。物理的closure mapの選択は別 |
| 三次元閉包 18.2 | PurePowerClosureAndFermatBoundary.lean / continuousPurePowerClosure_eq_add_rpow | 一般 | x,y≥0、指数n>0 | 証明済み | 実数冪の代数恒等式 |
| 三次元閉包 18.4 | PurePowerClosureAndFermatBoundary.lean / purePowerZeroInsertion | 一般 | x≥0、指数n>0 | 証明済み | 零挿入の自明化を明示する代数命題 |
| 三次元閉包 19.2 | PurePowerClosureAndFermatBoundary.lean / fermat_alone_no_spatial_dimension_upper_bound | 一般 | Fermat方程式の記述と次元パラメータの独立性 | 証明済み | 論理的な非含意の形式化 |
| 三次元閉包 20.2 | FiniteProposition20_2SevenDimensional.lean, FiniteHodgeDegree.lean, Minimality.lean / finiteProposition20_2_seven_dimensional_conditional_exclusion, minimal_hodge_return_excludes_seven | 有限版＋一般次数計算 | 最小プリミティブ条件、n≥2、Hodge補次数 | 一部 | 条件付き次数排除。自然性分類の完全証明ではない |
| 三次元閉包 20.4 | — / — | 未形式化 | — | 未着手 | 対応するLean定理なし |
| 三次元閉包 22.2 | FiniteTransverseShear.lean, FiniteOneCoordinateShear.lean / finiteTransverseShear_log_current, finiteOneCoordinateShear_eq_zero | 有限版 | 有限3次元ベクトル、密度・位相勾配 | 一部 | 勾配候補の有限座標代数のみ |
| 三次元閉包 22.4 | FiniteGaugeCovariantDerivative.lean, FiniteTransverseShear.lean / finiteCovariantDifference_gauge_covariant, finiteTransverseShear_log_current | 有限版 | 有限リンク接続、同時ゲージ変換 | 一部 | 有限差分のゲージ共変性。連続1形式の極座標分解は未形式化 |
| 三次元閉包 22.5 | FiniteGaugeCovariantDerivative.lean / finiteCovariantFieldDerivativeWedge_gauge_invariant, finiteCovariantDifference_gauge_covariant | 有限版 | 有限リンク接続、複素場、単位位相ゲージ変換 | 一部 | 離散リンク変数モデル。多様体上のHodge出力は未構成 |
| 三次元閉包 22.6 | FiniteTransverseShear.lean / finiteTransverseShear_zero_iff_parallel, finiteTransverseShear_degenerate_iff_cs_equality | 有限版 | ℝ³、係数非零、密度・位相勾配 | 証明済み | 有限ベクトル外積の退化条件 |
| 三次元閉包 22.7 | FiniteTransverseShearEvolution.lean / finiteCross3_exact_increment, finiteCross3_firstVariation_split | 有限版 | 有限ベクトル、密度・位相入力の有限変分 | 一部 | 一次変分・二次残差の有限恒等式 |
| 三次元閉包 22.8 | FiniteOneCoordinateShear.lean / finiteOneCoordinateShear_persist, finiteOneCoordinateShear_eq_zero | 有限版 | 2勾配が同一方向に比例する条件 | 証明済み | 有限座標の一方向クラス |
| 三次元閉包 22.9 | FiniteTransverseShearEvolution.lean / finiteCross3_zero_state_source_criterion, finiteCross3_firstVariation_split | 有限版 | 初期shear零、有限変分入力 | 一部 | 有限座標変分展開。PDE時間発展は未形式化 |
| 三次元閉包 22.10 | FiniteOneCoordinateShear.lean / regularNode_direction_properties, regularNode_direction_ne_zero | 有限版 | 実部・虚部勾配の一次独立性 | 一部 | 点ごとの方向代数のみ。正則零点集合の滑らかな部分多様体定理は未形式化 |
| 三次元閉包 22.11 | FiniteShearCreationExample.lean, FiniteTransverseShearCreation.lean / finiteShearCreationRate_eq, gaussianTransverseShearSource_exact | 有限版 | Gaussian密度勾配、V=λxy、非零係数 | 証明済み | 論文の選択点における有限座標計算 |
| 三次元閉包 22.13 | FiniteNodalCreation.lean, FiniteNodalDegreeBalance.lean / quadraticNode_complete_classification, quadraticNode_branches_opposite_orientation | 有限版 | ψₜ=x²−t+iy の標準形 | 一部 | 表示された二分枝正規形のみ。一般節点生成定理ではない |
| 三次元閉包 22.14 | FiniteNodalVelocity.lean / finiteNodalNormalVelocity_unique, finiteNodalVelocity_decomposition | 有限版 | 勾配一次独立、時間微分された2拘束 | 一部 | 点ごとの法線・接線速度代数。滑らかな節点線の存在・輸送は未形式化 |
| 三次元閉包 22.15 | FiniteHermitianCurrent.lean, FiniteContinuity.lean / finiteQuantumDensityRate_eq_neg_boundaryFlux, finiteQuantumTotalDensityDerivative_zero | 有限版 | 有限グラフ、Hermitian結合、反対称辺電流 | 一部 | 離散連続の式。連続共変Schrödinger PDEは未形式化 |
| 三次元閉包 22.16 | FiniteNodalCreation.lean, FiniteNodalDegreeBalance.lean / quadraticNode_branches_opposite_orientation, quadraticNode_pair_jacobian_sum_zero, quadraticNode_pair_jacobian_eq_neg_separation_sq | 有限版 | ψₜ=x²−t+iy の標準形、tの符号条件 | 一部 | 特異点を通る明示族の有限座標分類 |
| 三次元閉包 22.17 | FinitePullbackConnection.lean, FiniteSimplicialCurvature.lean, FiniteWinding.lean / discreteTriangleHolonomy_eq_curvature, discretePathIntegral_append, discreteTetrahedronBoundaryCurvature_eq_zero | 有限版 | 有限経路・単体、辺値反対称性 | 一部 | 離散循環量・曲率。連続Stokes積分は未形式化 |
| 三次元閉包 22.18 | FiniteHermitianCurrent.lean, FiniteContinuity.lean / finiteQuantumDensityRate_eq_neg_boundaryFlux, finiteHermitianCurrent_total_divergence_zero | 有限版 | 有限グラフ、Hermitian Hamiltonian、有限頂点領域 | 一部 | 局所保存則の有限グラフ版 |
| 三次元閉包 22.21 | FiniteUnitaryFeedback.lean, FiniteVectorConnectionFeedback.lean, FiniteVectorKernelConnectionDynamics.lean / finiteKernelConnectionEvolution_preserves_positivity, finiteVectorKernelConnectionEvolution_uniform_bound | 有限版 | 有限次元密度行列、離散フィードバック更新、減衰条件 | 一部 | 連続PDE・ゲージ同変閉系の大域解は未形式化 |
| 三次元閉包 22.22 | FiniteCurvatureEnergy.lean / finiteCurvatureEnergy_explicitEuler_nonincreasing, finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation | 有限版 | 有限内積空間、曲率写像と随伴関係、Euler刻み条件 | 一部 | 有限次元離散エネルギー評価。多様体PDEは未形式化 |
| 三次元閉包 22.23 | FiniteHolonomyFeedback.lean / finiteHolonomyFeedback_closed_rate, finiteHolonomyFeedback_source_reversal | 有限版 | 有限閉路、離散接続、時間アフィン更新 | 一部 | 有限経路の閉路率。連続ホロノミーの微分公式ではない |
| 三次元閉包 24.1 | FiniteVectorCalculus.lean, FiniteWinding.lean / finiteCurl_finiteGradient_eq_zero, finiteVectorDivergence_finiteCurl_eq_zero, finitePhaseIncrementSum_eq_endpoint_difference | 有限版 | 有限差分作用素の可換性、有限位相列 | 一部 | 条件付き三次元閉包定理全体ではなく、離散恒等式の部分形式化 |
| 三次元閉包 24.3 | — / — | 未形式化 | — | 未着手 | 波動・量子拡張の一般系は未形式化 |
| 三次元閉包 24.4 | — / — | 未形式化 | — | 未着手 | 定理の論理的境界に対応するLean定理なし |
