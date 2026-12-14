# 第二版と Lean の対応表

[第二版 PDF](output/pdf/vojta-gvf-2.pdf) ・ [編集と組版](README.md) ・ [Lean の検査手順](../../LEAN.md#実行方法) ・ [検査する宣言の一覧](../../VojtaGVF.lean)

表の左端は PDF と編集元です。右端の宣言名を開くと、対応する定義・補題・定理の行へ移れます。**OAI** は OpenAI の実装で、他はこのディレクトリの実装です。Lean への相対リンクはリポジトリで使えます。配布用 ZIP には Lean のソースを入れていません。

[共通の記号と規約](output/pdf/vojta-gvf-2.pdf#page=3) ・ [補篇の記号](output/pdf/vojta-gvf-2.pdf#page=53) ・ [短い基底を探す理由](output/pdf/vojta-gvf-2.pdf#page=5)

## どの定理を確かめるか

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [主定理 (V)　p.1](output/pdf/vojta-gvf-2.pdf#page=1) ／ [TeX](tex/00-intro.tex#L15) | 最小定義体、垂直成分を許す境界、例外集合と高さの選択順 | [`vojta`](../../VojtaGVF.lean#L75) ・ [`main`](../../VojtaGVF/BoundaryModel.lean#L219) |
| [§2.3　p.10](output/pdf/vojta-gvf-2.pdf#page=10) ／ [TeX](tex/02a-adelic-limit.tex#L1) | 一つの測度で高さと切断計数を測る | [`degeneration`](../../VojtaGVF.lean#L103) ・ [`formula`](../../VojtaGVF/Adelic.lean#L165) |
| [定理 3.1　p.14](output/pdf/vojta-gvf-2.pdf#page=14) ／ [TeX](tex/03-avoid.tex#L21) | 小さい係数の体上で独立な点と動く標点 | [`joint`](../../VojtaGVF.lean#L135) ・ [`joint_projective`](../../VojtaGVF/ProjectiveMarks.lean#L156) |

初版の番号から探す場合は [LEAN.md の索引](../../LEAN.md#原稿の番号から証明を探す) を使えます。

## §§1–5　固定三標点から対数ヤコビアンまで

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [§1.1　p.6](output/pdf/vojta-gvf-2.pdf#page=6) ／ [TeX](tex/01-limit.tex#L5) | 一般的な反例列と高さの尺度 | [`countersequence`](../../VojtaGVF/Atlas.lean#L238) ・ [`bound_of_generic`](../../VojtaGVF/Atlas.lean#L256) |
| [§1　p.7](output/pdf/vojta-gvf-2.pdf#page=7) ／ [TeX](tex/01-limit.tex#L88) | 列の等号と各場所のノルムの等号を区別する | [`gvf`](../../VojtaGVF/Adelic.lean#L375) ・ [`heights`](../../VojtaGVF/Adelic.lean#L501) |
| [§2　p.9](output/pdf/vojta-gvf-2.pdf#page=9) ／ [TeX](tex/02-count.tex#L1) | 有界直積、素点のスペクトル | [`Restricted`](../../VojtaGVF/Adelic.lean#L26) ・ [`sectionSpectrum`](../../VojtaGVF/FibreAlgebra.lean#L195) |
| [§2.5　p.12](output/pdf/vojta-gvf-2.pdf#page=12) ／ [TeX](tex/02b-value-group.tex#L1) | 完備剰余体の値群と切断の一段 | [`gamma`](../../VojtaGVF/Residue.lean#L147) ・ [`gamma_limit`](../../VojtaGVF/Residue.lean#L238) ・ [`gamma_top_iff`](../../VojtaGVF/Residue.lean#L278) |
| [§3.1　p.14](output/pdf/vojta-gvf-2.pdf#page=14) ／ [TeX](tex/03-avoid.tex#L58) | 小さい係数による関係を有限次数ごとに調べる | [`NoRelation`](../../VojtaGVF/Independence.lean#L27) ・ [`independent_iff`](../../VojtaGVF/Independence.lean#L349) |
| [定理 3.3　p.15](output/pdf/vojta-gvf-2.pdf#page=15) ／ [TeX](tex/03-avoid.tex#L97) | 固定三標点の算術入力。主証明では有理数の場合を使う | OAI [`JointRadicalBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean#L38) ・ OAI [`jointRadicalBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L27) |
| [§3.3　p.15](output/pdf/vojta-gvf-2.pdf#page=15) ／ [TeX](tex/03-avoid.tex#L131) | 高々指定次数の全ての関係を避ける | [`transcendental`](../../VojtaGVF/Avoid.lean#L204) ・ [`generic`](../../VojtaGVF/CRT.lean#L422) |
| [§4.2　p.17](output/pdf/vojta-gvf-2.pdf#page=17) ／ [TeX](tex/04-charts.tex#L56) | 分離した微分の積を三標点へ移す | OAI [`exists_linkage`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/Switch/BelyiChangeOfVariables.lean#L97) ・ OAI [`separatedJacobianBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/Switch/SeparatedJacobianBound.lean#L56) |
| [§4.3　p.18](output/pdf/vojta-gvf-2.pdf#page=18) ／ [TeX](tex/04-charts.tex#L104) | 局所選択を補間と中国剰余定理で実現する | [`parameters`](../../VojtaGVF/CRT.lean#L323) ・ [`interpolate`](../../VojtaGVF/Switch.lean#L185) |
| [命題 4.3　p.20](output/pdf/vojta-gvf-2.pdf#page=20) ／ [TeX](tex/04-charts.tex#L233) | 変換の水準に関する帰納法 | OAI [`generatedJacobianBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/Switch/GeneratedJacobianBound.lean#L153) ・ [`generated`](../../VojtaGVF/Switch.lean#L289) |
| [§5.2　p.22](output/pdf/vojta-gvf-2.pdf#page=22) ／ [TeX](tex/05-rational.tex#L31) | 付値環での対数微分の制限 | OAI [`dlogIsometry`](../../../lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Isometry.lean#L255) ・ OAI [`DlogIsometry.unit`](../../../lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/UnitCriterion.lean#L113) |
| [定理 5.1　p.22](output/pdf/vojta-gvf-2.pdf#page=22) ／ [TeX](tex/05-rational.tex#L17) | 選んだ枠ごとに非単元がある場所だけを数える | OAI [`rational`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Boundary/TruncatedCosts.lean#L399) ・ [`rational`](../../VojtaGVF/Switch.lean#L320) |
| [§5.4　p.24](output/pdf/vojta-gvf-2.pdf#page=24) ／ [TeX](tex/05-rational.tex#L169) | 有理数列の評価から積分への移行 | [`measuredLimit`](../../VojtaGVF/Spectral.lean#L38) ・ [`tick`](../../VojtaGVF/Spectral.lean#L60) |

## §6　正傾きと Wronskian

この節の結論は定理 6.1 です。先に傾きの正の部分 P を選び、そこに定理 6.6 を適用して第一積分を得ます。商の次数の評価を使って導分空間全体に戻り、もう一度定理 6.6 を適用します。

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [定理 6.1　p.25](output/pdf/vojta-gvf-2.pdf#page=25) ／ [TeX](tex/06-slopes.tex#L44) | ヤコビアンの評価を任意の多重線形形式へ移す | OAI [`tensorBound`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentTensorBound.lean#L15) ・ OAI [`tangentBound_of_transfer`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentSlopeBound.lean#L168) |
| [§6.2　p.26](output/pdf/vojta-gvf-2.pdf#page=26) ／ [TeX](tex/06-slopes.tex#L62) | 行列式のノルム、次数、商の傾きの下限 | OAI [`det`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/AdelicMetric.lean#L77) ・ OAI [`Good`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/AdelicMetric.lean#L104) ・ OAI [`deg`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/AdelicMetric.lean#L117) ・ OAI [`MinGE`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/AdelicMetric.lean#L125) |
| [補題 6.4　p.26](output/pdf/vojta-gvf-2.pdf#page=26) ／ [TeX](tex/06-slopes.tex#L117) | 次数の加法性と二つの部分空間の和 | OAI [`log_det_exact`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/QuotientSeminorm.lean#L114) ・ OAI [`deg_exact`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/Admissibility.lean#L222) ・ OAI [`supermodular`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/PositivePart.lean#L71) |
| [命題 6.5　p.27](output/pdf/vojta-gvf-2.pdf#page=27) ／ [TeX](tex/06-slopes.tex#L156) | Harder–Narasimhan 濾過の正傾き部分を直接作る | OAI [`lattice`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/PositivePart.lean#L105) ・ OAI [`posPart_exists`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/PositivePart.lean#L138) |
| [定理 6.6　p.27](output/pdf/vojta-gvf-2.pdf#page=27) ／ [TeX](tex/06a-multilinear.tex#L2) | 重み付きの和を商の次数の和に直す | OAI [`weight_le`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TensorSlopeBound.lean#L150) ・ OAI [`local_estimate`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TensorSlopeBound.lean#L177) ・ OAI [`slopeInequality`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TensorSlopeBound.lean#L206) |
| [§6.4　p.28](output/pdf/vojta-gvf-2.pdf#page=28) ／ [TeX](tex/06a-multilinear.tex#L80) | 像の外積でベクトル値に移す | OAI [`SlopeInequality.target`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/MultilinearTarget.lean#L69) ・ OAI [`SlopeInequality.unit`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/SlopeTransfer.lean#L22) |
| [命題 6.9　p.29](output/pdf/vojta-gvf-2.pdf#page=29) ／ [TeX](tex/06a-multilinear.tex#L119) | 商に値を取る Lie 括弧の消滅 | OAI [`br`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/SlopeTransfer.lean#L50) ・ OAI [`algebraic_of_gap`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/SlopeTransfer.lean#L72) |
| [§6.6　p.29](output/pdf/vojta-gvf-2.pdf#page=29) ／ [TeX](tex/06b-wronskian.tex#L1) | 有理第一積分が足りない場合の超越次数 | OAI [`HasFirst`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/AlgebraicityCriterion.lean#L20) ・ OAI [`of_not_first`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/AlgebraicityCriterion.lean#L46) |
| [§6.7　p.30](output/pdf/vojta-gvf-2.pdf#page=30) ／ [TeX](tex/06b-wronskian.tex#L67) | 定数体上の独立性から Wronskian の非消滅へ | OAI [`independent`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L264) ・ OAI [`exists_wr`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L295) |
| [§6.7　p.30](output/pdf/vojta-gvf-2.pdf#page=30) ／ [TeX](tex/06b-wronskian.tex#L88) | 低階項の消滅、多重線形性、共通分母 | OAI [`det_congr`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L174) ・ OAI [`tensor`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L234) ・ OAI [`wr_smul`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L361) |
| [§6.7　p.31](output/pdf/vojta-gvf-2.pdf#page=31) ／ [TeX](tex/06b-wronskian.tex#L115) | 導分の順序を入れ替えて行を数える | OAI [`row_perm`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L126) ・ OAI [`count_low`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L338) ・ OAI [`exists_tensor`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean#L389) |
| [定理 6.16　p.31](output/pdf/vojta-gvf-2.pdf#page=31) ／ [TeX](tex/06b-wronskian.tex#L139) | 行数の下界と正傾きによる上界を比べる | OAI [`clear`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/AlgebraicityCriterion.lean#L125) ・ OAI [`first`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/AlgebraicityCriterion.lean#L157) |
| [系 6.18　p.32](output/pdf/vojta-gvf-2.pdf#page=32) ／ [TeX](tex/06b-wronskian.tex#L201) | 関数で切れる商から全ての商へ | OAI [`Foliation.Transfer`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Algebraicity.lean#L31) ・ OAI [`foliationTransfer`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/SlopeTransfer.lean#L108) |
| [§6.9　p.32](output/pdf/vojta-gvf-2.pdf#page=32) ／ [TeX](tex/06c-polar-metric.tex#L1) | Cramer の公式で一段を消す | OAI [`LogJac.envelope_raw`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/JacobianEnvelope.lean#L119) ・ OAI [`sharpen`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/JacobianEnvelope.lean#L234) ・ OAI [`LogJac.detBound`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/JacobianEnvelope.lean#L331) |
| [§6.10　p.33](output/pdf/vojta-gvf-2.pdf#page=33) ／ [TeX](tex/06c-polar-metric.tex#L80) | 導分のノルムと単位球が保つ演算 | OAI [`DetBound.good_polar`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentMetric.lean#L240) ・ OAI [`IsPolar.strict`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentMetric.lean#L269) ・ OAI [`IsPolar.bracket`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentMetric.lean#L300) |
| [§6.11　p.34](output/pdf/vojta-gvf-2.pdf#page=34) ／ [TeX](tex/06c-polar-metric.tex#L129) | 極集合と商ノルムの行列式 | OAI [`quotient_det_estimate`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentSlopeBound.lean#L74) ・ OAI [`DetBound.deg_ker`](../../../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentSlopeBound.lean#L139) |
| [付録 G　p.105](output/pdf/vojta-gvf-2.pdf#page=105) ／ [TeX](tex/G-isometry.tex#L1) | 整な係数のまま代数元と超越元を消去する | OAI [`implicit_step`](../../../lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Elimination.lean#L155) ・ OAI [`simple_eliminate`](../../../lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Elimination.lean#L351) ・ OAI [`eliminate`](../../../lean/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Elimination.lean#L377) |
| [付録 H　p.107](output/pdf/vojta-gvf-2.pdf#page=107) ／ [TeX](tex/H-invariant.tex#L1) | 最適な重み、零からの分離、旗を選ぶ不変式 | OAI [`exists_optimal`](../../../lean/OAI/NumberTheory/Vojta/Geometry/InvariantTheory/OptimalWeight.lean#L232) ・ OAI [`exists_invariant`](../../../lean/OAI/NumberTheory/Vojta/Geometry/InvariantTheory/Separation.lean#L249) ・ OAI [`tensorPrinciple`](../../../lean/OAI/NumberTheory/Vojta/Geometry/InvariantTheory/TensorCertificate.lean#L256) |

[§6.12 射影直線](output/pdf/vojta-gvf-2.pdf#page=34) で符号を検算し、[§6.13 曲面](output/pdf/vojta-gvf-2.pdf#page=35) で、最高次の評価から一次の評価に移るのに第一積分が必要になる理由を確かめられます。

## §7　動く余接直線と短い基底

§6 のテンソル評価のうち、ここで使うのは引数が一つの場合です。双対格子の元は場所ごとの枠の選択後に与えられるため、命題 7.4 で係数と枠に関する一様性を示します。

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [定理 7.1　p.36](output/pdf/vojta-gvf-2.pdf#page=36) ／ [TeX](tex/07-vectors.tex#L51) | 全ての列に共通の分母の方向と有理基底 | [`Congruent`](../../VojtaGVF/Short.lean#L27) ・ [`rational`](../../VojtaGVF/Short.lean#L446) |
| [§7.2　p.37](output/pdf/vojta-gvf-2.pdf#page=37) ／ [TeX](tex/07-vectors.tex#L66) | 余接直線が検出する素数とその費用 | [`Detect`](../../VojtaGVF/CancelledPole.lean#L41) ・ [`fee`](../../VojtaGVF/CancelledPole.lean#L46) |
| [§7.3　p.37](output/pdf/vojta-gvf-2.pdf#page=37) ／ [TeX](tex/07-vectors.tex#L105) | 動く係数の高さを抑え、平方因子を含まない整数を添加する | [`bounded`](../../VojtaGVF/MovingLine.lean#L24) ・ [`enlarge_with`](../../VojtaGVF/Marker.lean#L139) |
| [§7.4　p.38](output/pdf/vojta-gvf-2.pdf#page=38) ／ [TeX](tex/07-vectors.tex#L140) | 位数を固定し留数の相殺を判定する | [`stable_order`](../../VojtaGVF/CancelledPole.lean#L99) ・ [`detected`](../../VojtaGVF/CancelledPole.lean#L123) ・ [`cancelled`](../../VojtaGVF/CancelledPole.lean#L199) |
| [命題 7.4　p.37](output/pdf/vojta-gvf-2.pdf#page=37) ／ [TeX](tex/07-vectors.tex#L93) | 極限での局所評価から動く直線の一様評価へ | [`local_bound`](../../VojtaGVF/CancelledPole.lean#L227) ・ [`integral`](../../VojtaGVF/CancelledPole.lean#L375) ・ [`uniform`](../../VojtaGVF/MovingLine.lean#L381) |
| [§7.5　p.39](output/pdf/vojta-gvf-2.pdf#page=39) ／ [TeX](tex/07-vectors.tex#L213) | 双対格子の合同と最短ベクトル | [`rational_dual`](../../VojtaGVF/Short.lean#L140) ・ [`dual_constraints`](../../VojtaGVF/Short.lean#L182) ・ [`minimum`](../../VojtaGVF/Short.lean#L271) |
| [§7.6　p.39](output/pdf/vojta-gvf-2.pdf#page=39) ／ [TeX](tex/07-vectors.tex#L254) | 実数上の格子の移行定理 | OAI [`TransferLaws`](../../../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean#L36) ・ OAI [`TransferLaws.assemblyStep`](../../../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean#L609) ・ [`transfer`](../../VojtaGVF/Short.lean#L346) |
| [§7.7　p.40](output/pdf/vojta-gvf-2.pdf#page=40) ／ [TeX](tex/07-vectors.tex#L292) | 固定誤差の評価を列にまとめる | [`stage`](../../VojtaGVF/Short.lean#L408) ・ [`raw_short`](../../VojtaGVF/ShortBasis.lean#L120) |

## §8　有界次数、分岐と対数接空間

§8.3 では一様に有界な係数を得て、十分大きい素数で整になることを示します。§8.5 では整な係数があるときに、分岐の厚みを残して還元できることを示します。この二段階で使う付値環が異なります。

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [定理 8.1　p.41](output/pdf/vojta-gvf-2.pdf#page=41) ／ [TeX](tex/08-lift.tex#L21) | 対数微分の有限リストに対する基底 | [`Admissible`](../../VojtaGVF/Euler.lean#L248) ・ [`Congruences`](../../VojtaGVF/Euler.lean#L242) ・ [`short_basis`](../../VojtaGVF/ShortBasis.lean#L376) |
| [§8.2　p.41](output/pdf/vojta-gvf-2.pdf#page=41) ／ [TeX](tex/08-lift.tex#L42) | 最小多項式の係数列から有限拡大を作る | [`algebraic`](../../VojtaGVF/Valuations.lean#L41) ・ [`rational_base`](../../VojtaGVF/Valuations.lean#L98) |
| [§8.3　p.42](output/pdf/vojta-gvf-2.pdf#page=42) ／ [TeX](tex/08-lift.tex#L92) | 付値環と有限個の表示 | [`localRing`](../../VojtaGVF/Valuations.lean#L279) ・ [`finite_cover`](../../VojtaGVF/Valuations.lean#L243) ・ [`expansions`](../../VojtaGVF/Valuations.lean#L334) |
| [命題 8.5　p.42](output/pdf/vojta-gvf-2.pdf#page=42) ／ [TeX](tex/08-lift.tex#L121) | 同じ素数上の全ての場所に共通の枠 | [`maximal`](../../VojtaGVF/MaxFrame.lean#L79) ・ [`bound_rows`](../../VojtaGVF/MaxFrame.lean#L277) ・ [`integral_of_bound`](../../VojtaGVF/MaxFrame.lean#L370) |
| [§8.4　p.43](output/pdf/vojta-gvf-2.pdf#page=43) ／ [TeX](tex/08a-tame.tex#L1) | 素数で割った商の係数体と導分 | [`digit`](../../VojtaGVF/TameRing.lean#L220) ・ [`generates`](../../VojtaGVF/TameRing.lean#L250) ・ [`differential`](../../VojtaGVF/TameRing.lean#L270) |
| [命題 8.7　p.43](output/pdf/vojta-gvf-2.pdf#page=43) ／ [TeX](tex/08a-tame.tex#L32) | 対数微分の正規化、一意性、有限拡大 | [`log`](../../VojtaGVF/TameSymbol.lean#L120) ・ [`unique`](../../VojtaGVF/TameSymbol.lean#L302) ・ [`extension`](../../VojtaGVF/TameSymbol.lean#L354) ・ [`rational`](../../VojtaGVF/TameSymbol.lean#L389) |
| [§8.5　p.44](output/pdf/vojta-gvf-2.pdf#page=44) ／ [TeX](tex/08b-relation.tex#L1) | 代数閉包を有限部分ごとに扱い馴分岐を保つ | [`hull_degree`](../../VojtaGVF/TameGerms.lean#L70) ・ [`refine_fields`](../../VojtaGVF/TameGerms.lean#L187) |
| [命題 8.8　p.44](output/pdf/vojta-gvf-2.pdf#page=44) ／ [TeX](tex/08b-relation.tex#L9) | 整係数の関係式を素数を法とする合同へ移す | [`eliminate`](../../VojtaGVF/LogRelation.lean#L105) ・ [`relation`](../../VojtaGVF/LogRelation.lean#L243) ・ [`uniform_relation`](../../VojtaGVF/LogRelation.lean#L322) |
| [§8.6　p.45](output/pdf/vojta-gvf-2.pdf#page=45) ／ [TeX](tex/08c-descent.tex#L1) | 有理基底を移して余分な方向を落とす | [`uniform_reduction`](../../VojtaGVF/Euler.lean#L71) ・ [`push`](../../VojtaGVF/Euler.lean#L148) ・ [`specialize_rank`](../../VojtaGVF/ShortBasis.lean#L265) ・ [`short_over`](../../VojtaGVF/ShortBasis.lean#L346) |
| [§8.7　p.46](output/pdf/vojta-gvf-2.pdf#page=46) ／ [TeX](tex/08d-geometric.tex#L1) | 接空間の単位球と最高外積の高さ | [`exists_metrics`](../../VojtaGVF/ShortTangent.lean#L139) ・ [`determinant_height`](../../VojtaGVF/Plucker.lean#L233) |
| [§8.8　p.47](output/pdf/vojta-gvf-2.pdf#page=47) ／ [TeX](tex/08d-geometric.tex#L94) | 枠によらない Euler 類と留数 | [`euler_at`](../../VojtaGVF/EulerAt.lean#L347) ・ [`unique_class`](../../VojtaGVF/TangentMod.lean#L139) ・ [`EulerClass.orders`](../../VojtaGVF/TangentMod.lean#L298) |
| [定理 8.12　p.48](output/pdf/vojta-gvf-2.pdf#page=48) ／ [TeX](tex/08d-geometric.tex#L126) | 全ての局所条件を満たす短い対数接基底 | [`lift_stage`](../../VojtaGVF/ShortTangent.lean#L81) ・ [`short_tangent`](../../VojtaGVF/ShortTangent.lean#L237) ・ [`short_iff`](../../VojtaGVF/TangentMod.lean#L168) |

[例 8.13 の二次分岐](output/pdf/vojta-gvf-2.pdf#page=48) では、境界への接触の有無によって外積の極の位数がどう変わるかを計算します。

## §9　共通の定理 8.1 から二つの証明へ

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [第一経路　p.49](output/pdf/vojta-gvf-2.pdf#page=49) ／ [TeX](tex/09-end.tex#L11) | 接空間で外積をとり、定理 8.12 から判別式の係数一を得る | [`asymptotic`](../../VojtaGVF/MovingHeight.lean#L238) ・ [`projective`](../../VojtaGVF/GeometricTheorem.lean#L24) ・ [`theoremA`](../../VojtaGVF/GeometricTheorem.lean#L40) |
| [第二経路　p.50](output/pdf/vojta-gvf-2.pdf#page=50) ／ [TeX](tex/09-end.tex#L81) | 関数体で各枠に共通の行列式を消す | [`det_finite`](../../VojtaGVF/ShortJacobian.lean#L36) ・ [`sum_det`](../../VojtaGVF/ShortJacobian.lean#L123) ・ [`shortJacobian`](../../VojtaGVF/ShortJacobian.lean#L252) |
| [式 (9.4)　p.51](output/pdf/vojta-gvf-2.pdf#page=51) ／ [TeX](tex/09-end.tex#L176) | 境界と判別式を一つの積分で評価する | [`atlas_formula`](../../VojtaGVF/Atlas.lean#L123) ・ [`projective_of_jacobian`](../../VojtaGVF/Atlas.lean#L362) ・ [`truncated_height_inequality`](../../VojtaGVF/TheoremA.lean#L57) |
| [§9.3　p.51](output/pdf/vojta-gvf-2.pdf#page=51) ／ [TeX](tex/09-end.tex#L186) | 射影 SNC から固有 NC へ。閉点と代数点を比較する | [`properBound`](../../VojtaGVF/Atlas.lean#L367) ・ [`closed`](../../VojtaGVF/Atlas.lean#L384) ・ [`of_algebraic_points`](../../VojtaGVF/TheoremA.lean#L42) |
| [§9.3　p.51](output/pdf/vojta-gvf-2.pdf#page=51) ／ [TeX](tex/09-end.tex#L186) | 垂直成分、加法定数の指定 | [`finite_extra`](../../VojtaGVF/BoundaryModel.lean#L50) ・ [`main`](../../VojtaGVF/BoundaryModel.lean#L219) ・ [`prescribed`](../../VojtaGVF/BoundaryModel.lean#L244) |
| [§9.4　p.52](output/pdf/vojta-gvf-2.pdf#page=52) ／ [TeX](tex/09-end.tex#L241) | 最小定義体より上での計数と判別式 | [`extension`](../../VojtaGVF/ModelExtension.lean#L125) ・ [`unchanged`](../../VojtaGVF/ModelExtension.lean#L135) ・ [`extended`](../../VojtaGVF/ModelExtension.lean#L156) |

実装での共通の結論は [OpenAI の命題](../../../lean/OAI/NumberTheory/Vojta/Statements.lean) です。[一覧の型照合](../../VojtaGVF.lean#L92) と [検証手順](../../LEAN.md#実行方法) も参照してください。動く部分空間に対する評価は [別の帰結](../../VojtaGVF/MovingHeight.lean#L170) です。

## 補篇と付録　入力の中身を調べる

下の表では算術入力に関係する宣言を挙げます。一般の有限行列の命題や付録 D–F の全てが検査対象に含まれるわけではありません。

| 第二版 | どこを確かめるか | 実装の宣言 |
|---|---|---|
| [§10　p.54](output/pdf/vojta-gvf-2.pdf#page=54) ／ [TeX](tex/10-obstruction.tex#L1) | Lean で使う有限リスト版の障害と線形形式評価 | OAI [`listObstruction`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/FiniteObstruction/Nonexistence.lean#L12) ・ OAI [`uniformFormsBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23) |
| [§§11–14　p.56](output/pdf/vojta-gvf-2.pdf#page=56) ／ [TeX](tex/11-witt.tex#L1) | Witt 多項式による次数評価と検査の節約 | OAI [`wittPolynomialBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/WittPolynomial.lean#L63) ・ OAI [`savingsBound`](../../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/ProbePlan/SavingsBound.lean#L14) |
| [§16　p.75](output/pdf/vojta-gvf-2.pdf#page=75) ／ [TeX](tex/16-tensors.tex#L1) | 行列積、共有添字、有限個の場所での比較 | [`matrix_price`](../../VojtaGVF/TensorPrice.lean#L52) ・ [`shared_price`](../../VojtaGVF/TensorPrice.lean#L62) ・ [`comparison`](../../VojtaGVF/TensorComparison.lean#L152) |
| [付録 F　p.101](output/pdf/vojta-gvf-2.pdf#page=101) ／ [TeX](tex/F-prices.tex#L1) | 実装での局所的な近似の損失と高さ | [`act_le`](../../VojtaGVF/TensorEntropy.lean#L165) ・ [`heightPrice_formula`](../../VojtaGVF/TensorEntropy.lean#L179) |
| [付録 I.1　p.110](output/pdf/vojta-gvf-2.pdf#page=110) ／ [TeX](tex/I-marked-return.tex#L6) | 純超越とは限らない有理数列の部分体へ戻す | [`wedge_le`](../../VojtaGVF/Marker.lean#L279) ・ [`bestRational`](../../VojtaGVF/Spectral.lean#L120) ・ [`bestIntegral`](../../VojtaGVF/MarkedLocal.lean#L208) |
| [付録 I.2　p.110](output/pdf/vojta-gvf-2.pdf#page=110) ／ [TeX](tex/I-marked-return.tex#L52) | 動く標点の定理、素点の積分表示、別証明 | [`joint`](../../VojtaGVF/Marked.lean#L360) ・ [`joint_on_fibre`](../../VojtaGVF/Primes.lean#L432) ・ [`joint_by_preparation`](../../VojtaGVF/GainObstruction.lean#L133) |

[付録 J](tex/J-audit.tex) に、証明で使う式の索引と検査の範囲をまとめました。ここでの参照版は OpenAI の実装 0a7d702ba75d と、このプロジェクトの Lean 実装 78d4402e898f です。
