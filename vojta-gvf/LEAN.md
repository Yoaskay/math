# Lean で読む「高さの退化と Vojta の切断高さ不等式」

**第二版から読む方へ**　[PDF](manuscripts/v2/output/pdf/vojta-gvf-2.pdf) ・ [共通の記号と規約](manuscripts/v2/output/pdf/vojta-gvf-2.pdf#page=3) ・ [節別の Lean 対応表](manuscripts/v2/guide.md) ・ [分割版の親ファイル](manuscripts/v2/main.tex) ・ [各節のソース](manuscripts/v2/tex/)

このページと `VojtaGVF.lean` の検査表示で「原稿」と呼ぶのは[初版](manuscripts/v1/vojta-gvf.pdf)です。[初版の各節](manuscripts/v1/tex/)と[第二版の各節](manuscripts/v2/tex/)で命題の番号や並びが異なります。とくに第二版 §§6–8 は下記の依存関係に沿って書き直しています。

最初に開くファイルは [VojtaGVF.lean](VojtaGVF.lean) です。節ごとの宣言一覧、証明の依存先の検査、主要な定理の型を一か所に集めました。各宣言の名前からエディタの「定義へ移動」で証明に進めます。原稿の番号が分かっている場合は[番号別の索引](#原稿の番号から証明を探す)も使えます。以下では先頭の `VojtaGVF.` を省くことがあります。

冒頭には三つの主張を Lean の式でそのまま書き出しています。いずれも本文と同じ仮定で使えることを、下の各実装から証明します。

| 検査する点 | 一覧ファイルでの名前 |
|---|---|
| (V) で、例外集合・高さ・加法定数・点をどの順に選べるか | [`Statement.vojta`](VojtaGVF.lean#L75) |
| 高さ・積公式・斉次式の切断計数に対し、体の後、点や方程式の前に一つの空間と測度を選べるか | [`Statement.degeneration`](VojtaGVF.lean#L103) |
| 標点の **射影高さ** に小ささを課し、同時に接した素数も和集合で一度だけ数えられるか | [`Statement.joint`](VojtaGVF.lean#L135) |

標点を射影直線の有限集合として読みたい場合は [`Marked.PLine.joint_projective`](VojtaGVF/ProjectiveMarks.lean#L156) も参照してください。素数ごとの判定は、剰余体上の射影直線での等式です。

## 何が確認できるか

[TheoremA.lean](VojtaGVF/TheoremA.lean) の `VojtaGVF.truncated_height_inequality` は、[比較元の Theorem A](../lean/OAI/NumberTheory/Vojta/Main.lean) と同じ型を持ちます。数体上の滑らかな固有整スキーム、正規交叉境界、巨大直線束、計数モデル、次数上限と正の誤差係数を与えると、境界を含む真閉集合 $Z$ が存在し、その外で

$$
h_{K_X+D}(x) \le d(F)+N^{(1)}(D,x)+\varepsilon h_A(x)+C
$$

が成り立ちます。$Z$ は Weil 高さの代表を選ぶ前に決められ、$C$ はその後で決まります。正次元の場合の [`prescribed_constant`](VojtaGVF/Consequences.lean#L276) は、先に高さの代表と任意の $C$ を固定してから $Z$ を選び直す主張です。いずれも存在定理です。

**原稿冒頭の (V) を読むには [`BoundaryModel.main`](VojtaGVF/BoundaryModel.lean#L219) を参照してください。** OpenAI 版の計数は、固有モデル $M$ 上で境界の閉包 $\overline{j(D)}$ を使います。(V) はより一般に、閉集合 $B$ で $j^{-1}B=D$ となるものを許します。`main` では $Z$ をモデルより先に決めます。高さとモデルを決めた後の $C$ は $B$ にも依存しません。$\delta=0$ で絶対判別式、$\delta=d(K)$ で相対判別式の規約になります。正次元で加法定数を指定する版は [`prescribed`](VojtaGVF/BoundaryModel.lean#L244) です。

- [`finite_extra`](VojtaGVF/BoundaryModel.lean#L50) は、$B\setminus\overline{j(D)}$ への還元が起こる有理素数が、全ての有限拡大と点を通じて有限個に限られることを示します。
- [`compare`](VojtaGVF/BoundaryModel.lean#L134) は二つの計数の差を $0$ 以上かつ一定以下と評価します。[`change`](VojtaGVF/BoundaryModel.lean#L180) は固有モデル、閉モデル、除外素点をすべて変更できる $O(1)$ 比較です。
- [評価体を拡大する版](VojtaGVF/ModelExtension.lean) の `hit_along` は、モデル上の中心が同じ閉集合に入る条件を上下の場所で比較します。`extension` は $F=K(x)\subset L$ のとき $0\le N_F^{(1)}-N_L^{(1)}\le d(L)-d(F)$ を示し、`unchanged` は左の等号を、接触する場所での不分岐で特徴づけます。[`BoundaryModel.extended`](VojtaGVF/ModelExtension.lean#L156) では $[F:K]\le r$ のみを課し、$Z,C$ を決めた後に任意の拡大 $L$ で (V) の判別式と計数を評価できます。

**どの高さ関数で読めばよいか。** [`BoundaryModel.metrized`](VojtaGVF/Metrized.lean#L82) では、両辺の高さが [OpenAI 版の定義](../lean/OAI/NumberTheory/Vojta/Statements.lean) の `formula` です。有限素点ではモデルでの位数に剰余体の位数の対数を掛け、無限素点では計量から得たノルムの対数を重複度付きで引き、全体を数体の絶対次数で割ります。非零ベクトルを変えたときは積公式で差が消えます。

- [`exists_counting`](VojtaGVF/Metrized.lean#L46) は指定した有限素点集合の外の固有モデルと境界の閉集合、[`exists_data`](VojtaGVF/Metrized.lean#L36) は直線束のモデルと計量の存在です。`BoundaryModel.canonical` は対数標準束を選ぶ述語が実際に満たされることを示します。
- [`exact_formula`](VojtaGVF/Metrized.lean#L57) は、固定されたモデル・計量について、一つの Weil 高さが全ての拡大体と非零ベクトルでの計算に一致するという主張です。モデルや計量を変更したときは高さの差が有界です。計算には [`Comparison.arithmetic`](../lean/OAI/NumberTheory/Vojta/Comparison/WeilHeight.lean#L76) を使います。

**検証の単位は Lean の定理の型と証明です。** 原稿中の各文章と Lean の型の対応は人が判断する部分です。特に、いくつかの箇所では同じ結論に別の証明で到達しています。このため、PDF の各中間計算や引用のすべてに保証を広げることはできません。

## 実行方法

OpenAI-math のルートから次を実行します。

```sh
cd vojta-gvf
./check.sh
```

[check.sh](check.sh) は Lean、Lake、Python 3 を使います。手元にこの作業用の `.work/lean/bin` がある場合はそれを使います。他の環境では elan と [lean-toolchain](lean-toolchain) で指定した Lean 4.34.1 が必要です。mathlib と推移的依存先は [lake-manifest.json](lake-manifest.json) で固定しています。初回はネットワークと、mathlib のキャッシュ及び OAI のオブジェクトを置くディスク容量が必要です。初回は通常の差分ビルドより時間がかかります。

- [lakefile.lean](lakefile.lean) は隣の `../lean/OAI/` をソースとして読み、必要な import の範囲だけをビルドします。作業時の比較元は Git の `0a7d702ba75db81ba09de7600adeefcd637588c1` です。TeX 用 ZIP 単体では実行できません。
- 既定のターゲットは `VojtaGVF.lean` です。環境が整っていれば、このディレクトリでの `lake build` だけでも Lean 内の全検査が走ります。ログには型も出るので、`./check.sh` では概要を表示し、全文を `.work/verification.log` に保存します。
- スクリプトはさらに、`VojtaGVF/` 以下の実装ファイル全件を、Lean が実際に検査したモジュールの一覧と照合します。次に比較元から Theorem A の型の部分だけを抜き出し、空白を除いたトークン列を比較します。さらに `.work/Compare.lean` で、比較元の名前空間・局所インスタンスの下、抜き出した同じ型に今回の二つの証明をそれぞれ代入して型検査します。比較元の主定理の証明は読ませません。
- `./check.sh --replay` は各 `VojtaGVF` モジュールをそれぞれの import 環境で再検査し、再検査したモジュールの一覧 `.work/replay.log` をソースと照合します。`./check.sh --fresh` は import を含めて空の環境から再検査します。いずれも同じ Lean カーネルを使います。

## 検査の読み方

1. `./check.sh` は公理と主な結果を表示します。`.work/verification.log` では、一覧に対応して `✓ §...` の次の行に検査した宣言名が並びます。実装モジュールの全宣言、一覧ファイル自身の三定理とその補助宣言、一覧に記した既存の入力について `Lean.collectAxioms` を実行します。許可しているのは `propext`、`Classical.choice`、`Quot.sound` です。未証明の穴を表す `sorryAx` や追加の公理に依存すると失敗します。宣言数には Lean が生成した補助宣言を含めています。
2. `OAI.NumberTheory.Vojta.Main` と有界次数評価の既存の終点などを import すると失敗します。比較元の定義、幾何学的帰着、数論的入力は使います。さらに、推移的な import に `Mathlib.ModelTheory`、`OAI.ModelTheory`、`OAI.NumberTheory.EffectiveVojta` 以下のモジュールが入っても失敗します。これは依存モジュールについての検査です。超フィルターと有界な列の商は使います。
3. 指定した定理から証明項・定義の値に現れる定数を再帰的にたどります。主定理の二つの証明、(P1)、(P1) を経由する定理 3.1 については OAI 内の依存先も調べます。(P1) から同時計数定理や三標点の算術評価への依存があれば失敗します。(P1) 経由の定理 3.1 が別の同時計数の証明を引用しても失敗します。主定理については、短い基底、測度、補間、中国剰余定理、三標点の算術評価、有限障害、テンソル比較などへの到達を確認します。この検査は依存関係を読むためのものです。ある補題が数学的に不可欠であることまで示すものではありません。
4. `Marked.joint` と `Marked.joint_by_preparation` は、仮定と量化の順序まで含めて同一の型を持つことを Lean の式として比較しています。`#check` と `#print` で仮定、定義、結論を確認できます。二つの主定理の証明は OpenAI 版が直接定義した命題 `Vojta.TruncatedHeightInequality` にも代入しています。末尾の `#print axioms VojtaGVF.truncated_height_inequality` に相当する出力と、`Theorem A の型と一致` が最後の確認箇所です。

## 主定理の証明をたどる

二つの証明を用意しました。いずれも射影的な SNC 対での不等式 [`Model.ProjectiveBound`](VojtaGVF/Atlas.lean#L355) を示し、同じ幾何学的帰着で固有 NC 対に移します。

- 式 (9.4) の極限を確かめるには [`truncated_height_inequality`](VojtaGVF/TheoremA.lean#L57) を使います。関数体での行列式評価を各素点の退化空間に移して積分し、反例を排除します。
- 原稿の最後の証明どおりに「定理 7.3 → 命題 9.1 → 主定理」を読むには [`LogFibre.theoremA`](VojtaGVF/GeometricTheorem.lean#L40) を使います。[`LogFibre.projective`](VojtaGVF/GeometricTheorem.lean#L24) で、実際の接空間での短い基底から出た誤差 $Z_i=o(H_i)$ を $\varepsilon H_i$ で吸収します。この経路では `shortJacobian` や `Model.atlas_formula` を引用していないことを検査します。

二つの証明は有理点の評価や短い基底の構成などを共有します。次の表は積分を使う方を結論側から読む順に並べています。

| 段階 | 読むファイルと定理 | 確かめること |
|---|---|---|
| 主定理 | [TheoremA](VojtaGVF/TheoremA.lean) の `algebraicPointBound`、`closedPointBound` | OAI の代数的点と閉点の比較を使い、`Model.closed (Model.projective_of_jacobian shortJacobian)` を適用する。 |
| 固有対 | [Descent](VojtaGVF/Atlas.lean#L313) の `Model.properBound`、`sncBound` | 既存の解消・押し下げ・局所生成の結果で、対数チャートがある場合に帰着。 |
| §1 の反例列 | [Neighbourhoods](VojtaGVF/Atlas.lean#L150)、[Counterexample](VojtaGVF/Atlas.lean#L189) | 可算な関数体に埋まるアフィン座標環を使う。一般点の近傍を順に狭め、誤差が $n$ を超える反例を選ぶ。[`bound_of_generic`](VojtaGVF/Atlas.lean#L256) は $H_n=h_A(x_n)+n/\varepsilon$ を使うので、次元零も同時に扱える。 |
| 式 (9.4) | [Atlas](VojtaGVF/Atlas.lean#L24) の `Model.Formula` と `atlas_formula`、[Consequences](VojtaGVF/Consequences.lean#L100)、[代数点での表示](VojtaGVF/PointLimit.lean) | 同じ測度で高さ、判別式、境界計数の極限を比較する。積分表示には判別式が $O(H)$ という条件がある。`atlas_upper` は反例を仮定してこの条件を導く。 |
| §9 行列式 | [ShortJacobian](VojtaGVF/ShortJacobian.lean#L194)、[FiniteDet](VojtaGVF/ShortJacobian.lean#L16)、[SumDet](VojtaGVF/ShortJacobian.lean#L100) | 短い基底の行列式に積公式を適用。有限素点での一段分の費用と分岐の費用を足し、係数 1 を保つ。 |
| §§7–8 短い基底 | [ShortBasis](VojtaGVF/ShortBasis.lean#L334)、[Admissible](VojtaGVF/Euler.lean#L234)、[Euler](VojtaGVF/Euler.lean#L15) | 有理数列からの有限拡大に移し、同じ有理素数の上で係数が共通になる合同と、基底の階数を同時に保つ。 |
| §7 格子 | [Short](VojtaGVF/Short.lean#L383)、[MovingLine](VojtaGVF/MovingLine.lean#L327)、[CancelledPole](VojtaGVF/CancelledPole.lean#L151) | 動く余接直線の評価、留数の打ち消し、双対格子と逐次極小を経て有理点の場合を得る。 |
| 第二版 §6 傾きと葉層 | [テンソル評価](../lean/OAI/NumberTheory/Vojta/Geometry/Slope/TangentTensorBound.lean)、[正の部分](../lean/OAI/NumberTheory/Vojta/Geometry/Slope/PositivePart.lean)、[傾きの移行](../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/SlopeTransfer.lean)、[Wronskian](../lean/OAI/NumberTheory/Vojta/Geometry/Foliation/Wronskian.lean) | 対数ヤコビアンの評価から任意の余接直線の評価へ移る。ここに OAI の代数的可積分性の証明が入る。 |
| 退化 | [`measuredLimit`](VojtaGVF/Spectral.lean#L38)、[Adelic](VojtaGVF/Adelic.lean#L17)、[ValueGroup](VojtaGVF/Residue.lean#L140) | 有理チャートの評価を、素点の退化と切断を記録する同じ測度に移す。 |
| §4 有理チャート | [Generated](VojtaGVF/Switch.lean#L279)、[Switch](VojtaGVF/Switch.lean#L170)、[PrecisionChoice](VojtaGVF/CRT.lean#L264) | 三標点の同時計数から始め、各場所で選ぶ座標変換を一つの整数で近似。補間を経て対数ヤコビアンを評価する。 |
| 算術入力 | [OAI の線形形式評価](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) | `LinearForms.jointRadicalBound` は $0,1,\infty$ を各座標に置く評価。証明項を Witt 多項式、有限障害、テンソルの比較までたどる。 |

証明では `Ultrafilter` と、列をほとんど至る所での一致で割った OAI の `Ultrafield` を使います。これと完備剰余体への特殊化では同値関係が異なります。前者では等式が厳密に成立する添字集合を使い、後者では差の規格化ノルムが零に収束することを使います。

## 原稿の番号から証明を探す

番号は和文原稿に従います。特に**原論文の定理 2.3 はこの表の 3.1** です。複数の命題に分けたものや別の証明を使ったものは右欄に書きました。

| 番号 | Lean の入口 | 検査した内容 |
|---|---|---|
| 1.2 | [`Global.gvf`](VojtaGVF/Global.lean#L300)、[`small_relativelyClosed`](VojtaGVF/Global.lean#L393)、[`rat_relativelyClosed`](VojtaGVF/Global.lean#L432) | 高さの公理と二つの相対代数閉性 |
| 2.1 | [`Bounded.spectrumHomeomorph`](VojtaGVF/Spectrum.lean#L236)、[`place_mass`](VojtaGVF/PrimeWindow.lean#L191) | 直積のスペクトルと有限正則測度の積分公式 |
| 2.2 | [`Adelic.jointSpace`](VojtaGVF/Realization.lean#L63)、[`sectionSpectrum`](VojtaGVF/FibreAlgebra.lean#L195) | 可算個のテストの同時実現とファイバー上の商環 |
| 2.3 | [`good_reduction`](VojtaGVF/Specialization.lean#L159)、[`ample_bound`](VojtaGVF/LineHeight.lean#L283)、[`pull_reduced`](VojtaGVF/LineHeight.lean#L424)、[`multiplicity_lim`](VojtaGVF/LinearSystem.lean#L358) | 有限表示の特殊化、生成系、引き戻し、重複度を個別に検査。任意の有限図式を一括して量化した定理は含まない |
| 2.4、2.5 | [`gamma_limit`](VojtaGVF/Residue.lean#L238)、[`homogeneous_cutoff`](VojtaGVF/Primitive.lean#L227) | 完備剰余体から切断幅を計算し、原始還元の判定を積分に移す |
| 3.1 | [`joint_projective`](VojtaGVF/ProjectiveMarks.lean#L156)、[`joint_on_fibre`](VojtaGVF/Primes.lean#L432) | 射影標点の有限集合と、同じ退化空間での積分表示 |
| 3.2、3.3 | [`counterexample`](VojtaGVF/MovingExample.lean#L220)、[`transcendental`](VojtaGVF/Avoid.lean#L204) | 独立性の反例と次数ごとの有限回避 |
| 4.1、4.2 | [`archimedean`](VojtaGVF/Switch.lean#L129)、[`nonarchimedean`](VojtaGVF/Switch.lean#L86)、[`Bonus.interpolate`](VojtaGVF/Endpoints.lean#L272)、[`Valid.bonus`](VojtaGVF/Lower.lean#L317) | 根の評価、補間、補助座標による新しい素数の費用の評価 |
| 4.3、5.1 | [`Charts.jacobian`](VojtaGVF/Selection.lean#L311)、[`uniform_domination`](VojtaGVF/Domination.lean#L418) | 動く係数のヤコビアンの選択と付値ごとの支配。帰納法は固定係数の場合に実行 |
| 5.2、5.3 | [`SmallField.logarithmic`](VojtaGVF/IntrinsicBound.lean#L203)、[`rational_base`](VojtaGVF/IntrinsicBound.lean#L239) | 小さい係数体上と有理数体上で、それぞれの一般点を扱う |
| 6.1 | [`coherent_components`](VojtaGVF/Determinant.lean#L550) | 留数を検出する成分で行列式の高さを評価。葉層を使わない証明 |
| 7.1 | [`unique_class`](VojtaGVF/TangentMod.lean#L139)、[`Tame.extension`](VojtaGVF/TameSymbol.lean#L354)、[`EulerClass.orders`](VojtaGVF/TangentMod.lean#L298) | 局所座標での Euler 類、馴分岐拡大、接触次数。一般の対の射やエタール降下全体は扱わない |
| 7.2 | [`determinant_height`](VojtaGVF/Plucker.lean#L233) | 茎で分裂する部分束の行列式。Grassmann 多様体の構成は含まない |
| 7.3、7.4 | [`short_tangent`](VojtaGVF/ShortTangent.lean#L237)、[`rational_lines`](VojtaGVF/ProjectiveLine.lean#L136) | 対数接空間の基底と動く有理直線。原稿と証明順が異なる |
| §8、9.1 | [`short_basis`](VojtaGVF/ShortBasis.lean#L376)、[`asymptotic`](VojtaGVF/MovingHeight.lean#L238) | 有限拡大への降下を合同で行い、判別式付きの不等式を得る |
| §12 の (P1) | [`Marked.P1`](VojtaGVF/Preparation.lean#L131)、[`joint_by_preparation`](VojtaGVF/GainObstruction.lean#L133) | 同時接触の余剰から整数の不等式を導き、§4 の評価で排除 |
| 16.2、16.3 | [`precision`](VojtaGVF/TensorPrice.lean#L108)、[`entropy_bound`](VojtaGVF/TensorEntropy.lean#L185) | 行列の合同の精度と局所近似による値の減少 |
| C.1、C.3、C.4 | [`finiteCriterion`](VojtaGVF/Marked.lean#L467)、[`Moving.dominant`](VojtaGVF/Moving.lean#L225)、[`Avoid.append`](VojtaGVF/Avoid.lean#L282)、[`rational_limsup`](VojtaGVF/IntrinsicLimit.lean#L261) | 有限次数、独立性の保存、通常の列の上極限。最後は超フィルターを経由 |

§§10–17 と付録 A、B、D–F の算術入力については、主定理の証明項から実際に使われた OpenAI 版の定理までたどります。ここでのリスト版の有限障害定理と有限個の素点についてのテンソル比較は、和文原稿の定理 10.1 と 16.1 の全範囲を覆うものではありません。

## 原稿の節と検査した命題

### §§1–2 退化空間の構成

特に確かめたいのが「切断を極限に移してもよいか」という点なら、次の順で読むと近道です。

1. [`PrimeExample.no_recovery`](VojtaGVF/PrimeExample.lean#L177) で、高さ関数をすべて覚えても切断計数が決まらない例を見る。
2. [`Distribution.PrimeWindow.place_mass`](VojtaGVF/PrimeWindow.lean#L191) で、有限素点の集合 $B_\nu$ の離散和 $I_B$ から作る $\beta I_B$ 上の測度に進む。[`inclusion_eq`](VojtaGVF/PrimeWindow.lean#L297) は集合を拡げたときの制限公式、[`density`](VojtaGVF/PrimeWindow.lean#L287) は全素点に共通の空間に押し出したときの密度公式です。
3. [`Adelic.System.sectionMap`](VojtaGVF/Adelic.lean#L298) で、同じファイバーに制限した商環への環準同型を確認する。各点での評価が完備剰余体への埋め込みを与えます。
4. [`Bounded.gamma_limit`](VojtaGVF/Residue.lean#L238) の値群の最小正ステップの極限を、[`Projective.cutoff_formula`](VojtaGVF/JointHeight.lean#L432) の局所 Weil 関数に適用する。

| 原稿 | 対応する Lean の宣言 | 仮定と範囲 |
|---|---|---|
| 高さ有界な列の体 | [`Global.gvf`](VojtaGVF/Global.lean#L300)、[`Sequences.small_relativelyClosed`](VojtaGVF/Global.lean#L393)、[`Constants.compositum`](VojtaGVF/Constants.lean#L316) | ゼロタプルの高さは `WithBot ℝ` の底。テンソル積での加法性と誤差零の和の評価を含む。固定数体の基底の保存はトレース双対で証明。 |
| 一般点と閉包 | [§1 の座標体](VojtaGVF/Locus.lean) | `common_chart` は射影高さの上界から共通の座標比をとる。アフィン部分で座標環を $k_0[x]$ とし、閉像の台が点の閉包に等しいこと、関数体が $k_0(x)$ と同型であることを証明。一般のスキーム上でも `over_rat` と `over_small` は体値点のスキーム論的像がそれぞれ $\mathbf Q$ 上、$k$ 上で幾何学的整であることを示す。 |
| 局所退化 | [`Arch.comparison`](VojtaGVF/Embedding.lean#L256)、[`Bounded.spectrumHomeomorph`](VojtaGVF/Spectrum.lean#L236)、[`Bounded.complete`](VojtaGVF/Spectrum.lean#L330)、[Residue](VojtaGVF/Residue.lean#L21) | 冪を調整した絶対値で上限有界な直積を使用。[`bounded_iff`](VojtaGVF/Spectrum.lean#L306) で有界な乗法的半ノルムの二つの定義を比較。冪等元から超フィルターを回収する。スペクトルと完備剰余体をこの積環について具体的に定義。 |
| 局所と大域の差 | [`PrimeExample.norm_one_large`](VojtaGVF/PrimeExample.lean#L320) | $1+2^{-(n+1)}$ は無限素点での極限ノルムが $1$ で、$(n+1)\log 2$ で割った高さも $1$。従って小さい係数体の外にある。 |
| 素点集合と密度 | [Distribution](VojtaGVF/Distribution.lean#L20)、[Window](VojtaGVF/Window.lean#L16)、[GraphPoint](VojtaGVF/Window.lean#L271) | 有限正則測度。全素点の離散和を共通の台として、窓の外の重みを零にする。正規化した和の極限、開閉集合への制限、[`Window.withDensity`](VojtaGVF/Window.lean#L246) による測度の等式、グラフ上の一点の質量を検査。 |
| 同時実現 | [`Adelic.jointSpace`](VojtaGVF/Realization.lean#L63)、[Envelope](VojtaGVF/Distribution.lean#L181) | 可算部分体と可算個のテストごとに一つの空間を作る。各テストには絶対値の加重和の上界が必要。全定数体が可算とは仮定しない。 |
| 式 (2.9) | [`Bounded.gamma_limit`](VojtaGVF/Residue.lean#L238)、[Values](VojtaGVF/Residue.lean#L269)、[`Projective.cutoff_formula`](VojtaGVF/JointHeight.lean#L432) | 離散・稠密・自明の三場合。切断には周囲の**完備剰余体**の値群を使う。斉次式ごとに次数を変えてよい。下記の `homogeneous_cutoff` が原始化と剰余体での判定を含む。 |
| $2^{n+1}$ と素数列 | [`PrimeExample.no_recovery`](VojtaGVF/PrimeExample.lean#L177)、[`PrimeExample.different_groups`](VojtaGVF/PrimeExample.lean#L283) | $\mathbf Q(T)$ 上の全有限タプルの高さが一致し、$\{0,\infty\}$ の切断計数は $0$ と $1$。素因数の列が定める点で、生成体の対数値群は両方とも巡回群、周囲の値群はそれぞれ $\mathbf R$ 全体と離散群になる。 |
| 生成切断列とモデル | [LinearSystem](VojtaGVF/LinearSystem.lean#L14)、[Sections](VojtaGVF/LineHeight.lean#L16)、[LineHeight](VojtaGVF/LineHeight.lean#L107)、[Cartier](VojtaGVF/LineHeight.lean#L167)、[ClosedSet](VojtaGVF/LineHeight.lean#L342) | 生成系の変更、差の独立性、引き戻し、有効性、台による切断計数。[`multiplicity_lim`](VojtaGVF/LinearSystem.lean#L358) は重複度を含む計数の極限。[特殊化](VojtaGVF/Specialization.lean) は有限個の等式、逆元、整性条件を指定して扱う。 |

#### ファイバーの上で関数環をどう取るか

全素点の離散和を $I$、上限有界な直積を $\mathscr A$ とし、$Y=X_\omega\subset\beta I$ とします。[`Adelic.System.vanishing_iff`](VojtaGVF/Adelic.lean#L332) は $J_Y=\bigcap_{\xi\in Y}\ker|\cdot|_\xi$ を、任意の正の誤差に対して $\omega$ に属する段階の集合上で全素点一様にその誤差より小さい列として特徴づけます。[`section_complete`](VojtaGVF/FibreAlgebra.lean#L187) と [`sectionSpectrum`](VojtaGVF/FibreAlgebra.lean#L195) は $\mathscr A/J_Y$ が商ノルムで完備であり、その有界な乗法的半ノルム全体が点ごとの収束の位相で $Y$ と同相であることを示します。

$$
\lim_{\nu\to\omega}\sup_w |a_{\nu,w}|_w^{1/s_{\nu,w}}
=\|a\bmod J_Y\|_{\mathrm{quot}}
=\max_{\xi\in Y}|a|_\xi.
$$

左の等号は [`section_limit`](VojtaGVF/FibreAlgebra.lean#L221)、右は [`norm_max`](VojtaGVF/FibreAlgebra.lean#L67) です。右の等号で $|a|_\xi\le C$ が全点で成立するとき、$|a_{\nu,w}|_w^{1/s_{\nu,w}}\le C+\varepsilon$ の範囲の指示関数を掛ければ、商での値を保ったまま上限ノルムを $C+\varepsilon$ 以下にできます。この議論は対角像の外の切断にも使えます。体からの対角像での値が高さの積分に使う絶対値そのものであることは [`section_eval`](VojtaGVF/FibreAlgebra.lean#L201) で確認できます。

#### 原始化と方程式の選び方

- [`Projective.homogeneous_cutoff`](VojtaGVF/Primitive.lean#L227) は、有限個の斉次多項式 `MvPolynomial` を入力にして式 (2.9) を与えます。各有限素点で点の座標と各方程式の係数をそれぞれ原始化し、実際の剰余体の中ですべての方程式を評価します。点で零になる式もここでは残し、対数を使う局所 Weil 関数を作るときだけ外します。仮定は $x\notin D$ で、少なくとも一つの式の値が非零であれば十分です。
- [`Projective.sameLocus_iff`](VojtaGVF/ReducedEquations.lean#L183) は、同じ射影零点集合を定めるかどうかを一つの代数閉拡大で判定します。原点での挙動は異なってかまいません。非零座標 $X_i$ を選び、$X_i$ を掛けた式に零点定理を適用します。
- [`Projective.SameLocus.discrepancy`](VojtaGVF/ReducedEquations.lean#L233) は、小さい係数体上で零点集合の等しい二つの方程式系について、接触する素点集合の**対称差**の重みが $o(H)$ になることを示します。各退化点で一つの剰余体と点を選ぶ `reduce_all`、切断後の密度がほとんど至る所で一致する `SameLocus.ae`、その差の絶対値の積分公式の順で読みます。係数に小ささの仮定があるのはこの比較です。

#### 測度を作り直すときと、重複度を忘れるとき

- [規格化の変更](VojtaGVF/Normalization.lean) では、同じ全素点集合に対する二つの規格化 $s,t$ を比較します。$\rho_s=\lim s/(s+t)$ と書くと、$\mu_s=\rho_s(\mu_s+\mu_t)$ です。同じ量 $d$ の規格化極限 $g_s=\lim d/s$ と $g_t=\lim d/t$ があれば $\rho_sg_s=\rho_tg_t$ となり、正の部分を掛けた二つの測度は全 Borel 集合上で等しくなります。負の部分は $-d$ に適用します。
- 値群の一段の大きさ $\gamma$ 自体の比較には $0\cdot\infty$ に注意します。[`gap_change`](VojtaGVF/Normalization.lean#L182) はこの積の不連続点を除いた等式です。[`cutoff_change`](VojtaGVF/Normalization.lean#L202) では、有限段で同じ切断を表す二つのテストに対して、例外なく密度を掛けた測度の一致が得られます。可算体の取り直しも許します。
- [重複度の扱い](VojtaGVF/Multiplicity.lean) では、素点の重み $c$ と重複度込みの重み $mc$ から得る測度をそれぞれ $\mu,\tau$ とします。`Mass.recover` は $\tau$ に連続な密度を掛けて $\mu$ の接触部分を復元します。逆向きの問題について `Mass.escape_criterion` と `Mass.ac_iff_tail` は、$\tau\ll\mu$ と $\tau\{m\to\infty\}=0$ が同値で、さらに $m>B$ の部分の重複度込みの総質量が $\omega$ に沿って一様に小さくなることとも同値であると示します。先に各 $B$ を固定して $\omega$ 極限をとり、その後で $B\to\infty$ とします。

#### 評価体を動かすことと、固定した数体を添加すること

§2 末尾の注意も検証しました。$L/K$ 上の点を比較するときは、同じ点、同じ局所関数を使い、$w\mid v$ で局所関数を $v$ から $w$ に引き戻します。$c_w=n_w\log p/e_{w/p}$ と書きます。

- [有限段の比較](VojtaGVF/Tower.lean) では $\sum_{w\mid v}e_{w/v}c_w=c_v$ です。切断計数の差は接触がある場所に限って $\sum_w(e_{w/v}-1)c_w$ をとったものです。`count_eq_iff` は、差が消えることと接触した全ての場所での相対不分岐が同値であると示します。
- [相対 different](VojtaGVF/RelativeDifferent.lean) から、$0\le N^{(1)}_K-N^{(1)}_L\le d(L)-d(K)$ が従います。次数制限や定数誤差はありません。`count_plus_disc` は $N^{(1)}+d$ が減少しないことです。比較の方向から、拡大先での上界だけを使って元の体での (V) を導くことはできません。
- [固定数体の合成](VojtaGVF/FixedCompositum.lean) で $L=KM$ とし $M$ を固定すると、相対分岐する可能性がある有理素数は $M$ だけで決まる有限集合に属し、判別式差も $M$ のみに依存する定数で上から抑えられます。$K,M$ の線形無関連性は仮定しません。
- [動く二次拡大](VojtaGVF/MovingQuadratic.lean) では有理点 $p$ と境界 $0$ に対し、$\mathbf Q$ と $\mathbf Q(\sqrt p)$ 上の切断計数は $\log p$ と $(\log p)/2$ になります。この差を $o(\log p)$ と扱うことはできません。
- [退化空間への移行](VojtaGVF/Projection.lean) では基礎の超フィルターを同じものに固定します。上下の評価体の列から来るファイバーの間に、場所の制限による連続全射 $\pi$ があります。有界次数なら相対分岐指数は上の空間上の局所定数関数 $e$ になります。`project_sections` は、共通の二組の切断から定めた切断後の密度を $\ell_K,\ell_L$ として $\pi_*(e\ell_L\,\mu_L)=\ell_K\,\mu_K$ を示します。`count_limit` は次数を制限せず判別式差の規格化極限がある場合、`fixed_limit` は固定数体を添加した場合に、分岐指数を掛けない通常の積分を比較します。

### 原論文の定理 2.3 と §3

- 原稿のまま $\mathcal M_i\subset\mathbf P^1(k)$ を入力したい場合は [`Marked.PLine.joint_projective`](VojtaGVF/ProjectiveMarks.lean#L156) を見てください。$\mathbf P^1(k)$ は `Projectivization k (k × k)`、$\mathcal M_i$ はその有限集合、$y_i$ は $L$ の元です。標点数 $d_i$ は集合の要素数から取り出すので、各座標の係数は $d_i-2$ です。右辺の $p$ は、どれか一つの $y_i$ の還元がある標点の還元と $\mathbf P^1(\mathbf F_p)$ で一致する素数です。[`hit_iff`](VojtaGVF/ProjectiveMarks.lean#L73) は無限遠点を含むこの条件と局所不等式の同値を示します。[`independent`](VojtaGVF/ProjectiveMarks.lean#L134) は斉次代表の定数倍を変えても、$\omega$ に属する一つの添字集合で、すべての素数に対して同じ点に還元されることを示します。倍率の高さの上界は不要です。
- [`Marked.joint`](VojtaGVF/Marked.lean#L360) と [`Marked.joint_by_preparation`](VojtaGVF/GainObstruction.lean#L133) が原稿の定理 3.1 の二つの証明です。`I` は座標、`Option (J i)` は $i$ 番目の標点の添字なので、標点数は $1+\#J_i$ です。各標点は線形形式の係数対で表します。[Primes](VojtaGVF/Primes.lean#L18) の `incidence` と `radical_eq` では、原始表示での還元の一致を整除条件に直し、いくつの接触が同時に起きても各素数は一回数えます。
- [`Marked.joint_on_fibre`](VojtaGVF/Primes.lean#L432) の結論 `OnFibre` は、同じ測度で左辺の高さの和と右辺の切断した最大値を積分します。さらに、[`Marked.contact_measure`](VojtaGVF/Primes.lean#L314) では、接触の有無を重みに反映した別の測度で、右辺が接触の和集合の質量に等しいことを示します。両方の測度を載せる空間は共通です。
- [`MovingExample.counterexample`](VojtaGVF/MovingExample.lean) は $(2^\nu,\nu 2^\nu)$ に標点 $\{0,1,\infty\}$ と $\{0,\nu,\infty\}$ を与えた反例です。添字を $\nu=n+1$ として、$\mathbf Q$ 上の独立性と $k$ 上の従属性を同時計数の定理を使わずに示します。二座標の高さの極限は各 $1$ で、接触素数はちょうど $2\nu(2^\nu-1)$ の素因数です。
- [`Marked.twoScales`](VojtaGVF/Marked.lean#L451) は標点の射影高さで仮定を述べます。標点と小さい関係式を測る尺度 $R$ を、全体の高さを測る $H$ より小さくできる形です。これを使う [`finiteCriterion`](VojtaGVF/Marked.lean#L467) では $D$ を $\delta$ より**先に**選びます。[`NoRelation D B`](VojtaGVF/Independence.lean#L27) は総次数 $D$ 以下で係数の絶対値がすべて $\exp B$ 未満の非零関係を排除します。$b_D\ge B$ に対応する端点を含みます。
- [Independence](VojtaGVF/Independence.lean#L189)、[Avoid](VojtaGVF/Avoid.lean#L20)、[Append](VojtaGVF/Avoid.lean#L219)、[Moving](VojtaGVF/Moving.lean#L15)、[Sequential](VojtaGVF/Marked.lean#L523) で、有限次数の独立性判定、候補からの回避、動く写像、通常の列での不等式を扱います。上記の有限次数版の証明には超フィルターを使います。付録 C の部分列の議論は下にまとめました。具体的な次数の計算は扱いません。

### §§4–5 補間と有理点

- §4 冒頭の「標点の分裂」は [`Marked.split_fibre`](VojtaGVF/SplitPolynomial.lean#L101) と [`Marked.nonsplit_limit`](VojtaGVF/MarkedFibre.lean#L421) に対応します。$k$ を標数零の任意の体として、$R$ と有限標点 $S$ を選び、$E=\prod_{b\in S}(R-b)/R'$ が平方因子を持たず次数 $(\#S-1)\deg R+1$ であることを示します。$\infty$ を加えたものが原稿の $E_i$ です。各 $D_i$ に $\infty$ を含めるかどうかは独立に指定できます。
- [`remove_extra`](VojtaGVF/MarkedFibre.lean#L342) では接触の深さ $t$ から切断値を引いた $t-\min(t,\gamma)$ の単調性と積公式を用います。有限段の [`meets`](VojtaGVF/MarkedFibre.lean#L249) は、各斉次式の係数と各点をその場所で正規化した後、どれか一つでも零に還元されるかを検査します。[`divisorRadical`](VojtaGVF/MarkedFibre.lean#L331) は複数の因子に同時に接しても各素数を一度だけ数えます。
- [`Marked.separated_limit`](VojtaGVF/SeparatedCharts.lean#L138) は $f_{b,i}\in k(x_i)$ という条件だけで変数の分離を表し、$s(S)=O(H)$ の下で式 (4.1) の両辺を $H$ で割った極限を比較します。全候補に共通の被約因子を [`separated_envelope`](VojtaGVF/SeparatedCharts.lean#L74) で先に選ぶため、各場所で最大をとっても費用は増えません。この証明は動く標点の `Marked.integralBound` から始まり、一般の `Charts.jacobian` を使わないことを依存関係の検査に含めました。
- [CRT](VojtaGVF/CRT.lean#L38)、[CRTSelection](VojtaGVF/Moving.lean#L296)、[Approximation](VojtaGVF/Moving.lean#L380) は、中国剰余定理で各素数ごとに指定した $0,1$ に近付ける部分です。$2$ を素数集合に含め、係数の局所費用と無限素点の下限を足してから合同精度を切り上げます。`CRT.switching` は正規化した分子・分母を与えたとき、超越的な選択と対数和の誤差 $\eta H+\log 2$ を同時に保証します。`CRT.sequential` は通常の列で次数ごとの条件を保存します。
- 固定係数の部分では [PrecisionChoice](VojtaGVF/CRT.lean#L264) の `Switching.generic` が、可算個の例外を避ける条件と $k(x)$ 上の超越性を同時に満たす整数列を与えます。素点ごとに必要な対数精度 $q_v$ を受け取り、無限素点を含む符号付きの損失の和を $\eta H$ 以下に抑えます。[Switch](VojtaGVF/Switch.lean#L170) の `canSwitch` は、補間で増える素数の費用を補助チャートの寄与で払います。[Generated](VojtaGVF/Switch.lean#L279) の `rational` は OAI 版の生成元、補間、帰納法、付値による支配の補題をつなぎます。主定理から既存の `Stage.canSwitch` を参照した場合や、整数ヤコビアン評価のモジュールを import した場合に検査が失敗します。
- [RootEstimate](VojtaGVF/Switch.lean#L30) は補題 4.1 の定数をそのまま用いた評価です。根を含む体で Taylor 展開し、有限素点で階乗の絶対値が $1$ のときの帰結 `gain` も検査します。主定理では OAI のモニック補間が持つ付値環での証明を使います。
- 補題 4.2 の $k$ 上での主張を読むときは、[`Bonus.interpolate`](VojtaGVF/Endpoints.lean#L272) と [`Valid.bonus`](VojtaGVF/Lower.lean#L317) を合わせます。前者は三種類の生成元ごとに $0,1,\infty$ で所定の値をとる有理関数族を構成します。後者は、有理数列への埋め込みを選ぶ前に補助座標系と除外係数の有限リストを選びます。例外の重みは $o(H)$ で、新しい素数では $|\Delta J_\psi|_p\ge p$ を得ます。[`Lower.generated`](VojtaGVF/Words.lean#L218) は、リストの各補助座標を、厳密に低い水準の生成元の語と分離した多項式で作れることを示します。[`Generator.det`](VojtaGVF/Words.lean#L62) で各変換の行列式も計算します。補間には OAI 版に合わせた有理関数を使います。例えばモニックの場合に $\lambda_0=t/(t-2)^2$ とします。
- 命題 4.3 に対しては、固定係数で OAI の帰納法 [`Stage.generatedJacobianBound`](../lean/OAI/NumberTheory/Vojta/Unbounded/Switch/GeneratedJacobianBound.lean) を使います。動く係数を含む有限リストの評価は [`Charts.jacobian`](VojtaGVF/Selection.lean#L311) から従います。有限拡大における絶対値の延長の選択も認めた局所最大の評価です。
- 補題 5.1 の [`Charts.uniform_domination`](VojtaGVF/Domination.lean#L418) は、正規化前の各場所での主張です。$E=M(x)$ またはその代数拡大を基礎とし、有限個の代数関数の対数ヤコビアンを、$x$ に生成元の語を施した座標系の有限リストで支配します。有限台の誤差は絶対値の延長の選択によらず一様です。[`valuative`](VojtaGVF/Domination.lean#L104) の付値には階数の制限がありません。[`Bonus.Eliminate.capture`](VojtaGVF/Elimination.lean#L211) と [`word_at`](VojtaGVF/Elimination.lean#L295) で $\mathbf Q$ 上の対数微分の等長性と OAI の `pivot` を使い、係数体 $M$ 上の付値が非自明な場合も扱います。
- 命題 5.2 の [`SmallField.logarithmic`](VojtaGVF/IntrinsicBound.lean#L203) は小さい係数体上の一般点の評価です。定理 5.3 の [`SmallField.rational_base`](VojtaGVF/IntrinsicBound.lean#L239) は $\mathbf Q$ 上の一般性で足ります。射影 SNC 対でこの定理から通常の有理点列の上極限を導くのが [`Intrinsic.rational_limsup`](VojtaGVF/IntrinsicLimit.lean#L261) です。一般の滑らかな固有 NC 対での [`Model.rational_limsup`](VojtaGVF/Consequences.lean#L221) は有界次数の経路を使います。
- 式 (5.1) の [`Coefficients.dcoeff`](VojtaGVF/Coefficients.lean#L365) は、$p:X/k\to Y/\mathbf Q$ が優越的で、$X$ の関数体が $k$ と $p^*\mathbf Q(Y)$ の生成体上代数的なとき、対数標準束の商に非零の正則切断を構成します。SNC と境界の補集合の条件を仮定し、次元差に係数の微分を使います。[`Coefficients.comparison`](VojtaGVF/Coefficients.lean#L407) は逆像境界を持つこのようなモデルを与えたときの高さと計数の比較です。定理 5.3 自体にはこのモデルを作る手順を使いません。

### §6 対数余接層の行列式と留数

定理 6.1 の入口は [`Cotangent.coherent_components`](VojtaGVF/Determinant.lean#L550) です。滑らかな射影 SNC 対上の非零準連接部分層 $G$ に対して、$\det G=(\bigwedge^{\mathrm{rk} G}G)^{\vee\vee}$ が直線束になることを [`Coherent.det_exists`](VojtaGVF/Determinant.lean#L183) で証明し、一般点で留数が消えない成分を [`Counts`](VojtaGVF/Determinant.lean#L516) で特定します。指定した数体への基底変換後に、該当成分の切断計数の和で行列式の高さを抑えます。幾何的成分に分けて読む場合はそれらを定義する数体を取ります。直線束からの非零写像には [`line_components`](VojtaGVF/Determinant.lean#L561) が使えます。

[`DetInclusion`](VojtaGVF/ResidueBound.lean#L215) や `ResiduesSupportedOn` は途中の局所計算に現れます。上の定理では両方とも部分層から導きます。

### 付録 C の部分列と有理点列の不等式

次の各操作は通常の列で証明しています。特に、無限部分列を選ぶ前の列に対して極限が存在するとは仮定しません。

- [`Moving.dominant`](VojtaGVF/Moving.lean#L225) は、動く優越有理写像の下での独立性の保存です。像の次元は下げられます。関係式の次数を固定して分母を払い、代入後も非零で次数が有界、係数の対数サイズが $o(H)$ であることを使います。候補集合から新しい一変数を添加する操作は [`Avoid.append`](VojtaGVF/Avoid.lean#L282) と [`CRT.sequential`](VojtaGVF/Moving.lean#L361) です。
- [`Subsequence.rational_subsequence`](VojtaGVF/GenericSubsequence.lean#L72) は、標数零で有理点列の部分列が幾何学的整な閉部分多様体に持ち上がり、その一般点に収束することを示します。位相の可算性は不要です。[`diagonal`](VojtaGVF/GenericSubsequence.lean#L104) は別の操作で、次数を一定にし、可算個の高さや計数を同時に収束させます。各上界が有効になる時点はモデルごとに変えられます。

#### 有限個の座標からの体の構成

1. [MaximalTest](VojtaGVF/Stabilization.lean#L154) の `extract` は、あらゆる部分列の中で独立性の判定を通る座標数が最大になるように選びます。各座標を付け加えたときの可算個の判定を一つの部分列で安定させ、次数の上限が固定された関係式を取ります。
2. [Stabilization](VojtaGVF/Stabilization.lean#L18) の `Stable.prime` は、選んだ座標と係数の上の全ての有理係数多項式について、零か非零かが安定したときの主張です。`Stable.realize` は多項式の値のなす環の分数体を、やがて等しい列を同一視した芽の環に埋め込みます。一般の芽の環には零因子があります。
3. [GermRelations](VojtaGVF/GermField.lean#L18) と [GermField](VojtaGVF/GermField.lean#L99) の `Subsequence.extract_field` は、実際にこのような部分列を選び、付録の $L_0$ と $k_0$ を構成します。$k'$ は有限個の小さい係数で生成した体で、$k_0$ はその $L_0$ 内での相対代数閉包です。$k_0/k'$ と $L_0/k_0(x)$ は有限で、$x$ は元の座標から選んだ超越基底です。`FieldData.small_iff` により $k_0$ は $L_0$ の中で高さが $o(H)$ になる元全体に一致します。
4. [GermHeight](VojtaGVF/Stabilization.lean#L259) と [GermExtension](VojtaGVF/GermField.lean#L285) は有限拡大の特殊化です。$F/L_0$ に対し、拡大の全元を $\overline{\mathbf Q}$ の列の芽で実現し、各段階に次数 $[F:L_0]$ 以下の共通の数体を選びます。任意の固定した有限リストなら十分先でその数体に入ります。元の座標の高さが $O(H)$ なら、各代数関数の高さも $O(H)$ です。

5. [`Subsequence.function_field`](VojtaGVF/GenericSubsequence.lean#L184) は、一般的な有理点列と関数体の有限生成系から $\mathbf Q(Y)\hookrightarrow L_0$ を構成します。すべての有理関数について、像が評価列の芽と一致し、その像が $k_0$ に属することは対応する高さが選んだ部分列上で $o(H)$ であることと同値です。

6. [`FieldData.independent_iff`](VojtaGVF/GermIndependence.lean#L176) では、選んだ部分列を変えずに、**後から選ぶ任意の有限組** $z\in L_0^m$ に対し、$k_0$ 上の独立性と各次数での関係式の大きさに対する正の下限が同値であることを示します。ある次数で下限がなければ、さらに部分列を選び小さい係数の関係式を取ります。[`with_parameters`](VojtaGVF/GermIndependence.lean#L84) により係数と元の体を同時に実現し、[`independent_over`](VojtaGVF/GermIndependence.lean#L47) で超越基底に関する独立性を $z$ に移すと矛盾します。元の関数体の任意の有限組に対する結論は `function_field` にも含まれています。

本文と比較すると、どの非単項超フィルターで列の芽を見ても、[`FieldData.refinement`](VojtaGVF/GermIndependence.lean#L214) により $k_0$ 上の独立性が本文の $k$ 上の独立性と一致します。[`constants_iff`](VojtaGVF/GermIndependence.lean#L242) はこの埋め込みで $L_0\cap k=k_0$ となることです。この比較は 6 の結論を使って示しています。

#### 定理 5.3 とモデルの比較

[`Intrinsic.count_comparison`](VojtaGVF/IntrinsicLimit.lean#L97) は、閉集合を切り出す切断を固定すれば、切断の値からの計数とモデル上の計数との差が、評価体と点によらず有界であることを示します。[`line_limit`](VojtaGVF/IntrinsicLimit.lean#L205) と [`reduced_limit`](VojtaGVF/IntrinsicLimit.lean#L217) はこの二つの計数と高さを GVF 上の定義に結び付けます。切断を局所枠で割るときは、各段階ですべての切断を同じスカラーで補正します。

[`Intrinsic.rational_limits`](VojtaGVF/IntrinsicLimit.lean#L246) と [`Intrinsic.rational_limsup`](VojtaGVF/IntrinsicLimit.lean#L261) の経路は定理 5.3 を使います。有界次数の評価には依存しません。後者の結論は通常の列を含む任意のフィルターについて成り立ちます。証明ではフィルターを細かくした各超フィルターで極限を比較します。付録 C の反例列の処理を最後まで超フィルター抜きでつなぐ別証明は検査していません。

### §§7–9 と算術入力の範囲

- 補題 7.1 の [`LogFibre.short_iff`](VojtaGVF/TangentMod.lean#L168) と [`modCoordinates_bijective`](VojtaGVF/TangentMod.lean#L254) は、接格子を $p$ で割った商での合同を座標で記述します。[`EulerClass.orders`](VojtaGVF/TangentMod.lean#L298) はさらに極大イデアルで割ったときの接触次数の式です。
- 補題 7.2 の [`LogFibre.determinant_height`](VojtaGVF/Plucker.lean#L233) は任意の階数の行列式の高さを評価します。[`exists_system`](VojtaGVF/ShortTangent.lean#L190) は対数余接層と双対に共通の捻りを選び、[`chart_operator`](VojtaGVF/ChartNorm.lean#L378) は局所座標で評価を比較します。
- 定理 7.3 の [`LogFibre.short_tangent`](VojtaGVF/ShortTangent.lean#L237) は、生成系の与えるノルムを使った対数接空間での主張です。[`ShortBasis`](VojtaGVF/ShortTangent.lean#L44) は各ベクトルと有理素数 $p$ ごとに一つの $c_{i,p}\in\mathbf F_p$ を選び、すべての $w\mid p$ で同時に合同を課します。主定理の行列式計算はこれと共通の関数体版 `Descent.short_basis` を直接使います。
- 命題 7.4 の [`LogFibre.rational_lines`](VojtaGVF/ProjectiveLine.lean#L136) は、各有理点の対数余接空間の射影空間に属するすべての直線に対する同時の不等式です。[`lineHeight`](VojtaGVF/ProjectiveLine.lean#L36) は、捻りの直線束を生成する切断の高さから、直線の代表ベクトルを双対の生成系で評価した組の射影高さを引いたものです。[`lineDetects`](VojtaGVF/ProjectiveLine.lean#L65) とともに、代表の定数倍への不変性を証明して射影空間上に定義しています。固有なパラメータ空間上で直線が階数 1 の部分束で与えられる場合は [`tautological`](VojtaGVF/ProjectiveLine.lean#L162) で、その行列式の Weil 高さとの差が一様有界であることも確認できます。
- 命題 7.4 の「検出」は [`LogFibre.weighted_residues`](VojtaGVF/Subspace.lean#L491) で、零でない正規化因子を選んだ後に剰余体で $\sum_j n_{j,w}\overline u_j\ne0$ となることに一致します。枝同士の打ち消しが残ります。[`movingHeight`](VojtaGVF/MovingHeight.lean#L170) は、固有射 $f:Y\to X$ と茎で分裂する部分束 $W\subset f^*\Omega^1_X(\log D)$ を与えたとき、全ての持ち上げについて $\det W$ の高さを判別式と検出した素点の計数で一様に抑えます。Grassmann 多様体のスキームとしての構成自体は含めていません。
- §8 で使う [`Tame.unique`](VojtaGVF/TameSymbol.lean#L302) や [`Tame.relation`](VojtaGVF/LogRelation.lean#L243) は、十分大きい $p$ で $e_w<p$ の場合に、整数環を $p$ で割って Euler 演算を構成し、微分の関係式を合同に移すために使います。極大イデアルまで落とした $\operatorname{ord}_w/e_w$ より強い合同が必要です。
- 命題 9.1 の [`LogFibre.asymptotic`](VojtaGVF/MovingHeight.lean#L238) は、SNC 射影対について上の短い基底と最高次外積から直接導きます。ここでは判別式の増大条件を課しません。主定理やその関数体版の行列式評価をこの証明が呼び出すと検査に失敗します。

#### 代数点での極限と式 (9.4)

[代数点での極限](VojtaGVF/PointLimit.lean) では、(V) と同じ `AlgPt π` の族 $x_i$ をとり、台が一般点に収束すること、最小定義体 $F_i$ の相対次数に上限があること、$H_i\to\infty$ と $h_A(x_i)\le C H_i$ を仮定します。$F_i$ 上の点に移すときは [`absolute_degree`](VojtaGVF/PointLimit.lean#L51) で絶対次数を抑え、Weil 高さの有界差は [`Model.normalize_error`](VojtaGVF/ModelCount.lean#L33) で処理します。

- [`BoundaryModel.spectral_formula`](VojtaGVF/PointLimit.lean#L92) はさらに $d(F_i)=O(H_i)$ のもとで、高さと計数を同じファイバー上の積分で表示します。結論中の [`Model.Formula`](VojtaGVF/Atlas.lean#L108) の `inequality` が式 (9.4) の不等号です。関数 $a,\ell,k$ はそれぞれ高さの局所項、境界の局所 Weil 関数、$e-1$ を表します。測度とこれらの関数を決めた後に、別の固定した計数モデル、境界の閉集合、判別式の定数差 $\delta$ を選べます。
- [`asymptotic_limsup`](VojtaGVF/PointLimit.lean#L151) と [`vertical_limsup`](VojtaGVF/PointLimit.lean#L161) は、判別式の増大条件なしに任意のフィルターで上極限を評価します。後者は垂直成分と $\delta$ を許します。どちらの経路でも `Model.properBound` の段階から代数点に移ります。最終定理を経由しないことを `spectral_formula` と `vertical_limsup` について検査しています。

### §12.1　同時計数の差から整数座標の不等式まで

原稿の (P1) までを、同時計数の結論を使わずに検査できます。主な三段階は次の通りです。

1. [`Marked.excess_on_fibre`](VojtaGVF/Excess.lean#L365) は、各行の最大位数に対応する密度 $\ell_i$ と、その和集合に対応する切断密度 $\ell_B$ を共通の測度で積分します。[`contact_depth`](VojtaGVF/Excess.lean#L105) は原始整数一次形式の値の素因数分解にまで戻る等式です。[`density_formula`](VojtaGVF/Excess.lean#L308) は、$\ell_B=\min(\max_i\ell_i,\gamma)$ と $\ell_B\le\sum_i\ell_i$ を各点で示します。$\gamma=0$ でも $\ell_i$ を失いません。[`balance`](VojtaGVF/DepthHeight.lean#L253) では、退化後に各行で正の接触を持つ標点が高々一つになることをほとんど至るところで使い、積公式から $S=\sum_i((d_i-1)h_i+l_i)+o(H)$ を出します。$l_i$ は [`least`](VojtaGVF/DepthHeight.lean#L77) で、原始一次形式の値の絶対値の対数の最小です。ここでは標点の分離を仮定します。座標の代数的独立性は使いません。
2. [`Rounding.transfer`](VojtaGVF/Rounding.lean#L237) は、$L<\int(\sum_i\ell_i-\ell_B)\,d\mu$ を満たす任意の実数 $L$ に対して、十分大きい全ての $E$ で、固定した有限個の型、互いに素な整数 $g_\lambda$、実数の重み $w_{g_\lambda}$ を与えます。[`divides`](VojtaGVF/Rounding.lean#L127) は各型の整除、[`bound`](VojtaGVF/Rounding.lean#L166) は丸めの損失が $(r+1)S/E$ 以下であることです。
3. [`Pairs.minimize`](VojtaGVF/IntegralPairs.lean#L225) は Bézout の等式で最小の形式を行列式 $1$ の組に補います。[`Avoid.scalars`](VojtaGVF/IntegralPairs.lean#L58) と [`Pairs.rescale`](VojtaGVF/IntegralPairs.lean#L355) で、生成した体上で独立な小さい整数列を選び、$2r$ 個の座標の独立性を示します。[`Preparation.Valid`](VojtaGVF/Preparation.lean#L45) の `stages` は一つの添字で全ての整除が同時に成り立つことを超フィルターに沿って主張し、`entries` と `factors` は各重みを極限に結びつけます。

[`Marked.prepare`](VojtaGVF/Preparation.lean#L94) は、$a_i=\lim_\omega h_i/H$、$b=\lim_\omega R/H$、$\Delta=\sum_i(d_i-2)a_i-b$ とおき、任意の $\eta>0$ に対し十分大きい全ての $E$ で

$$
\Delta-(2r+1)\eta <
\sum_\lambda(d_\lambda^*-1)w_{g_\lambda}-\sum_j w_{x_j}
$$

を示します。$\Delta$ の符号を仮定しません。$\Delta>0$ と仮定して右辺が正になるように選ぶのが [`Marked.P1`](VojtaGVF/Preparation.lean#L131) です。この含意の仮定にはまだ同時計数の結論を使いません。

### (P1) から定理 3.1 への別証明

[`Marked.joint_by_preparation`](VojtaGVF/GainObstruction.lean#L133) は上の (P1) と [`Preparation.Valid.gain_nonpos`](VojtaGVF/GainObstruction.lean#L107) をつなぎます。原稿の §§12.2–17 の経路とは別に、§4 の評価を使って (P1) の右辺が正にならないことを示しました。要点は以下の通りです。

1. [`Frame.complete`](VojtaGVF/GainObstruction.lean#L79) で各ラベル $\lambda$ の各一次形式を、係数が小さい行列式 $1$ の整数行列に補います。これらを対角ブロックに並べて $U_\lambda$ とします。$z$ を独立な整数座標とし、$P_\lambda=\prod_j (U_\lambda z)_j$ とおくと、$g_\lambda^{d^*_\lambda}\mid P_\lambda$ です。
2. 小さい係数体上で微分すると $U_\lambda$ の係数の微分は消えます。[`relative_linear`](VojtaGVF/IntegerGain.lean#L154) は $d\log (U_\lambda z)_j$ の $dz_i$ に関する行列式が $1/P_\lambda$ であることを示します。[`linear_bound`](VojtaGVF/IntegerGain.lean#L226) でこの有限リストと恒等変換に [`Charts.jacobian`](VojtaGVF/Selection.lean#L311) を適用します。
3. [`finite_gain`](VojtaGVF/IntegerGain.lean#L115) では $g_\lambda$ を割る各素数 $p$ でラベル $\lambda$ を選びます。互いに素なので候補は一つです。局所最大は $d^*_\lambda\operatorname{ord}_p(g_\lambda)\log p$ 以上、費用は $\log p$ です。無限素点では恒等変換から $-\sum_j\log |z_j|$ が得られます。[`obstruction`](VojtaGVF/IntegerGain.lean#L290) では積公式で合計して $H$ で割り、極限に移して右辺の非正性を得ます。

この経路の §4 は固定三標点の OAI 評価から出発します。従って、動く標点についての定理 3.1 を §4 に入力する循環はありません。

### §16 行列乗算と局所近似

- [行列積の係数配列](VojtaGVF/TensorPrice.lean) を式 (16.1) の順に並べたのが `TensorGeometry.mm` です。`contract` は二つの行列との縮約が実際の行列積になること、`three_wires` は同じ配列が三辺での恒等行列の積になることを示します。`matrix_price` と `shared_price` の値は、周長を $l$ とするとそれぞれ $l\log q$ と $(l/2)\log q$ です。
- 例 16.2 の `precision` は距離 $1$ での $\operatorname{diag}(1,p^m)$ の計算です。$0<v(p)<1$ のとき、大域値から局所値を引いた $\log(2/(1+v(p)^m))$ は $m$ とともに狭義に増えます。局所標本では絶対値 $v$ にすでに指数 $\theta$ が入っています。
- [大域と局所の比較](VojtaGVF/TensorComparison.lean) で OAI の `ColdPrice.ProductFormulaAt` を使います。`comparison` は、非零テンソル $Y$、$\theta>0$、有限素点の有限集合を固定すると、各素点での差の重み付き和が $\theta\Lambda(Y)$ 以下になる標本を選べることを示します。ここで差は $\mathcal H(Y)+\theta\log^+ F_v(Y)-P_v(Y)$ です。共通分母の素因子を加え、積公式で補正するので $Y$ は数体係数でかまいません。
- [局所近似の補題 16.3](VojtaGVF/TensorEntropy.lean) の `entropy_bound` は、大域の値を数体ごとに先に選んだ上で、行列 $M$ による像が非零で、値の減少が $w[-u\log u-(1-u)\log(1-u)]/(1-u)$ 以下であることを示します。戻す行列は各素点ごとに選べます。`error_matrix` は同じ点で作用させる条件を使い、誤差の行列を $1-NM$ と書きます。幅 $w>0$ と $u=\Lambda/(Ra)<1$ を仮定し、$u=0$ も含みます。

これらは原稿の具体的な計算を照合するための定理です。主定理の依存先にある OAI の算術入力の中では、その入力に合わせた形で比較が使われます。

### 既存の算術入力

§§10–17 と付録 A–B、D–F の算術入力には、[線形形式評価](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) の依存先にある [有限障害](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/FiniteObstruction/Lists.lean) と [輸送に対する評価](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/TransportPrice/Obstruction.lean) を使います。ここでの有限障害は、Witt ベクトルの長さやパラメータを用途に合わせたリスト版です。原稿の定理 10.1 の全パラメータでの主張、付録の算術スペクトルや全素点にわたる確率分布を一度に与える ACH の一般形は検査対象に含めていません。

## 初版と経路の違い

`Marked.joint`、`Marked.joint_by_preparation`、`Charts.jacobian`、`SmallField.rational_base` は、[`Joint.bestRational`](VojtaGVF/Spectral.lean#L120) が共通の出発点です。対象となる素数の積を一つ添加して、余接空間の最高次外積にテンソル評価を使い、拡大前の積分に戻します。有界次数の結論を有理点に特殊化する循環が生じないよう、これらから `shortJacobian` と `Model.closed` に依存していないことを検査しています。

主定理の §4 の帰納法は固定三標点の OAI 版の評価から出発します。従って、定理 3.1 を証明したうえで、これを引用して原稿の順番どおりに主定理を得る構成とは異なります。主定理と定理 3.1 の両方が使うのは `Switching.rational` です。

初版 §6 は多様体上の層と葉層の定理を使います。Lean の両経路は関数体上で計量を入れた導分空間に移り、OAI の `tensorBound` の内部で傾きの正の部分と Wronskian による代数的可積分性を使います。[第二版 §6](manuscripts/v2/tex/06-slopes.tex) と [Wronskian の証明](manuscripts/v2/tex/06b-wronskian.tex) がこの部分です。§7 は座標での `MovingLine.uniform` から短い基底を得ます。動く部分束に対する `LogFibre.movingHeight` はそこから得る別の帰結です。初版 §8 の対称積の解消を経る段階は、[第二版 §8](manuscripts/v2/tex/08-lift.tex) の有限拡大の基底変換と分岐を保つ合同に置き換わります。

有効な例外集合の計算、強い Bombieri–Lang 予想、プレプリント全体の認証はこの検証の対象外です。
