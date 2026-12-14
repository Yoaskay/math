# 高さの退化と Vojta の切断高さ不等式

[**第二版 PDF**](manuscripts/v2/output/pdf/vojta-gvf-2.pdf)　[第二版と Lean の対応表](manuscripts/v2/guide.md)　[検証する定理の一覧](VojtaGVF.lean)　[Lean の実行方法](LEAN.md#実行方法)

[OpenAI の Vojta 原稿](../preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)の Theorem A のうち、有界次数の代数点に対する切断高さ不等式の存在部分を扱います。例外集合の計算と強い Bombieri–Lang 予想は範囲外です。

## 日本語原稿

| 版 | 読む | 編集する | 配布用 |
|---|---|---|---|
| [第二版](manuscripts/v2/README.md)　Lean の証明順 | [PDF](manuscripts/v2/output/pdf/vojta-gvf-2.pdf) | [親ファイル](manuscripts/v2/main.tex) ・ [各節](manuscripts/v2/tex/) | [単一 TeX](manuscripts/v2/output/vojta-gvf-2.tex) ・ [ZIP](manuscripts/v2/output/vojta-gvf-2.zip) |
| [初版](manuscripts/v1/README.md)　幾何的な再構成 | [PDF](manuscripts/v1/vojta-gvf.pdf) | [親ファイル](manuscripts/v1/main.tex) ・ [各節](manuscripts/v1/tex/) | [単一 TeX](manuscripts/v1/vojta-gvf.tex) ・ [ZIP](manuscripts/v1/vojta-gvf.zip) |

原稿は `manuscripts/` に版ごとにまとめています。編集元は各版の `main.tex` と `tex/` です。単一 TeX は分割版をまとめた生成物です。組版と再生成の手順は各版の README にあります。ZIP には組版に必要なファイルと PDF を収録しています。

### 第二版を読む順序

[共通の記号と規約](manuscripts/v2/output/pdf/vojta-gvf-2.pdf#page=3) ・ [列の体と定理 3.1](manuscripts/v2/output/pdf/vojta-gvf-2.pdf#page=14) ・ [補篇の記号](manuscripts/v2/output/pdf/vojta-gvf-2.pdf#page=53) ・ [式と記号の索引](manuscripts/v2/output/pdf/vojta-gvf-2.pdf#page=112)

- **§§1–2** で GVF と素点の退化を導入し、同じファイバーで高さと切断計数を測ります。
- **§§3–5** では三つの固定標点についての同時計数から、対数ヤコビアンの不等式を導きます。
- **§6** では傾きの正の部分を取り、Wronskian を使って葉層の代数的可積分性を証明します。[傾き](manuscripts/v2/tex/06-slopes.tex) ・ [多重線形形式](manuscripts/v2/tex/06a-multilinear.tex) ・ [Wronskian](manuscripts/v2/tex/06b-wronskian.tex) ・ [計量の移し替え](manuscripts/v2/tex/06c-polar-metric.tex)
- **§§7–8** では[動く余接直線](manuscripts/v2/tex/07-vectors.tex)から短い基底を作り、[有限拡大](manuscripts/v2/tex/08-lift.tex)と[分岐を保つ合同](manuscripts/v2/tex/08b-relation.tex)を経て[対数接空間](manuscripts/v2/tex/08d-geometric.tex)に戻ります。
- **§9** で[二つの証明](manuscripts/v2/tex/09-end.tex)を比較できます。補篇 §§10–17 は算術入力の背景を Witt 多項式やテンソルの比較からたどるための読み物です。

## Lean で検査する

リポジトリのルートで次を実行します。

```sh
cd vojta-gvf
./check.sh
```

[検証一覧と主張の型](VojtaGVF.lean) ・ [検証範囲と初版の索引](LEAN.md) ・ [境界モデルを変えた主定理 (V)](VojtaGVF/BoundaryModel.lean) ・ [積分公式による証明](VojtaGVF/TheoremA.lean) ・ [接基底による証明](VojtaGVF/GeometricTheorem.lean)

Lean ファイル内の原稿番号と検査時の表示は初版に対応します。第二版は主定理を実際に導く宣言の順に組み直しています。番号の変わった箇所は[第二版と Lean の対応表](manuscripts/v2/guide.md)から探せます。
