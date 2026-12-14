# 高さの退化と Vojta の切断高さ不等式

[PDF を読む](vojta-gvf.pdf) ／ [単一ファイル版の LaTeX](vojta-gvf.tex) ／ [分割版の親ファイル](main.tex)

[OpenAI の Vojta 原稿](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)（2026年12月11日版）の Theorem A から、有界次数の点に対する切断高さ不等式の存在部分を取り出した日本語の研究ノートです。一般の固有対への降下と、正次元で加法定数を指定できることまで扱います。例外集合を計算する手続き、証明探索、強い Bombieri–Lang 予想は対象外です。

## 最初に読む場所

| 関心 | 本稿の箇所 | 内容 |
|---|---|---|
| 全体の見取り図 | 冒頭と付録 G | 三標点の例、論証の順序、原論文の番号との対応 |
| GVF と退化 | §§1–2 | 高さが有界な列の体、定数体、素点の有界直積、完備剰余体による切断 |
| 原論文の定理 2.3 | 定理 3.1、例 3.2、付録 C | 一つの素数を一回だけ数えること、小さい係数での独立性、有限次数での定式化 |
| 一般の多様体 | §§4–9 | 対数ヤコビアン、傾きと留数、双対格子、共役点、判別式 |
| 整数と Witt ベクトル | §§10–14 | 同時整除、非消滅、二つのジェットの比較 |
| 行列乗算との接点 | §16.1–16.2、§17 末尾 | 三角形と共有添字、二点の例、四点で標的の位置を復元する議論 |
| 有限行列の障害定理 | §§15–17、付録 A–B | 合同を保つ輸送、局所値、剰余体、偏極と凸性 |
| テンソルの比較定理 | 付録 D–F | 算術的な平面、正方形上の拡大、局所汎関数の分布 |

本文では非単項超フィルターを選び、Berkovich スペクトルのファイバーで高さと切断計数を表します。式 (2.9) の切断の閾値は周囲の完備剰余体の値群から求めます。点が生成する部分体の GVF 構造だけでは切断計数を復元できません。式 (9.4) は判別式の寄与まで含めた表示です。付録 C.3–C.5 では反例列を通常の部分列だけで扱う経路も示しました。

原論文、同じ論文集の補助論文と本稿の議論の区別は付録 G に記しました。特に算術的な漸近スペクトルにおける平面の存在、符号テンソルの評価、葉層の代数的可積分性などは外部定理として使います。原稿に記載した外部定理と、次の Lean 版で実際に使う入力には違いがあります。

## Lean で検査する

OpenAI-math のチェックアウトで、次を実行してください。

```sh
cd vojta-gvf
./check.sh
```

[検証一覧と主張の型](VojtaGVF.lean) ／ [実行方法・原稿との対応・検証範囲](LEAN.md) ／ [原稿の (V)](VojtaGVF/BoundaryModel.lean) ／ [積分公式を使う証明](VojtaGVF/TheoremA.lean) ／ [短い接ベクトルを使う証明](VojtaGVF/GeometricTheorem.lean)

Lean 版では、退化空間とその測度を構成し、有界次数の切断高さ不等式を証明します。§12.1 の余剰公式、整数座標の不等式 (P1) への帰着、そこから定理 3.1 を導く別証明も検査します。主定理の二つの証明をそれぞれ OpenAI 版 Theorem A の型と照合します。原稿と証明経路が異なる箇所があります。以下の組版用 ZIP には Lean プロジェクトを含めていません。

## 組版と編集

単一ファイル版には図と文献も含まれています。TeX Live 2023 の LuaLaTeX、LuaTeX-ja、ltjsarticle、TikZ、原ノ味フォントで組版を確認しました。BibTeX や画像ファイルは使いません。

```sh
latexmk -lualatex -halt-on-error -interaction=nonstopmode vojta-gvf.tex
```

latexmk を使わない場合は、相互参照が収束するまで `lualatex vojta-gvf.tex` を繰り返してください。分割版は同じ手順で `main.tex` を組版します。

分割版を編集する場合は `main.tex` と `tex/` を変更し、次の手順で単一ファイル版と ZIP を再生成できます。`python3 bundle.py` は `vojta-gvf.tex` を上書きします。単一ファイル版だけを編集した場合は実行しないでください。

```sh
python3 bundle.py
latexmk -lualatex -halt-on-error -interaction=nonstopmode vojta-gvf.tex
python3 bundle.py --zip
```

`python3 bundle.py --check` では、単一ファイル版が分割版を展開した内容と一致するか、書き換えずに確認できます。
