# 高さの退化と Vojta の切断高さ不等式　第二版

[**PDF を読む**](output/pdf/vojta-gvf-2.pdf) ・ [第二版と Lean の対応表](guide.md) ・ [単一ファイル版 TeX](output/vojta-gvf-2.tex) ・ [分割版の親ファイル](main.tex)

有界次数の代数点に対する切断高さ不等式の非有効版を、Lean の二つの証明に沿って解説した日本語の研究ノートです。射影高さ、関数体、局所環と Kähler 微分を予備知識とし、GVF、大域次数、商の傾きは定義から扱います。複素解析やモデル理論の予備知識は要りません。

## 読み方

[共通の記号と規約](output/pdf/vojta-gvf-2.pdf#page=3) と [補篇の記号](output/pdf/vojta-gvf-2.pdf#page=53) には、各ページ下のリンクから戻れます。[定理 3.1](output/pdf/vojta-gvf-2.pdf#page=14) と同じページに、列の体 `k ⊂ L` と接触集合の質量の定義があります。

| 目的 | PDF | 最初に確かめること |
|---|---|---|
| 主定理と証明の動機 | [pp. 1–5](output/pdf/vojta-gvf-2.pdf#page=1) | 共通の分母が外積で一度だけ残る理由 |
| GVF と退化 | [§§1–2](output/pdf/vojta-gvf-2.pdf#page=6) | 列の体の等号、局所的な極限、切断の一段の違い |
| 三標点の算術 | [§§3–5](output/pdf/vojta-gvf-2.pdf#page=14) | 定理 3.3 を入力に式 (5.5) を得るまで |
| 傾きと代数的可積分性 | [§6](output/pdf/vojta-gvf-2.pdf#page=25) | 正傾き部分が括弧に閉じ、有理第一積分が十分ある理由 |
| 動く余接直線 | [§7](output/pdf/vojta-gvf-2.pdf#page=36) | 双対格子の最短ベクトルと留数の相殺 |
| 有界次数の点 | [§8](output/pdf/vojta-gvf-2.pdf#page=41) | 係数体、共通の枠、素数を法とする合同、短い接基底 |
| 二つの証明の結び | [§9](output/pdf/vojta-gvf-2.pdf#page=49) | 交代性、判別式の係数一、一般の固有対への押し下げ |
| Witt ベクトル、行列乗算と算術の関係 | [補篇](output/pdf/vojta-gvf-2.pdf#page=53) | §§10–17 の読み方、§16 のテンソルの共有添字 |
| §6 の補助定理 | [付録 G・H](output/pdf/vojta-gvf-2.pdf#page=105) | 整係数を保つ消去、傾きの計算に用いる旗 |
| 動く標点の定理 3.1 | [付録 I](output/pdf/vojta-gvf-2.pdf#page=110) | 本文で得たテンソル評価から動く標点の場合を導く |
| 式と記号の索引 | [付録 J](output/pdf/vojta-gvf-2.pdf#page=112) | 主証明で使う量と式、外部の入力と Lean の検査範囲 |

初読では §5.4 の式 (5.5) を認めて §§6–9 に進めます。§6 で多重線形形式の評価を使うときは、まず補題 6.7 の重みが商の次数に掛かることを確かめ、旗の構成は後で付録 H に戻るのがおすすめです。付録 G の消去は §§5、6、8 に共通です。

本文では固定三標点の算術評価を入力とし、その背景を補篇と付録 A–F で扱います。例外集合の計算や強い Bombieri–Lang 予想は扱いません。

## 編集と配布

このディレクトリの `main.tex` と [tex/](tex/) が編集元です。本文と補篇には節番号を、付録には英字を付け、節の途中で読み込むファイルはさらに小文字で区別しています。たとえば第6節は [06](tex/06-slopes.tex) → [06a](tex/06a-multilinear.tex) → [06b](tex/06b-wronskian.tex) → [06c](tex/06c-polar-metric.tex) の順です。

[対応表](guide.md) には節別の TeX の行と、参照する Lean の宣言へのリンクがあります。配布用 ZIP の中でも原稿を単独で組版できます。Lean 実装へのリンクを開くときはリポジトリ内の対応表を使ってください。

TeX Live 2023 の LuaLaTeX、LuaTeX-ja、ltjsarticle、TikZ、原ノ味フォントで確認しました。図と文献を LaTeX に含めています。分割版を確認するには、このディレクトリを作業場所にして次を実行します。

```sh
latexmk -lualatex -halt-on-error -interaction=nonstopmode -outdir=build main.tex
```

単一ファイル版を作り直すには次の順に実行します。`output/vojta-gvf-2.tex` は分割版から生成されます。PDF と ZIP は同じ単一ファイル版を使います。

```sh
python3 bundle.py
latexmk -lualatex -halt-on-error -interaction=nonstopmode -outdir=output/pdf output/vojta-gvf-2.tex
python3 bundle.py --check --zip
```

`python3 bundle.py --check` は分割版と単一ファイル版を照合します。単一ファイル版だけを手元で使う場合は、空のディレクトリにその TeX をコピーし、そこで `latexmk -lualatex vojta-gvf-2.tex` を実行できます。
