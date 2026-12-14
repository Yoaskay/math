#!/bin/sh
# Run from any working directory. Use the pinned Lean with an isolated Lake build.
set -eu
cd "$(dirname "$0")"
case "${1-}" in
  ""|--replay|--fresh) ;;
  *) echo 'usage: ./check.sh [--replay|--fresh]' >&2; exit 2 ;;
esac
if [ -x "$PWD/.work/lean/bin/lean" ]; then
  PATH="$PWD/.work/lean/bin:$PATH"
else
  # Use an already installed elan toolchain when available.
  export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
fi
export PATH TMPDIR="$PWD/.work/tmp" HOME="$PWD/.work/home"
export XDG_CACHE_HOME="$HOME/.cache" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
mkdir -p "$TMPDIR" "$XDG_CACHE_HOME"
test -f ../lean/OAI/NumberTheory/Vojta/Main.lean || {
  echo 'このディレクトリを OpenAI-math の lean/ と同じ階層に置いてください。' >&2
  exit 1
}
lean --version
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
  lake exe cache get
fi
log=.work/verification.log
echo "lake build → $PWD/$log"
if ! lake build >"$log" 2>&1; then
  grep -m 12 -A 4 -E 'error:|^✖' "$log" >&2 || tail -n 40 "$log" >&2
  exit 1
fi
# Keep the terminal summary short. Full signatures and dependency checks remain in the log.
grep -E '(✓ (Mathlib |定理 3.1 |主定理|VojtaGVF の)|warning:|Build completed|(Statement\.(vojta|degeneration|joint)|truncated_height_inequality|BoundaryModel\.(main|spectral_formula)|Marked\.(PLine\.joint_projective|joint_on_fibre|P1|joint_by_preparation)|Adelic\.System\.sectionSpectrum|LogFibre\.theoremA|Intrinsic\.rational_limsup).*depends on axioms)' "$log" \
  | sed -E 's/^info: VojtaGVF.lean:[0-9]+:[0-9]+: //'

# Check both proofs directly against the type from the reference.
# Only the reference theorem’s type is copied into a fresh example.
python3 - <<'PY'
from pathlib import Path

log = Path(".work/verification.log").read_text(encoding="utf-8")
lines = [s.split("checked-modules ", 1)[1] for s in log.splitlines() if "checked-modules " in s]
if len(lines) != 1:
    raise SystemExit("検査したモジュールの一覧を取得できません。")
seen = set(lines[0].split())
sources = {".".join(f.with_suffix("").parts) for f in Path("VojtaGVF").rglob("*.lean")}
if extra := sources - seen:
    raise SystemExit(f"一括検査から漏れたモジュールがあります {sorted(extra)}")
if stale := seen - sources:
    raise SystemExit(f"ソースがないモジュールがあります {sorted(stale)}")
print("✓ 実装の全 Lean ファイルを一括検査に含めました。")

def signature(path):
    text = Path(path).read_text(encoding="utf-8")
    start = text.index("theorem truncated_height_inequality :") + len("theorem truncated_height_inequality :")
    return text[start:text.index(" := by", start)]

source = signature("../lean/OAI/NumberTheory/Vojta/Main.lean")
ours = signature("VojtaGVF/TheoremA.lean")
if source.split() != ours.split():
    raise SystemExit("Theorem A の型が比較元と一致しません。")
Path(".work/Compare.lean").write_text("""import VojtaGVF.GeometricTheorem
namespace OAI.NumberTheory.Vojta
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Comparison
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
example :""" + source + """ := VojtaGVF.truncated_height_inequality
example :""" + source + """ := VojtaGVF.LogFibre.theoremA
end OAI.NumberTheory.Vojta
""", encoding="utf-8")
PY
lake env lean -DautoImplicit=false .work/Compare.lean
echo '✓ Theorem A の型と一致。比較元の名前空間で二つの証明を型検査しました。'
case "${1-}" in
  --replay)
    echo 'leanchecker で各実装を再検査中…'
    lake env leanchecker --verbose VojtaGVF >.work/replay.log
    python3 - <<'PY'
from pathlib import Path
lines = Path(".work/replay.log").read_text(encoding="utf-8").splitlines()
replayed = {s.split()[1] for s in lines if s.startswith("replaying ")}
targets = {"VojtaGVF"} | {".".join(f.with_suffix("").parts) for f in Path("VojtaGVF").rglob("*.lean")}
if targets != replayed:
    raise SystemExit(f"再検査したモジュールとソースの差があります {sorted(targets ^ replayed)}")
print(f"✓ 一覧を含む {len(targets)} モジュールを再検査しました。")
PY
    ;;
  --fresh)
    echo 'leanchecker で依存先も含めて空の環境から再検査中…'
    lake env leanchecker --verbose --fresh VojtaGVF
    ;;
  *) exit 0 ;;
esac
echo '✓ leanchecker による再検査も完了しました。'
