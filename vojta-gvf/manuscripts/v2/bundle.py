"""Build and check the single-source and ZIP editions of the Japanese notes."""

from argparse import ArgumentParser
from pathlib import Path
import re
from zipfile import ZipFile, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "main.tex"
OUTPUT = ROOT / "output"
SINGLE = OUTPUT / "vojta-gvf-2.tex"
PDF = OUTPUT / "pdf" / "vojta-gvf-2.pdf"
ARCHIVE = OUTPUT / "vojta-gvf-2.zip"
INPUT = re.compile(r"^\\input\{(tex/[A-Za-z0-9-]+)\}\s*$")


def expand(path, seen):
    if path in seen:
        raise SystemExit(f"Repeated or cyclic input: {path.name}")
    seen.add(path)
    lines = []
    for line in path.read_text(encoding="utf-8").splitlines(keepends=True):
        match = INPUT.fullmatch(line)
        if match:
            lines.append(expand(ROOT / (match[1] + ".tex"), seen))
        else:
            lines.append(line)
    return "".join(lines)


def make_zip(chapters):
    if not PDF.is_file() or PDF.stat().st_mtime < SINGLE.stat().st_mtime:
        raise SystemExit("Compile output/vojta-gvf-2.tex in output/pdf/ first.")
    files = [
        ROOT / "README.md", ROOT / "guide.md", ROOT / "bundle.py",
        SOURCE, *sorted(chapters), SINGLE, PDF,
    ]
    with ZipFile(ARCHIVE, "w", compression=ZIP_DEFLATED) as archive:
        for item in files:
            archive.write(item, "vojta-gvf-2/" + item.relative_to(ROOT).as_posix())
    print(f"{ARCHIVE.name}  {len(files)} files")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the single-file source")
    parser.add_argument("--zip", action="store_true", help="bundle current source, notes and PDF")
    args = parser.parse_args()
    seen = set()
    body = expand(SOURCE, seen)
    if r"\input{" in body:
        raise SystemExit("A LaTeX input was left unexpanded.")
    chapters = set((ROOT / "tex").rglob("*.tex"))
    if chapters - seen:
        raise SystemExit(f"Unused sources: {sorted(f.name for f in chapters - seen)}")
    if not SINGLE.exists() or SINGLE.read_text(encoding="utf-8") != body:
        if args.check or args.zip:
            raise SystemExit("Rebuild the single-file source with python3 bundle.py first.")
        SINGLE.parent.mkdir(parents=True, exist_ok=True)
        SINGLE.write_text(body, encoding="utf-8")
    if not (args.check or args.zip):
        PDF.parent.mkdir(parents=True, exist_ok=True)
    print(f"{SINGLE.name}  {len(chapters)} inputs, {len(body.splitlines())} lines")
    if args.zip:
        make_zip(chapters)


if __name__ == "__main__":
    main()
