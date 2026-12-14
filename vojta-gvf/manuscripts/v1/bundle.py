"""Make the single-file Japanese manuscript, optionally bundling a compiled PDF."""

import argparse
import re
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SINGLE = ROOT / "vojta-gvf.tex"
PDF = SINGLE.with_suffix(".pdf")
INPUT = re.compile(r"^\\input\{(tex/[a-z-]+)\}\s*$")


def expand(path, parents=()):
    """Substitute an input line with the complete file, preserving blank lines."""
    if path in parents:
        raise ValueError(f"Circular input of {path.name}")
    result = []
    for line in path.read_text(encoding="utf-8").splitlines(keepends=True):
        match = INPUT.fullmatch(line)
        if match:
            result.append(expand(ROOT / (match[1] + ".tex"), parents + (path,)))
        else:
            result.append(line)
    return "".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check without rewriting")
    parser.add_argument("--zip", action="store_true", help="include the existing PDF")
    args = parser.parse_args()
    source = expand(ROOT / "main.tex")
    if r"\input{" in source:
        raise SystemExit("A LaTeX input was left unexpanded.")
    if args.check or args.zip:
        if not SINGLE.exists() or SINGLE.read_text(encoding="utf-8") != source:
            raise SystemExit("Rebuild vojta-gvf.tex and its PDF first.")
    else:
        SINGLE.write_text(source, encoding="utf-8")
    print(f"{SINGLE.name}  {len(source.splitlines())} lines")
    if args.zip:
        parts = [
            ROOT / "README.md", ROOT / "bundle.py", ROOT / "main.tex",
            *sorted((ROOT / "tex").glob("*.tex")), SINGLE, PDF,
        ]
        if not PDF.is_file() or PDF.stat().st_mtime < SINGLE.stat().st_mtime:
            raise SystemExit("Compile vojta-gvf.tex before making the archive.")
        archive = SINGLE.with_suffix(".zip")
        with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as output:
            for path in parts:
                output.write(path, Path("vojta-gvf") / path.relative_to(ROOT))
        print(f"{archive.name}  {len(parts)} files")


if __name__ == "__main__":
    main()
