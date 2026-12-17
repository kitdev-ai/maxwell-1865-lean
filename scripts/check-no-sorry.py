#!/usr/bin/env python3
"""Fail if `sorry` or `admit` appears in Lean source outside comments and strings.

Usage: python3 scripts/check-no-sorry.py MaxwellLean.lean MaxwellLean
"""
import pathlib
import re
import sys


def strip_comments(src: str) -> str:
    """Blank out `--` line comments, nested `/- -/` block comments and string literals,
    keeping newlines so line numbers survive."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth:
            if c == "/" and nxt == "-":
                depth += 1; i += 2; continue
            if c == "-" and nxt == "/":
                depth -= 1; i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth = 1; i += 2; continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if c == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append('""'); continue
        out.append(c); i += 1
    return "".join(out)


def main(paths):
    files = []
    for p in map(pathlib.Path, paths):
        files += sorted(p.rglob("*.lean")) if p.is_dir() else [p]
    bad = 0
    for f in files:
        code = strip_comments(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(code.splitlines(), 1):
            if re.search(r"(?<![\w.'])(sorry|admit)(?![\w'])", line):
                print(f"{f}:{lineno}: {line.strip()}")
                bad += 1
    if bad:
        print(f"error: {bad} occurrence(s) of sorry/admit", file=sys.stderr)
        return 1
    print(f"ok: no sorry/admit in {len(files)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["MaxwellLean.lean", "MaxwellLean"]))
