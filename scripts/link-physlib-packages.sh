#!/usr/bin/env bash
# Optional local speed-up, not needed for a normal build.
#
# If you already have a built Physlib checkout at the pinned commit, this symlinks it and its
# packages (Mathlib, Batteries, ...) into .lake/packages, so `lake build` reuses its build
# outputs instead of downloading Mathlib and compiling Physlib again.
#
# Usage: PHYSLIB=/path/to/physlib scripts/link-physlib-packages.sh
set -euo pipefail

: "${PHYSLIB:?set PHYSLIB to the path of a Physlib checkout}"
WANT_REV=3a61c790632fbb863b1a9a0f42cb9ff83a46af4f
WANT_URL=https://github.com/leanprover-community/physlib

PHYSLIB="$(cd "$PHYSLIB" && pwd)"
rev="$(git -C "$PHYSLIB" rev-parse HEAD)"
url="$(git -C "$PHYSLIB" remote get-url origin)"
# Lake re-clones a dependency whose revision or URL differs from the manifest, so refuse to
# link a checkout that does not match exactly.
if [ "$rev" != "$WANT_REV" ]; then
  echo "error: $PHYSLIB is at $rev, expected $WANT_REV" >&2; exit 1
fi
if [ "${url%.git}" != "$WANT_URL" ]; then
  echo "error: origin of $PHYSLIB is $url, expected $WANT_URL" >&2; exit 1
fi
if [ ! -d "$PHYSLIB/.lake/packages/mathlib" ]; then
  echo "error: $PHYSLIB has no .lake/packages; run 'lake exe cache get && lake build' there first" >&2
  exit 1
fi

cd "$(dirname "$0")/.."
mkdir -p .lake/packages
ln -sfn "$PHYSLIB" .lake/packages/Physlib
for d in "$PHYSLIB"/.lake/packages/*; do
  ln -sfn "$d" ".lake/packages/$(basename "$d")"
done
ls -l .lake/packages
