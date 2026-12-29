#!/usr/bin/env bash
# Run from this directory, after prepare.sh. Verify both digests on
# the actual streams read by the kernel. Success requires all exit codes.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'usage: bash check.sh path/to/base path/to/tail prepared-directory' >&2
  exit 2
fi
root=$(cd "$(dirname "$0")" && pwd -P)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
x=$3
test -x "$x/archive"
test -f "$x/replay.plan"
(cd "$root" && lake build streamCheck)
(
  "$x/archive" unpack "$1" | python3 "$root/transfer.py" base || exit 1
  "$x/archive" unpack "$2" | python3 "$root/transfer.py" tail || exit 1
) | "$root/.lake/build/bin/streamCheck" "$x/replay.plan" /dev/stdin \
    GlnComparison.globalFixedPlace GlnComparison.sectionConjectureFor GlnComparison.goodReduction \
    GlnComparison.almostAllPlaces GlnComparison.ofOncePunctured GlnComparison.ofLocalToGlobal
echo "Verified both input digests after replay."
