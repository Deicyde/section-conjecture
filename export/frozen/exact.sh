#!/usr/bin/env bash
# From the AnabLab checkout. EXPORTER is the scratch clone from fragment.sh.
set -euo pipefail
if [[ $# != 2 && ( $# != 3 || "${3:-}" != --joint ) ]]; then
    echo 'usage: bash exact.sh EXPORTER readback.ndjson [--joint]' >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd -P)
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.1
test -f scripts/interfaces.lock
test -s "$2"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lib=${LEAN_PATH:-$(lake env printenv LEAN_PATH </dev/null)}
(
    cd "$1"
    unset LEAN_PATH
    test "$(git rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
    cp "$d/CheckRestored.lean" .
    if ! grep -q '^name = "checkRestored"$' lakefile.toml; then
        cat >>lakefile.toml <<'EOF'

[[lean_exe]]
name = "checkRestored"
root = "CheckRestored"
supportInterpreter = true
EOF
    fi
    lake build checkRestored
) </dev/null
LEAN_PATH="$lib" "$1/.lake/build/bin/checkRestored" "$2" scripts/interfaces.lock "${@:3}"
