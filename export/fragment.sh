#!/usr/bin/env bash
# Run in the cached AnabLab checkout, using an isolated build from verify_direct.py.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "usage: bash fragment.sh ISOLATE_DIR GRAPH_TAR NEW_DIR" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
isolate=$(cd "$1" && pwd -P)
graph=$2
test -f "$isolate/PackedCheck.olean"
test -f "$isolate/GlnTransport.olean"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 - "$graph" <<'PY'
import hashlib, sys
h = hashlib.sha256()
with open(sys.argv[1], "rb") as f:
    while chunk := f.read(1 << 20):
        h.update(chunk)
if h.hexdigest() != "564bc1dae8526eff15cf2af63336f0d175245f4923b937a9504a7ca6af735431":
    raise ValueError("declaration index archive checksum mismatch")
PY
lib=${LEAN_PATH:-$(lake env printenv LEAN_PATH)}
mkdir "$3"
dest=$(cd "$3" && pwd -P)
tar -xOf "$graph" gln-dependency-graph/graph/dn.tsv.zst |
  zstd -dc | LC_ALL=C awk -F '\t' '{ for (i = 2; i <= NF; ++i) print $i }' > "$dest/names.txt"
git clone --branch v4.34.0 --depth 1 https://github.com/leanprover/lean4export.git "$dest/exporter"
(
  cd "$dest/exporter"
  unset LEAN_PATH
  test "$(git rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
  cp "$here/Delta.lean" "$here/CheckDelta.lean" .
  cat >> lakefile.toml <<'EOF'

[[lean_exe]]
name = "delta"
root = "Delta"
supportInterpreter = true

[[lean_exe]]
name = "checkDelta"
root = "CheckDelta"
supportInterpreter = true
EOF
  lake build delta checkDelta lean4export
)
bin="$dest/exporter/.lake/build/bin"
export LEAN_PATH="$isolate:$lib"
"$bin/delta" "$dest/names.txt" > "$dest/delta.ndjson"
"$bin/checkDelta" "$dest/delta.ndjson" | tee "$dest/fragment.log"
zstd -q -T1 -2 "$dest/delta.ndjson"
