#!/usr/bin/env bash
# Run after fragment.sh. The uncompressed MIT export comes from standard input.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "usage: bash audit.sh ISOLATE_DIR FRAGMENT_DIR NEW_DIR < Results-solution.ndjson" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
isolate=$(cd "$1" && pwd -P)
fragment=$(cd "$2" && pwd -P)
test -f "$isolate/PackedCheck.olean"
test -f "$fragment/delta.ndjson"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.1
test -f scripts/interfaces.lock
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lib=${LEAN_PATH:-$(lake env printenv LEAN_PATH </dev/null)}
mkdir "$3"
dest=$(cd "$3" && pwd -P)
exporter="$fragment/exporter"
bin="$exporter/.lake/build/bin"
(
  cd "$exporter"
  unset LEAN_PATH
  test "$(git rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
  python3 "$here/manifest.py"
  cp "$here/CheckTail.lean" "$here/CheckTarget.lean" "$here/CheckExact.lean" .
  if ! grep -q '^name = "checkTail"$' lakefile.toml; then
    cat >> lakefile.toml <<'EOF'

[[lean_exe]]
name = "manifest"
root = "Manifest"
supportInterpreter = true

[[lean_exe]]
name = "checkTail"
root = "CheckTail"
supportInterpreter = true

[[lean_exe]]
name = "checkTarget"
root = "CheckTarget"
supportInterpreter = true
EOF
  fi
  if ! grep -q '^name = "checkExact"$' lakefile.toml; then
    cat >> lakefile.toml <<'EOF'

[[lean_exe]]
name = "checkExact"
root = "CheckExact"
supportInterpreter = true
EOF
  fi
  cp "$here/slice/CheckSlice.lean" "$here/slice/ImportSlice.lean" .
  if ! grep -q '^name = "checkSlice"$' lakefile.toml; then
    cat >> lakefile.toml <<'EOF'

[[lean_exe]]
name = "checkSlice"
root = "CheckSlice"
supportInterpreter = true

[[lean_exe]]
name = "importSlice"
root = "ImportSlice"
supportInterpreter = true
EOF
  fi
  lake build manifest checkTail checkTarget checkExact checkSlice
) </dev/null
export LEAN_PATH="$isolate:$lib"
"$bin/manifest" "$fragment/names.txt" </dev/null > "$dest/interface.ndjson"
python3 "$here/compare.py" prepare "$dest/interface.ndjson" "$dest/reference.ndjson"
"${CXX:-c++}" -std=c++17 -O3 "$here/match.cpp" -o "$dest/match" $(pkg-config --cflags --libs simdjson)
python3 "$here/test_compare.py" "$dest/match"
python3 "$here/link.py" "$dest/match" "$dest/reference.ndjson" "$fragment/delta.ndjson" "$dest/link"
python3 "$here/prepare_tail.py" "$dest/link/boundary.json" "$fragment/delta.ndjson" \
    "$dest/link/tail.ndjson" "$dest/sparse.ndjson"
"$bin/checkTarget" "$dest/sparse.ndjson" scripts/interfaces.lock
"$bin/checkExact" "$dest/sparse.ndjson"
"$bin/checkTail" "$dest/sparse.ndjson"
zstd -q -T1 "$dest/link/tail.ndjson"
