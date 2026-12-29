#!/usr/bin/env bash
# Run the direct composition checks first. Reuse the indexed solution archive.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'usage: bash replay.sh BASE-ARCHIVE-PREFIX DIRECT.ndjson.zst NEW-DIRECTORY' >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd -P)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
x=$3
mkdir "$x"
c++ -std=c++17 -O3 "$d/../slice/archive.cpp" $(pkg-config --cflags --libs libzstd) -o "$x/archive"
c++ -std=c++17 -O3 "$d/../slice/slice.cpp" $(pkg-config --cflags --libs libzstd simdjson) -o "$x/trace"
c++ -std=c++17 -O3 -I"$d/../slice" -I"$d/../cut" "$d/assemble.cpp" \
  $(pkg-config --cflags --libs openssl libzstd simdjson) -o "$x/assemble"
zstd -dc "$2" | "$x/archive" pack "$x/direct" 1691763039
"$x/archive" pack "$x/restore" 1692882647 <"$d/restore.ndjson"
"$x/archive" unpack "$x/restore" | cmp - "$d/restore.ndjson"
streams=("$1" "$x/direct" "$x/restore")
"$x/trace" --stats "$d/root-closed.txt" "${streams[@]}" 2>"$x/closed.trace"
cat "$x/closed.trace"
"$x/trace" "$d/restore-check.txt" "${streams[@]}" 2>"$x/restore.trace" | zstd -T1 -3 -o "$x/recovered.ndjson.zst"
cat "$x/restore.trace"
zstd -dc "$x/recovered.ndjson.zst" | "$x/assemble" "${streams[@]}" "$d/paths.ndjson" "$d/prefix.ids" >"$x/readback.ndjson"
for k in leanchecker leanchecker-paranoid; do
    echo "Running $k"
    zstd -dc "$x/recovered.ndjson.zst" | "$k" --from-export /dev/stdin
done
