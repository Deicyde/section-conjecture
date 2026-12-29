#!/usr/bin/env bash
# Use the indexed solution archive already authenticated by audit.sh.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'usage: bash trace.sh BASE-ARCHIVE-PREFIX direct.ndjson.zst NEW-DIRECTORY' >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd -P)
x=$3
mkdir "$x"
c++ -std=c++17 -O3 "$d/../slice/archive.cpp" $(pkg-config --cflags --libs libzstd) -o "$x/archive"
c++ -std=c++17 -O3 "$d/../slice/slice.cpp" $(pkg-config --cflags --libs libzstd simdjson) -o "$x/trace"
zstd -dc "$2" | "$x/archive" pack "$x/direct" 1691763039
"$x/archive" unpack "$x/direct" | openssl dgst -sha256 | \
    grep -E '670e8447450e978435e14ff6453cf20fd69145d538f38216c453ab133068cf1e$'
"$x/trace" --stats "$d/scheme.txt" "$1" 2>"$x/original.log"
"$x/trace" --stats "$d/direct.txt" "$1" "$x/direct" 2>"$x/comparison.log"
cat "$x/original.log" "$x/comparison.log"
grep -E '^(Retained axiom|Pass [0-9]+:|Axioms:)' "$d/dependencies.txt" >"$x/expected"
cat "$x/original.log" "$x/comparison.log" | cmp "$x/expected" -
