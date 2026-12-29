#!/usr/bin/env bash
# Create and kernel-check the proof slice without materializing 100 GB of NDJSON.
# Input is a Zstandard stream on standard input, not executable code.
set -euo pipefail
if [ "$#" -ne 4 ]; then
  echo 'usage: bash replay.sh out tail.ndjson.zst sparse.ndjson checkSlice < Results-solution.ndjson.zst' >&2
  exit 2
fi
d=$(cd "$(dirname "$0")" && pwd)
x=$1
mkdir "$x"
export PYTHONPATH="$d/.."
export LEAN_NUM_THREADS=1
bin=$(dirname "$(ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 elan which leanchecker)")
# shellcheck disable=SC2046
c++ -std=c++17 -O3 "$d/archive.cpp" $(pkg-config --cflags --libs libzstd) -o "$x/archive"
# shellcheck disable=SC2046
c++ -std=c++17 -O3 "$d/slice.cpp" $(pkg-config --cflags --libs libzstd simdjson) -o "$x/slice"
zstd -dc "$2" > "$x/tail.ndjson"
python3 "$d/extra.py" "$x/tail.ndjson" "$x"
cat "$3" "$d/labels.ndjson" "$x/extra.ndjson" > "$x/augmented.ndjson"
"$4" "$x/augmented.ndjson"
cat "$x/tail.ndjson" "$x/extra.ndjson" | "$x/archive" pack "$x/tail" 1691763039
"$x/archive" unpack "$x/tail" | cmp - <(cat "$x/tail.ndjson" "$x/extra.ndjson")
zstd -dc | "$x/archive" pack "$x/base"
"$x/archive" unpack "$x/base" | openssl dgst -sha256 > "$x/digest.txt"
grep -E 'c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7$' "$x/digest.txt"
"$x/slice" "$x/roots.txt" "$x/base" "$x/tail" | zstd -T1 -3 -o "$x/selected.ndjson.zst"
zstd -dc "$x/selected.ndjson.zst" | python3 "$d/check_slice.py" "$x/tail.ndjson" "$x/extra.ndjson"
zstd -dc "$x/selected.ndjson.zst" | "$bin/leanchecker" --from-export /dev/stdin
zstd -dc "$x/selected.ndjson.zst" | "$bin/leanchecker-paranoid" --from-export /dev/stdin
