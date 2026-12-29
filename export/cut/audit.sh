#!/usr/bin/env bash
# Reproduce the structural composition check from two published digests.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'usage: bash audit.sh BASE-ARCHIVE-PREFIX SELECTED.ndjson.zst NEW-DIRECTORY' >&2
    exit 2
fi
root=$(cd "$(dirname "$0")" && pwd -P)
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$root/.."
x=$3
mkdir "$x"
c++ -std=c++17 -O3 -I"$root/../slice" "$root/cut.cpp" \
  $(pkg-config --cflags --libs openssl simdjson libzstd) -o "$x/audit"
zstd -dc "$2" | python3 "$root/prepare.py" "$x" | tee "$x/prepare.log"
python3 "$root/closure.py" "$x" | tee "$x/scope.log"
zstd -dc "$2" | "$x/audit" "$1" "$x/needed.ndjson" "$x/extension.ndjson" \
  "$x/application.ndjson" 2>&1 | tee "$x/audit.log"
cat "$x/extension.ndjson" "$x/application.ndjson" | zstd -T1 -3 -q -o "$x/direct.ndjson.zst"
zstd -dc "$x/direct.ndjson.zst" | openssl dgst -sha256 | \
  grep -E '670e8447450e978435e14ff6453cf20fd69145d538f38216c453ab133068cf1e$'
