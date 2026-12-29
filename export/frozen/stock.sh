#!/usr/bin/env bash
# Check all original bodies, including the proof at AnabLab's original type.
set -euo pipefail
if [[ $# != 3 || ( "$3" != leanchecker && "$3" != leanchecker-paranoid ) ]]; then
    echo 'usage: bash stock.sh BASE.ndjson.zst DIRECT.ndjson.zst leanchecker|leanchecker-paranoid' >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd -P)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
zstd -dc "$1" | openssl dgst -sha256 | grep -E 'c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7$'
zstd -dc "$2" | openssl dgst -sha256 | grep -E '670e8447450e978435e14ff6453cf20fd69145d538f38216c453ab133068cf1e$'
openssl dgst -sha256 <"$d/restore.ndjson" | grep -E '5fdd8a1c1d72cef8bfa087c88c811a4d974486e7d8a806961f1bb7ff9fa84b58$'
( zstd -dc "$1" "$2" || exit 1
  cat "$d/restore.ndjson" ) | "$3" --from-export /dev/stdin
