#!/usr/bin/env bash
# Stock check on a machine with room for the entire proof.
set -euo pipefail
if [[ $# != 3 || ( "$3" != leanchecker && "$3" != leanchecker-paranoid ) ]]; then
    echo 'usage: bash stock.sh BASE.ndjson.zst DIRECT.ndjson.zst leanchecker|leanchecker-paranoid' >&2
    exit 2
fi
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
zstd -dc "$1" | openssl dgst -sha256 | grep -E 'c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7$'
zstd -dc "$2" | openssl dgst -sha256 | grep -E '670e8447450e978435e14ff6453cf20fd69145d538f38216c453ab133068cf1e$'
zstd -dc "$1" "$2" | "$3" --from-export /dev/stdin
