#!/usr/bin/env bash
# After replay.sh and the selection in ../slice. Run from the AnabLab checkout.
set -euo pipefail
if [[ $# != 5 && $# != 6 ]]; then
    echo 'usage: bash joint.sh BASE-ARCHIVE SELECTED.ndjson.zst FROZEN EXPORTER NEW-DIRECTORY [leanchecker|leanchecker-paranoid]' >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd -P)
k=${6:-leanchecker}
[[ "$k" == leanchecker || "$k" == leanchecker-paranoid ]] || exit 2
x=$5
mkdir "$x"
"$3/archive" pack "$x/law" 1692884984 <"$d/fromLaw.ndjson"
"$3/archive" unpack "$x/law" | cmp - "$d/fromLaw.ndjson"
"$3/trace" "$d/joint-roots.txt" "$1" "$3/direct" "$3/restore" "$x/law" \
    2>"$x/joined.trace" | zstd -T1 -3 -o "$x/joined.ndjson.zst"
cat "$x/joined.trace"
python3 "$d/joint.py" "$2" "$3/recovered.ndjson.zst" "$x/joined.ndjson.zst"
openssl dgst -sha256 <"$3/readback.ndjson" | grep -E 'df38ee259d7fad8bb8a99604f39aa502f3525ac0f98439182f04aec1a4882869$'
cat "$3/readback.ndjson" "$d/fromLaw.ndjson" >"$x/read.ndjson"
openssl dgst -sha256 <"$x/read.ndjson" | grep -E '053440631cf02debda13d7eb01f9b2df98dadf97f13dc6bc102e945d6bbf1d84$'
bash "$d/exact.sh" "$4" "$x/read.ndjson" --joint
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
echo "Running $k"
zstd -dc "$x/joined.ndjson.zst" | "$k" --from-export /dev/stdin
