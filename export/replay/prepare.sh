#!/usr/bin/env bash
# Plan the complete linked export. Use the archive prefixes from
# ../slice/replay.sh. Recheck both decoded streams before planning.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'usage: bash prepare.sh path/to/base path/to/tail new-directory' >&2
  exit 2
fi
root=$(cd "$(dirname "$0")" && pwd -P)
src="$root/../slice"
x=$3
mkdir "$x"
c++ -O3 -std=c++17 "$src/archive.cpp" $(pkg-config --cflags --libs libzstd) -o "$x/archive"
c++ -O3 -std=c++17 -I"$src" "$root/lifetime.cpp" $(pkg-config --cflags --libs libzstd simdjson) -o "$x/lifetime"
"$x/archive" unpack "$1" | openssl dgst -sha256 >"$x/base.sha256"
"$x/archive" unpack "$2" | openssl dgst -sha256 >"$x/tail.sha256"
grep -E 'c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7$' "$x/base.sha256"
grep -E '91a5c57d9ae171e2380bcae21b4406e44568c3a84c9872a53e85fd3897dd92af$' "$x/tail.sha256"
"$x/lifetime" 8 1692882644 20531456 "$root/targets.txt" "$x/replay.plan" "$1" "$2"
