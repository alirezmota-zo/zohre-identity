#!/usr/bin/env bash
# Independent check of Reconstruction and Reconstruction₂ with RH as an input.
# Usage: bash certificate/local-check.sh /path/to/local-export.ndjson.zst
set -euo pipefail
file="$(realpath "$1")"
cd "$(dirname "$0")/.."
expected=836e866e8b50168d5002e4fbe8ec542c9f4c5e24fa26d83c62e2b1b023655dcb
got="$(zstd -dc "$file" | sha256sum | cut -d' ' -f1)"
printf 'Decompressed local SHA-256 %s\n' "$got"
test "$got" = "$expected"
zstd -dc "$file" | "$(lean --print-prefix)/bin/con-ron" --verified --jobs=1 --progress=10000 /dev/stdin
