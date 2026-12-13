#!/usr/bin/env bash
# Run in lean/ with bash certificate/check.sh [path/to/readable-solution.ndjson.zst].
# The two fragments are passed to one checker invocation in a single stream.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/.."
prefix="$(lean --print-prefix)"
checker="$prefix/bin/con-ron"
test -x "$checker"
lean --version
rh="${1:-$here/readable-solution.ndjson.zst}"
ext="$here/zohre-extension.ndjson.zst"
if ! test -s "$rh"; then
  if [[ $# -gt 0 ]]; then echo "Missing supplied RH export $rh" >&2; exit 1; fi
  curl --fail --location --retry 3 'https://math.mit.edu/~drew/shortgrh/readable-solution.ndjson.zst' -o "$rh.part"
  mv "$rh.part" "$rh"
fi
verify_uncompressed () {
  local digest
  digest="$(zstd -dc "$1" | python3 -c 'import hashlib, sys
h=hashlib.sha256()
for buf in iter(lambda: sys.stdin.buffer.read(2**20), b""):
    h.update(buf)
print(h.hexdigest())')"
  printf '%s  %s (uncompressed)\n' "$digest" "$(basename "$1")"
  if [[ "$digest" != "$2" ]]; then echo "Digest mismatch" >&2; exit 1; fi
}
verify_uncompressed "$rh" baf221c81749bf4bcbd6cd56238adfb4e8e780c38ef92d6a7ab458d57df36fc1
verify_uncompressed "$ext" 115a6d80ff0d6e87e530ea766764e00b68abdf57efd3c867904daa2192d746c1
zstd -dc "$rh" "$ext" | "$checker" --verified --jobs="${JOBS:-2}" --progress=10000 /dev/stdin
