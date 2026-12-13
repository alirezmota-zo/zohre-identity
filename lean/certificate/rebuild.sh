#!/usr/bin/env bash
# Run from lean/. The comparator input is the readable MIT export.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/.."
rh="${1:-$here/readable-solution.ndjson.zst}"
test -s "$rh"
python3 -c 'import orjson'
lake build +Zohre.Combine
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
prefix="$(lean --print-prefix)"
lake env "$prefix/bin/leanexport" Zohre.Combine -- Zohre.conclude | zstd -q -1 -o "$work/conclude.zst"
python3 "$here/splice.py" "$rh" "$work/conclude.zst" | zstd -q -5 -o "$work/new.zst"
zstd -dc "$work/new.zst" > "$work/new.ndjson"
zstd -dc "$here/zohre-extension.ndjson.zst" | cmp "$work/new.ndjson" -
echo 'The regenerated extension matches the bundled proof exactly.'
