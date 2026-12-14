#!/usr/bin/env bash
# Optional second negative control. Re-export the local closure by itself.
# With no external proof in scope, append a purported proof using the unapplied
# reduction. A rejection anywhere except the new final declaration is a failure.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--env" ]]; then exec lake env bash ./test-checker.sh --env; fi
export LEAN_PATH="$PWD/build:$LEAN_PATH"
mkdir -p build/control/build
work="$PWD/build/control"
base="$work/local-all.ndjson.zst"
if [[ -z "${REPLAY_CONTROL:-}" ]];then
   lean -c build/control/emit.c link/Export.lean
   leanc -O2 -o build/control/emit build/control/emit.c -lLeanExport
   (cd "$work"; : >build/common.txt; ./emit | zstd -q -1 -o "$base" -f)
else
   base="$REPLAY_CONTROL"
fi
zstd -qdc "$base" | tail -2 > "$work/tail"
zstd -qdc "$base" | LC_ALL=C grep -Fv '"ie":' | python3 link/Negative.py "$work/tail" > "$work/bad.ndjson"
set +e
{ zstd -qdc "$base" && cat "$work/bad.ndjson"; } |
  "${CHECKER:-con-ron}" --verified --jobs="${JOBS:-4}" --progress=10000 /dev/stdin >build/checker-negative.log 2>&1
code=("${PIPESTATUS[@]}")
set -e
tail -4 build/checker-negative.log
printf 'Pipeline status %s %s\n' "${code[@]}"
test "${code[0]}" = 0
test "${code[1]}" = 1
grep -Fq 'height_from_external' build/checker-negative.log
echo 'Final declaration rejected, as expected.'
