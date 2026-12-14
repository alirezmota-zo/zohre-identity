#!/usr/bin/env bash
# First compile the modules via check-lean.sh.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--env" ]]; then exec lake env bash ./rebuild-link.sh --env "$@"; fi
shift
export LEAN_PATH="$PWD/build:$LEAN_PATH"
export PYTHONUTF8=1
unset PYTHONOPTIMIZE
source link/prefix.sh "$@"
zstd -qdc "$prefix" | LC_ALL=C grep -Fv '"ie":' | python3 link/Index.py | tee build/index.log
lean -c build/export.c link/Export.lean
leanc -O2 -o build/emit build/export.c -lLeanExport
build/emit >build/local.ndjson
python3 link/Append.py | tee build/append.log
check_file e31d7fb770f3c46d2609fadd66d63354d725e7f068513963e1b6fe7ae90f7bc7 build/local.ndjson
check_file 2347a4dcb8ad9729e94f28d43b13df98dae570fe1f5d047d5f769c6ed8f4a8c3 build/suffix.ndjson
echo "The regenerated fragment and linked suffix match the pinned SHA-256 digests."
