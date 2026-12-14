#!/usr/bin/env bash
# con-ron from the pinned Lean release must be available in PATH, or set CHECKER.
set -euo pipefail
cd "$(dirname "$0")"
source link/prefix.sh "$@"
test -f build/suffix.ndjson || { echo "Run bash rebuild-link.sh first" >&2; exit 1; }
check_file 2347a4dcb8ad9729e94f28d43b13df98dae570fe1f5d047d5f769c6ed8f4a8c3 build/suffix.ndjson
{ zstd -qdc "$prefix" && cat build/suffix.ndjson; } |
  "${CHECKER:-con-ron}" --verified --jobs="${JOBS:-4}" --progress=10000 /dev/stdin 2>&1 | tee build/linked.log
grep -Fq 'con-ron: accepted 204736 declarations (--verified)' build/linked.log
