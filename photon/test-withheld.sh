#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--env" ]]; then exec lake env bash ./test-withheld.sh --env;fi
export LEAN_PATH="$PWD/build:$LEAN_PATH"
mkdir -p build
if lean -j1 link/Withheld.lean >build/withheld.log 2>&1;then
 echo "Incomplete reduction unexpectedly accepted" >&2
 exit 1
fi
cat build/withheld.log
test "$(grep -c 'error:' build/withheld.log)" = 1
grep -Fq 'AllDirichlet' build/withheld.log
grep -Fq 'Result' build/withheld.log
grep -Fq 'reduce' build/withheld.log
echo 'Negative control passed. The unapplied reduction was rejected.'
