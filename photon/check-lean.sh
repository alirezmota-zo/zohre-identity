#!/usr/bin/env bash
# Requires the pinned Lake workspace and the imported modules. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
mkdir -p build
if [[ "${1:-}" != "--env" ]]; then
  exec lake env bash ./check-lean.sh --env "$@"
fi
shift
export LEAN_PATH="$PWD/build:$LEAN_PATH"
lean --version
for name in ZohrePhoton SharpKernel SharpDefect SharpConstants FullProduct BetaBridge; do
  lean -o "build/$name.olean" "$name.lean" 2>&1 | tee "build/$name.log"
  if grep -Eq 'sorryAx|warning:|error:' "build/$name.log"; then
    echo "The audit found a warning, an error or sorryAx in $name." >&2
    exit 1
  fi
  case "$name" in
    ZohrePhoton|BetaBridge) expected=7 ;;
    SharpKernel) expected=1 ;;
    SharpDefect|SharpConstants) expected=4 ;;
    FullProduct) expected=3 ;;
  esac
  test "$(grep -c 'depends on axioms' "build/$name.log")" = "$expected"
  if grep 'depends on axioms' "build/$name.log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
    echo "Unexpected axiom dependency. Inspect build/$name.log." >&2
    exit 1
  fi
  leanchecker -v "$name"
  echo "Module replay exit 0 for $name."
done
lean StatementsLocal.lean >build/statements.txt
if [ "${1:-}" = "--fresh" ]; then
  lean -j1 --run ReplayUsed.lean | tee build/ReplayUsed.log
  test "$(grep -c '^Accepted ' build/ReplayUsed.log)" = 26
  grep -q '^Dependency replay passed.' build/ReplayUsed.log
fi
