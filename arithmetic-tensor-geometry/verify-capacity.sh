#!/usr/bin/env bash
# Run in the pinned Lean/Mathlib environment, e.g. lake env bash verify-capacity.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for folder in Capacity; do
  mkdir "$work/$folder"
  cp "$src/$folder/"*.lean "$work/$folder/"
done
cp "$src/AuditCapacity.lean" "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
build_module() {
  local file="$1"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
  printf 'Passed %s\n' "${file//\//.}"
}
for f in Base Count Weights Expand Small Line Parity Propagate Gap Grid Tail Large Witness Obstruction CapacityBound Tensors RMS; do
  build_module Capacity/"$f"
done
lean -DwarningAsError=true AuditCapacity.lean
if [[ "${REPLAY:-0}" = 1 ]]; then
  leanchecker --verbose Capacity
fi
