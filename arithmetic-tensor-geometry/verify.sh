#!/usr/bin/env bash
# Run in the pinned Lean/Mathlib environment, e.g. lake env bash verify.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for folder in Discovery Review Upper; do
  mkdir "$work/$folder"
  cp "$src/$folder/"*.lean "$work/$folder/"
done
cp "$src/Audit.lean" "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
build_module() {
  local file="$1"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
  printf 'Passed %s\n' "${file//\//.}"
}
for f in ArithmeticBlock Rate Alphabet Wireless Integral Breakpoint Boundary; do
  build_module Discovery/"$f"
done
for f in Gram Size Slice Minor MatrixSchedule Converse; do
  build_module Review/"$f"
done
for f in Primes Labels Round Constants Budget Construction Theorem51; do
  build_module Upper/"$f"
done
lean -DwarningAsError=true Audit.lean
if [[ "${REPLAY:-0}" = 1 ]]; then
  leanchecker --verbose Upper Review Discovery
fi
