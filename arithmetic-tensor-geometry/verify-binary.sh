#!/usr/bin/env bash
# Run in the pinned Lean/Mathlib environment, e.g. lake env bash verify-binary.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for folder in Discovery Review Upper Binary; do
  mkdir "$work/$folder"
  cp "$src/$folder/"*.lean "$work/$folder/"
done
cp "$src/Audit.lean" "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version
modules=()
build_module() {
  local file="$1"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
  modules+=("${file//\//.}")
  printf 'Passed %s\n' "${file//\//.}"
}
for f in ArithmeticBlock Rate Alphabet Wireless Integral Breakpoint Boundary Wires Grid Contraction Copies Selection Bound Transfer Interpolation Main; do
  build_module Discovery/"$f"
done
for f in Gram Size Slice Minor MatrixSchedule Converse Packing Bridge; do
  build_module Review/"$f"
done
for f in Primes Labels Round Constants Budget Construction Theorem51; do
  build_module Upper/"$f"
done
for f in Model Tools Endpoint Order Construction Converse Budget Precision Normalized; do
  build_module Binary/"$f"
done
lean -DwarningAsError=true Audit.lean
if [[ "${REPLAY:-0}" = 1 ]]; then
  # Each replay uses the pinned imports and the objects just built.
  # Separate invocations keep peak memory bounded by a single module.
  for module in "${modules[@]}"; do
    leanchecker --verbose "$module"
  done
fi
