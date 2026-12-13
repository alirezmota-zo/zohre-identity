#!/usr/bin/env bash
# Use a fresh temporary checkout. Supply the MIT readable export to also
# regenerate and compare the extension. The combined RH checker is a separate command.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [[ "$#" -gt 1 ]]; then echo 'Usage: bash build.sh [readable-solution.ndjson.zst]' >&2; exit 2; fi
rh=""
if [[ $# -eq 1 ]]; then
  test -s "$1"
  rh="$(realpath "$1")"
  python3 -c 'import orjson'
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
pin=e075d8fdaba09e4b8345a1b2930569652350c0e9
git clone --no-checkout https://github.com/alirezmota-zo/zohre-identity.git "$work/base"
git -C "$work/base" checkout --detach "$pin"
test "$(git -C "$work/base" rev-parse HEAD)" = "$pin"
cd "$work/base/lean"
cmp lean-toolchain "$here/lean-toolchain"
lean --version
lake exe cache get
lake build +Zohre.Corollary +Zohre.Tails
cp "$here/Reconstruction.lean" "$here/Second.lean" .
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for name in Reconstruction Second; do
  lean -o "$name.olean" "$name.lean" 2>&1 | tee "$work/$name.log"
  if grep -q 'sorryAx' "$work/$name.log"; then exit 1; fi
  grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$work/$name.log"
done
"$(lean --print-prefix)/bin/leanexport" Second -- Zohre.Recover.both | zstd -q -1 -o "$work/local.zst"
bash "$here/certificate/local-check.sh" "$work/local.zst"
if [[ -n "$rh" ]]; then
  python3 "$here/certificate/splice.py" "$rh" "$work/local.zst" | zstd -q -6 -o "$work/new.zst"
  actual="$(zstd -dc "$work/new.zst" | sha256sum | cut -d' ' -f1)"
  echo "Regenerated extension $actual"
  test "$actual" = 7a4b75bc40b206165913806182e99d34f77c8c6055c34927525333cd4c5f98a5
  echo 'Extension matches.'
fi
