#!/usr/bin/env bash
# Optional full upstream build. Run from lean/ with an empty working directory
# for the clone, or pass a path to the exact commit of grh-lean.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/.."
root="${1:-$here/grh-lean}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
if [[ ! -d "$root/.git" ]]; then
  git clone --no-checkout https://github.com/lsernau/grh-lean.git "$root"
  git -C "$root" checkout --detach "$rev"
fi
test "$(git -C "$root" rev-parse HEAD)" = "$rev"
git -C "$root" diff --quiet "$rev" -- grh
grh="$(cd "$root/grh" && pwd)"
cmp lean-toolchain "$grh/lean-toolchain"
lake build +Zohre.Combine
(
  cd "$grh"
  lake exe cache get
  lake build +Main
)
paths="$(lake env printenv LEAN_PATH)"
LEAN_PATH="$grh/.lake/build/lib/lean:$paths" lean Final.lean
