#!/usr/bin/env bash
# First argument, if given, is the archive named in provenance/RECORD.md.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
archive=${1:-build/grh-72fead10.tar.gz}
if [ ! -f "$archive" ]; then
  test "$archive" = build/grh-72fead10.tar.gz
  curl -fSL --retry 3 'https://codeload.github.com/lsernau/grh-lean/tar.gz/72fead10' -o "$archive"
fi
echo "6c67ba7c05d2aca3c074f199baff368e3569251230ae51dcfb6f0533bbe9c36d  $archive" | sha256sum -c -
echo "cd537287df9d0580afa93fcf7237370967520295f38075805964e4d4bbb9f1f8  provenance/source-files.sha256" | sha256sum -c -
work=$(mktemp -d "$PWD/build/grh-XXXXXXXX")
tar -xzf "$archive" -C "$work"
manifest=$PWD/provenance/source-files.sha256
test "$(wc -l <"$manifest")" = 1625
(cd "$work/grh-lean-72fead10" && sha256sum --quiet -c "$manifest")
echo "All 1625 source entries match. Extracted to $work/grh-lean-72fead10"
