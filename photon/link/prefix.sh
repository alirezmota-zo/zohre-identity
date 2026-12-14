# Source this file from the archive root. Path may contain spaces.
mkdir -p build
prefix=${1:-build/compact-solution.ndjson.zst}
if [ ! -f "$prefix" ]; then
    [ "$prefix" = build/compact-solution.ndjson.zst ] || { echo "Missing prefix at $prefix" >&2;exit 1; }
    curl -fSL --retry 3 "https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst" -o "$prefix.part"
    mv "$prefix.part" "$prefix"
fi
check_file() { printf '%s  %s\n' "$1" "$2" | sha256sum --check - ; }
check_stream() { test "$(sha256sum | cut -d' ' -f1)" = "$1"; }
check_file d558294b0c2c659b76118cc8af8aa24c42464a22e1c0180440fa46997a4518c3 "$prefix"
zstd -qdc "$prefix" | check_stream ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b
echo "External compact export verified against both pinned hashes."
