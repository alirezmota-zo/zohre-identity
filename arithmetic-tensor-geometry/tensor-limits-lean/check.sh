#!/usr/bin/env bash
# The default build uses the pinned Lake dependency. With --offline,
# supply an existing, matching Mathlib cache via LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 audit_sources.py
mkdir -p reports
lean --version
lake build
lake env lean Audit.lean >reports/stdlib-axioms.txt
cd geometry
if [ "${1:-}" = "--offline" ]; then
    : "${LEAN_PATH:?Set LEAN_PATH to the compiled Mathlib tree and its dependencies}"
    out="$PWD/.lake/build/lib/lean"
    export LEAN_PATH="$out:$PWD/../.lake/build/lib/lean:$LEAN_PATH"
    mkdir -p "$out/Geometry"
    for m in Lifts Rates Limit Grid Faces Border Histories Weights Compression Profiles Normalize Product Tails Cancellation Exact Binomial; do
        echo "Checking Geometry.$m"
        lean -j1 -o "$out/Geometry/$m.olean" "Geometry/$m.lean"
    done
    lean -j1 -o "$out/Geometry.olean" Geometry.lean
    lean -j1 Audit.lean >../reports/geometry-axioms.txt
    lean -j1 Statements.lean >../reports/statements.txt
else
    if [ ! -f lake-manifest.json ]; then lake update; fi
    lake exe cache get
    lake build
    lake env lean Audit.lean >../reports/geometry-axioms.txt
    lake env lean Statements.lean >../reports/statements.txt
fi
cd ..
python3 - <<'PY'
from pathlib import Path
import re
for source, log in [('Audit.lean','stdlib'),('geometry/Audit.lean','geometry')]:
    expected = [line.split()[-1] for line in Path(source).read_text().splitlines() if line.startswith('#print axioms')]
    report = Path(f'reports/{log}-axioms.txt').read_text()
    for name in expected:
        m = re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",report,re.M)
        if not m:
            raise SystemExit('Missing audit output for '+name)
        axioms = set((m.group(1) or '').split(', ')) - {''}
        if axioms - {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected dependency for '+name+': '+str(axioms))
    print(f'{log}: {len(expected)} public theorems checked')
PY
echo 'Lean checks complete'
