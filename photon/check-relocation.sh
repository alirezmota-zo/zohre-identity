#!/usr/bin/env bash
# After rebuild-link.sh, check the regenerated local export and final application.
# This does not replace the joint kernel check.
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
mkdir -p build
root=$PWD
dst=$(mktemp -d "$PWD/build/compare-XXXXXXXX")
(
  cd "$dst"
  mkdir build
  cp "$root/link/offsets.json" build/
  cp "$root/build/local.ndjson" build/local.ndjson
  echo 'e31d7fb770f3c46d2609fadd66d63354d725e7f068513963e1b6fe7ae90f7bc7  build/local.ndjson' | sha256sum --check -
  python3 "$root/link/Append.py"
  cmp build/suffix.ndjson "$root/build/suffix.ndjson"
  echo '2347a4dcb8ad9729e94f28d43b13df98dae570fe1f5d047d5f769c6ed8f4a8c3  build/suffix.ndjson' | sha256sum --check -
  echo "Byte-identical decoded suffix."
  python3 - <<'PY'
import json
from pathlib import Path
data=Path('build/suffix.ndjson').read_bytes()
a,b,c,d,e,f=map(json.loads,data.splitlines()[-6:])
assert a['str']['str']=='height_from_external' and a['in']==f['thm']['name']
assert f['thm']['type']==b['ie'] and f['thm']['value']==e['ie']
assert e['app']=={'fn':c['ie'],'arg':d['ie']}
assert d['const']=={'name':1356750,'us':[]}
assert f['thm']['value']!=c['ie']
print('Checked exact final application in the relocated records.')
PY
)

