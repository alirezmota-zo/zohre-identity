#!/usr/bin/env python3
"""Make the symbol index from the pinned external stream's non-expression records."""
import json,sys
from pathlib import Path
names=['']
decls={}
lev=0
records=0
for b in sys.stdin.buffer:
    r=json.loads(b)
    if 'meta' in r:
        assert r['meta']['lean']['githash']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
        continue
    if 'in' in r:
        assert len(names)==r['in']
        a=r.get('num',r.get('str'))
        pre=names[a['pre']]
        names.append((pre+'.' if pre else '')+str(a.get('str',a.get('i'))))
        continue
    if 'il' in r:
        lev+=1
        assert r['il']==lev
        continue
    key,=r.keys()
    assert key in ('inductive','thm','quot','def','axiom','opaque'),key
    records+=1
    if key=='inductive':
        c=r[key]
        vals=c['types']+c['ctors']+c['recs']
    else:
        vals=[r[key]]
    for d in vals:
        nm=names[d['name']]
        if key=='axiom':
            assert nm in ('propext','Classical.choice','Quot.sound'),nm
        if nm in ('LFunction_eq_zero_re','DirichletLZerosOnLine'):
            print(nm,key,d)
            if nm=='LFunction_eq_zero_re': assert key=='thm' and d['value']>0
        decls[nm]=d['name']
assert records==204583 and len(names)==1356767 and decls['LFunction_eq_zero_re']==1356750
assert all('\n' not in s for s in decls)
out=Path('build')
out.mkdir(exist_ok=True)
(out/'common.txt').write_text('\n'.join(sorted(decls))+'\n')
info={'names':len(names)-1,'levels':lev,'expressions':93313601,'source':decls['LFunction_eq_zero_re'],'records':records}
(out/'offsets.json').write_text(json.dumps(info)+'\n')
print(info)
