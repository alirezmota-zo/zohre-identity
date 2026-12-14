"""Build a deliberately invalid final application after the complete local closure.
Pass the last two NDJSON rows in argv[1], and all non-expression rows on stdin.
"""
import json,sys
from pathlib import Path

def need(ok):
    if not ok: raise ValueError('incompatible local export')

names=['']
goal='Zohre.Beta.height_from_external'
for row in sys.stdin.buffer:
    r=json.loads(row)
    if 'in' in r:
        item=r.get('num',r.get('str'))
        pre=names[item['pre']]
        need(r['in']==len(names))
        names.append((pre+'.' if pre else '')+str(item.get('str',item.get('i'))))
    elif 'axiom' in r:
        need(names[r['axiom']['name']] in ('propext','Classical.choice','Quot.sound'))

prev,last=map(json.loads,Path(sys.argv[1]).read_bytes().splitlines())
need(names[last['thm']['name']]=='Zohre.Beta.reduce')
need(goal not in names)
e=prev['ie']+1
n=len(names)
for r in [
    {'in':n,'str':{'pre':names.index('Zohre.Beta'),'str':'height_from_external'}},
    {'ie':e,'const':{'name':names.index('Zohre.Beta.Result'),'us':[]}},
    {'ie':e+1,'const':{'name':names.index('Zohre.Beta.reduce'),'us':[]}},
    {'thm':{'all':[n],'name':n,'levelParams':[],'type':e,'value':e+1}}]:
    print(json.dumps(r,separators=(',',':'),sort_keys=True))
