#!/usr/bin/env python3
"""Relocate a leanexport fragment after MIT's unchanged 4.35 compact solution.
The last declaration applies Zohre.Beta.reduce to LFunction_eq_zero_re.
No new axiom and no replacement of a declaration of the input are allowed.
The receiving checker verifies every term after linking.
"""
import json
from pathlib import Path
from collections import Counter

def need(b, why):
    if not b:
        raise ValueError(why)

build=Path('build')
base=json.loads((build/'offsets.json').read_text())
N,L,E=base['names'],base['levels'],base['expressions']
need((N,L,E,base['source'],base['records'])==(1356766,13274,93313601,1356750,204583),'wrong export')
def nm(x):
    return x+N if x else 0
def lv(x):
    return x+L if x else 0
def ex(x):
    return x+E
def decl(d):
    for k in d:
        if k in ('name','induct'):
            d[k]=nm(d[k])
        elif k in ('all','ctors','levelParams'):
            d[k]=list(map(nm,d[k]))
        elif k in ('type','value'):
            d[k]=ex(d[k])
        elif k=='rules':
            for rule in d[k]:
                rule['ctor']=nm(rule['ctor'])
                rule['rhs']=ex(rule['rhs'])
        elif k not in ('kind','isUnsafe','hints','safety','numParams','numIndices','numNested',
                       'isRec','isReflexive','cidx','numFields','numMotives','numMinors','k'):
            raise ValueError('unrecognised declaration field '+k)
    need(not d.get('isUnsafe',False) and d.get('safety','safe')=='safe','unsafe input')

def expr(k,v):
    if k in ('bvar','strVal','natVal'): return v
    if k=='sort': return lv(v)
    if k=='const':
        v['name']=nm(v['name'])
        v['us']=list(map(lv,v['us']))
    elif k=='app':
        v['arg']=ex(v['arg'])
        v['fn']=ex(v['fn'])
    elif k in ('forallE','lam','letE'):
        v['name']=nm(v['name'])
        v['type']=ex(v['type'])
        v['body']=ex(v['body'])
        if k=='letE': v['value']=ex(v['value'])
    elif k=='proj':
        v['typeName']=nm(v['typeName'])
        v['struct']=ex(v['struct'])
    else: raise ValueError('unrecognised expression '+k)
    return v

names=['']
tally=Counter()
nlev=nexpr=0
goal='Zohre.Beta.height_from_external'
with (build/'local.ndjson').open() as f,(build/'suffix.ndjson').open('w') as out:
    def emit(o):
        print(json.dumps(o,separators=(',',':'),ensure_ascii=False,sort_keys=True),file=out)
    for line in f:
        r=json.loads(line)
        if 'meta' in r:
            need(r['meta']['lean']['githash']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc','toolchain')
            continue
        if 'in' in r:
            v=r.get('num',r.get('str'))
            pre=names[v['pre']]
            need(r['in']==len(names),'name order')
            names.append((pre+'.' if pre else '')+str(v.get('str',v.get('i'))))
            r['in']=nm(r['in'])
            v['pre']=nm(v['pre'])
        elif 'il' in r:
            nlev+=1
            need(nlev==r['il'],'level order')
            r['il']=lv(r['il'])
            k,=r.keys()-{'il'}
            if k in ('max','imax'): r[k]=list(map(lv,r[k]))
            elif k=='succ': r[k]=lv(r[k])
            elif k=='param': r[k]=nm(r[k])
            else: raise ValueError(k)
        elif 'ie' in r:
            need(nexpr==r['ie'],'expression order')
            r['ie']=ex(nexpr)
            nexpr+=1
            k,=r.keys()-{'ie'}
            r[k]=expr(k,r[k])
        else:
            k,=r
            tally[k]+=1
            if k=='inductive':
                for group in ('types','ctors','recs'):
                    for d in r[k][group]: decl(d)
            elif k in ('def','opaque','thm'):
                decl(r[k])
            else:
                raise ValueError('unexpected record '+k)
        emit(r)
    need(goal not in names,'target already declared')
    outname=nm(len(names))
    emit({'in':outname,'str':{'pre':nm(names.index('Zohre.Beta')),'str':'height_from_external'}})
    for i,n in enumerate([nm(names.index('Zohre.Beta.Result')),nm(names.index('Zohre.Beta.reduce')),base['source']]):
        emit({'ie':ex(nexpr+i),'const':{'name':n,'us':[]}})
    emit({'ie':ex(nexpr+3),'app':{'fn':ex(nexpr+1),'arg':ex(nexpr+2)}})
    emit({'thm':{'all':[outname],'name':outname,'levelParams':[],
                 'type':ex(nexpr),'value':ex(nexpr+3)}})
print('Local declarations by kind',sorted(tally.items()))
print('Target',goal,'of type Zohre.Beta.Result')
print('Expected combined declaration count',base['records']+sum(tally.values())+1)
