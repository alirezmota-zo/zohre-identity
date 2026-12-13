"""Link two leanexport 3.1 files. The result is input to a proof checker.
Neither this script nor either of its inputs is an oracle for any theorem.
Usage: python3 splice.py readable-solution.ndjson.zst local-export.zst > extension.ndjson
"""
import sys, subprocess, hashlib
if not __debug__:
    raise RuntimeError("Run without Python optimization flags for all checks.")
from array import array
import orjson as json

def read(path):
    with subprocess.Popen(['zstd','-dc',path],stdout=subprocess.PIPE,bufsize=1048576) as proc:
        yield from proc.stdout
        if proc.wait():
            raise RuntimeError('zstd error')

def emit(d):
    sys.stdout.buffer.write(json.dumps(d,option=json.OPT_SORT_KEYS)+b'\n')

def report(*args):
    print(*args,file=sys.stderr,flush=True)

def entries(d):
    if 'inductive' in d:
        t=d['inductive']
        return t['types']+t['ctors']+t['recs']
    assert len(d)==1 and next(iter(d)) in ('quot','def','thm','opaque','axiom'), str(d)[:250]
    return list(d.values())

def node(d):
    return (d['str']['pre'],d['str']['str']) if 'str' in d else (d['num']['pre'],d['num']['i'])

def lv(d):
    [(key,val)]=[(key,val) for key,val in d.items() if key!='il']
    return key,tuple(val) if isinstance(val,list) else val

def index(file):
    stream=read(file)
    head=next(stream)
    digest=hashlib.sha256(head)
    names={}; levels={}; known=set(); count=0; axioms=set()
    for line in stream:
        digest.update(line)
        if b'"ie":' in line:
            count+=1
            continue
        d=json.loads(line)
        if 'in' in d:
            assert len(names)+1==d['in']
            names[node(d)]=d['in']
        elif 'il' in d:
            assert len(levels)+1==d['il']
            levels[lv(d)]=d['il']
        else:
            if 'axiom' in d: axioms.add(d['axiom']['name'])
            for ent in entries(d): known.add(ent['name'])
    report('RH SHA-256',digest.hexdigest(),'names',len(names),'levels',len(levels),'terms',count,'constants',len(known))
    assert digest.hexdigest()=='baf221c81749bf4bcbd6cd56238adfb4e8e780c38ef92d6a7ab458d57df36fc1'
    assert count==80683976
    standard={names[0,'propext'],names[names[0,'Quot'],'sound'],names[names[0,'Classical'],'choice']}
    assert axioms==standard
    report('Axioms in RH export: propext, Quot.sound, Classical.choice')
    return json.loads(head),names,levels,known,count

def link(indexed,local):
    head,names,levels,known,offset=indexed
    nm=array('I',[0]); lm=array('I',[0]); needed=bytearray()
    deps1=array('I'); deps2=array('I'); deps3=[]
    roots=set(); fresh=set()
    for line in read(local):
        d=json.loads(line)
        if 'ie' in d:
            i=d['ie']
            assert len(needed)==i
            needed.append(0)
            if 'app' in d:
                a=d['app']; u,v=a['fn'],a['arg']
            elif 'forallE' in d or 'lam' in d or 'letE' in d:
                a=d.get('forallE') or d.get('lam') or d['letE']
                u,v=a['type'],a['body']
                if 'value' in a: deps3.append((i,a['value']))
            elif 'proj' in d:
                u,v=d['proj']['struct'],i
            else:
                assert any(k in d for k in ['strVal','natVal','sort','bvar','const']),str(d)[:150]
                u,v=i,i
            deps1.append(u); deps2.append(v)
        elif 'in' in d:
            assert d['in']==len(nm)
            item=d.get('str') or d['num']
            item['pre']=nm[item['pre']]
            key=node(d)
            if key not in names:
                d['in']=names[key]=len(names)+1
                emit(d)
            nm.append(names[key])
        elif 'il' in d:
            assert d['il']==len(lm)
            key,val=lv(d)
            if key=='param': d[key]=nm[val]
            elif key=='succ': d[key]=lm[val]
            else:
                assert key in ('imax','max')
                d[key]=[lm[j] for j in val]
            nodekey=lv(d)
            if nodekey not in levels:
                d['il']=levels[nodekey]=len(levels)+1
                emit(d)
            lm.append(levels[nodekey])
        elif 'meta' in d: assert d==head
        else:
            ents=entries(d)
            overlap={nm[x['name']] in known for x in ents}
            assert len(overlap)==1
            if True in overlap: continue
            assert 'axiom' not in d
            for x in ents:
                fresh.add(nm[x['name']])
                roots.add(x['type'])
                if 'value' in x: roots.add(x['value'])
                for rule in x.get('rules',[]): roots.add(rule['rhs'])
    zohre=names[names[0,'Zohre'],'Recover']
    conclude=names[zohre,'both']
    rh=names[0,'riemannHypothesis']
    assert rh in known and conclude in fresh
    assert names[zohre,'recover'] in fresh and names[names[0,'Zohre'],'rho'] in fresh
    assert (zohre,'reconstruction') not in names or names[zohre,'reconstruction'] not in known|fresh
    for x in roots: needed[x]=1
    deps3=dict(deps3)
    for i in reversed(range(len(needed))):
        if needed[i]:
            needed[deps1[i]]=needed[deps2[i]]=1
            if i in deps3: needed[deps3[i]]=1
    del deps1,deps2,deps3
    report('Additional constants',len(fresh),'terms',sum(needed),'of',len(needed))
    em=array('I',[0])*len(needed)
    counter=offset
    bodies={}
    result=None
    for line in read(local):
        d=json.loads(line)
        if 'ie' in d:
            i=d['ie']
            if not needed[i]: continue
            d['ie']=em[i]=counter
            counter+=1
            if 'const' in d:
                a=d['const']
                a['us']=[lm[u] for u in a['us']]
                a['name']=nm[a['name']]
            elif 'app' in d:
                a=d['app']
                a['fn']=em[a['fn']]; a['arg']=em[a['arg']]
            elif 'sort' in d: d['sort']=lm[d['sort']]
            elif 'proj' in d:
                a=d['proj']
                a['struct']=em[a['struct']]; a['typeName']=nm[a['typeName']]
            elif 'forallE' in d or 'lam' in d or 'letE' in d:
                a=d.get('forallE') or d.get('lam') or d['letE']
                a['name']=nm[a['name']]
                for k in ('type','body','value'):
                    if k in a: a[k]=em[a[k]]
                if 'forallE' in d: bodies[em[i]]=a['body']
            emit(d)
        elif not ('in' in d or 'il' in d or 'meta' in d):
            ents=entries(d)
            if nm[ents[0]['name']] in known: continue
            for x in ents:
                for k in ('name','induct'):
                    if k in x: x[k]=nm[x[k]]
                for k in ('levelParams','all','ctors'):
                    if k in x: x[k]=[nm[z] for z in x[k]]
                for k in ('type','value'):
                    if k in x: x[k]=em[x[k]]
                for rule in x.get('rules',[]):
                    rule['ctor']=nm[rule['ctor']]
                    rule['rhs']=em[rule['rhs']]
                if x['name']==conclude:
                    assert 'thm' in d and x['levelParams']==[]
                    result=bodies[x['type']]
            emit(d)
    # conclude has type RH -> P. The body P has no free bound variables.
    # Apply the proof of the first declaration to the upstream proof of RH.
    assert result is not None
    if (zohre,'reconstruction') in names: ident=names[zohre,'reconstruction']
    else:
        ident=len(names)+1
        emit({'in':ident,'str':{'pre':zohre,'str':'reconstruction'}})
    emit({'ie':counter,'const':{'name':conclude,'us':[]}})
    emit({'ie':counter+1,'const':{'name':rh,'us':[]}})
    emit({'ie':counter+2,'app':{'fn':counter,'arg':counter+1}})
    emit({'thm':{'all':[ident],'levelParams':[],'name':ident,'type':result,'value':counter+2}})
    report('Zohre.Recover.reconstruction',ident,'= Zohre.Recover.both',conclude,'applied to riemannHypothesis',rh,'target term',result)

if __name__=='__main__':
    link(index(sys.argv[1]),sys.argv[2])
