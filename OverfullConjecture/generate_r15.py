from itertools import combinations, permutations, product
import json
from extension_certificate_checks import reps,edges_of,run,ROOT
from overfull_checks import edge_coloring,overfull_witness

def canon(n,es):
    adj=[[] for _ in range(n)]
    for u,v in es: adj[u].append(v); adj[v].append(u)
    labels=list(map(len,adj))
    while True:
        sig=[(labels[v],tuple(sorted(labels[u] for u in adj[v]))) for v in range(n)]
        distinct={s:i for i,s in enumerate(sorted(set(sig)))}; new=[distinct[s] for s in sig]
        if len(set(new))==len(set(labels)): labels=new; break
        labels=new
    groups=[[v for v in range(n) if labels[v]==c] for c in sorted(set(labels))]
    bits=[[0]*n for _ in range(n)]
    for i,(u,v) in enumerate(combinations(range(n),2)): bits[u][v]=bits[v][u]=1<<i
    best=None; bp=None
    for blocks in product(*(permutations(g) for g in groups)):
        inv=[0]*n
        for i,v in enumerate(v for g in blocks for v in g): inv[v]=i
        m=sum(bits[inv[u]][inv[v]] for u,v in es)
        if best is None or m<best: best=m; bp=inv
    return best,bp

cs=reps(); ext=[]; cl=[]
for n,ms in enumerate(cs):
    target={}; cls=[]
    for j,m in enumerate(ms):
        es=edges_of(n,m); deg=[0]*n
        for u,v in es: deg[u]+=1; deg[v]+=1
        k=max(deg,default=0)
        if n:
            key,p=canon(n,es); inv=[0]*n
            for u,v in enumerate(p): inv[v]=u
            if key in target: raise RuntimeError('Duplicate key')
            target[key]=(j,inv)
        if 3*k<=n: cls.append([k,'I',None]); continue
        w=overfull_witness(n,es,k)
        if w is not None:
            w=min((s for s in range(1<<n) if s&w==s and sum(bool(s>>u&1 and s>>v&1) for u,v in es)>k*(s.bit_count()//2)),key=lambda s:(s.bit_count(),s))
            cls.append([k,'O',w])
        else:
            c=edge_coloring(n,es,k)
            if c is None: raise RuntimeError('No classification')
            cls.append([k,'C',c])
    cl.append(cls)
    if n:
        records=[]
        for m in cs[n-1]:
            es=edges_of(n-1,m)
            for s in range(1<<(n-1)):
                key,p=canon(n,es+[(v,n-1) for v in range(n-1) if s>>v&1]); j,q=target[key]
                records.append([j,''.join(str(q[x]) for x in p)])
        ext.append(records)
    print('generated',n,len(ms),len(ext[-1]) if n else 0,flush=True)
(ROOT/'results/extension_certificate_R15.json').write_text(json.dumps(dict(schema=1,extensions=ext,classification=cl),separators=(',',':'))+'\n')
rows=run(); (ROOT/'results/R15.json').write_text(json.dumps({'orders':rows},indent=2)+'\n')
