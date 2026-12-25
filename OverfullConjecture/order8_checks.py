"""Exact orbit coverage and structural checks at order eight, read-only."""
import json
from itertools import combinations, permutations, product
from math import factorial
from critical_checks import ROOT, check, degrees, checked_coloring, connected_support
from degree_profile_checks import analyze, fresh_row, bounded_labeled_count
from overfull_checks import overfull_witness


def refined_orbit(n, edges):
    adj=[[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v); adj[v].append(u)
    labels=[len(a) for a in adj]
    while True:
        sig=[(labels[v],tuple(sorted(labels[u] for u in adj[v]))) for v in range(n)]
        distinct={s:i for i,s in enumerate(sorted(set(sig)))}
        new=[distinct[s] for s in sig]
        if len(set(new))==len(set(labels)):
            labels=new; break
        labels=new
    groups=[[v for v in range(n) if labels[v]==c] for c in sorted(set(labels))]
    bits=[[0]*n for _ in range(n)]
    for i,(u,v) in enumerate(combinations(range(n),2)):
        bits[u][v]=bits[v][u]=1<<i
    best=None; aut=0
    for blocks in product(*(permutations(g) for g in groups)):
        inv=[0]*n
        for i,v in enumerate(v for g in blocks for v in g): inv[v]=i
        m=sum(bits[inv[u]][inv[v]] for u,v in edges)
        if best is None or m<best: best=m; aut=1
        elif m==best: aut+=1
    check(aut>0 and factorial(n)%aut==0,'Invalid stabilizer')
    return best,factorial(n)//aut,max(map(len,adj),default=0)


def generate():
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    p=list(combinations(range(7),2)); seen={}
    for m in data['7']:
        edges=[e for i,e in enumerate(p) if m>>i&1]
        for subset in range(128):
            f=edges+[(v,7) for v in range(7) if subset>>v&1]
            c,w,k=refined_orbit(8,f)
            if c in seen: check(seen[c]==(w,k),'Inconsistent orbit')
            else: seen[c]=(w,k)
    check(sum(w for w,k in seen.values())==1<<28,'Extension orbit coverage incomplete')
    return sorted(seen)


def run():
    p=list(combinations(range(8),2))
    candidates=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    check(isinstance(candidates,list) and len(candidates)==len(set(candidates)),'Duplicate input masks')
    seen=set(); hist={}; profiles=dict(n=8,**fresh_row())
    for m in candidates:
        check(type(m) is int and 0<=m<1<<28,'Invalid mask')
        e=[x for i,x in enumerate(p) if m>>i&1]
        canon,w,k=refined_orbit(8,e)
        check(canon not in seen,'Isomorphic duplicate')
        seen.add(canon)
        r=hist.setdefault(k,dict(delta=k,representatives=0,labeled=0,eligible_representatives=0,eligible_labeled=0,colorable_representatives=0,colorable_labeled=0,overfull_representatives=0,overfull_labeled=0,critical_representatives=0,critical_labeled=0))
        r['representatives']+=1; r['labeled']+=w
        s=overfull_witness(8,e,k)
        if s is not None:
            check(sum((s>>u&1) and (s>>v&1) for u,v in e)>k*(s.bit_count()//2),'Invalid overfull witness')
            check(checked_coloring(8,e,k+1) is not None,'Palette upper bound witness missing')
            r['overfull_representatives']+=1; r['overfull_labeled']+=w
            critical=True
            for i in range(len(e)):
                f=e[:i]+e[i+1:]
                if overfull_witness(8,f,k) is not None:
                    critical=False; break
                check(checked_coloring(8,f,k) is not None,'Nonoverfull deletion cannot be colored')
            if critical:
                r['critical_representatives']+=1; r['critical_labeled']+=w
                check(connected_support(8,e,degrees(8,e)),'Disconnected critical support')
                analyze(8,e,k,profiles)
        else:
            check(checked_coloring(8,e,k) is not None,'Nonoverfull graph lacks coloring: '+str(m))
            r['colorable_representatives']+=1; r['colorable_labeled']+=w
        if 3*k>8:
            r['eligible_representatives']+=1; r['eligible_labeled']+=w
    rows=[hist[k] for k in sorted(hist)]
    check(sum(r['labeled'] for r in rows)==1<<28,'Orbit sum does not cover all labeled graphs')
    for r in rows:
        k=r['delta']
        count=bounded_labeled_count((k,)*8)-(bounded_labeled_count((k-1,)*8) if k else 0)
        check(r['labeled']==count,'Independent degree-capacity recurrence mismatch')
        check(r['representatives']==r['colorable_representatives']+r['overfull_representatives'],'Incomplete witness classification')
        check(r['labeled']==r['colorable_labeled']+r['overfull_labeled'],'Incomplete labeled witness classification')
        print('[ORDER8] '+json.dumps(r),flush=True)
    print('[ORDER8 CRITICAL] '+json.dumps(profiles),flush=True)
    return rows,profiles

if __name__=='__main__': run()
