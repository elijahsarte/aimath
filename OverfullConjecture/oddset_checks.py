"""Exact read-only odd-set uncrossing and matching deletion checks."""
import json
from itertools import combinations
from critical_checks import ROOT, check, degrees, checked_coloring
from overfull_checks import overfull_witness

def counts(n,edges):
    adj=[0]*n
    for a,b in edges: adj[a]|=1<<b; adj[b]|=1<<a
    out=[0]*(1<<n)
    for s in range(1,1<<n):
        v=(s&-s).bit_length()-1; t=s^(1<<v)
        out[s]=out[t]+(adj[v]&t).bit_count()
    return out

def matchings(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in edges: adj[a].append(b); adj[b].append(a)
    def go(s,m):
        if not s: yield tuple(m); return
        v=(s&-s).bit_length()-1; t=s^(1<<v)
        yield from go(t,m)
        for u in adj[v]:
            if t>>u&1: yield from go(t^(1<<u),m+[(min(v,u),max(v,u))])
    yield from go((1<<n)-1,[])

def fresh(n):
    return dict(n=n,graphs=0,nonoverfull=0,tight_sets=0,minimal_tight_sets=0,disjoint_pairs=0,singleton_pairs=0,swap_pairs=0,uncrossing_pairs=0,packing_checks=0,safe_color_classes=0,all_matchings=0,saturating_matchings=0,safe_matchings=0,unsafe_tight_pass=0,unsafe_tight_fail=0,unsafe_degree_fail=0)

def inspect(n,edges,row,exhaust=False):
    row['graphs']+=1
    d=degrees(n,edges); k=max(d,default=0)
    if k==0: return None
    ec=counts(n,edges); odd=[s for s in range(1,1<<n) if s.bit_count()%2]
    f=[k*s.bit_count()-2*e for s,e in enumerate(ec)]
    check(all(x>=0 for x in f),'negative deficiency-cut score')
    if any(f[s]<k for s in odd): return None
    row['nonoverfull']+=1
    tight=[s for s in odd if s.bit_count()>1 and f[s]==k]
    check(all(s.bit_count()>=k for s in tight),'nontrivial tight size')
    minimal=[]
    for s in sorted(tight,key=int.bit_count):
        if not any(t&s==t for t in minimal): minimal.append(s)
    row['tight_sets']+=len(tight); row['minimal_tight_sets']+=len(minimal)
    allv=(1<<n)-1
    def between(a,b): return ec[a|b]-ec[a]-ec[b]
    for a,b in combinations(tight,2):
        i=a&b; p=a&~b; q=b&~a; u=a|b
        if i.bit_count()%2:
            check(f[i]==k and f[u]==k and between(p,q)==0,'odd intersection uncrossing')
        else:
            check(f[p]==k and f[q]==k,'even intersection uncrossing')
            check(all(d[v]==k for v in range(n) if i>>v&1) and between(i,allv^u)==0,'even intersection saturation')
        row['uncrossing_pairs']+=1
    for a,b in combinations(minimal,2):
        i=a&b
        if not i: row['disjoint_pairs']+=1
        elif i.bit_count()==1: row['singleton_pairs']+=1
        else:
            check(i.bit_count()%2==0 and (a^b).bit_count()==2,'minimal tight-set overlap')
            row['swap_pairs']+=1
    if n<3*k:
        check(not any(not(a&b or a&c or b&c) for a,b,c in combinations(minimal,3)),'three disjoint tight sets')
        row['packing_checks']+=1
    major=sum(1<<v for v in range(n) if d[v]==k)
    relevant=[(s,ec[s]-(k-1)*(s.bit_count()//2)) for s in odd if s.bit_count()>=k and ec[s]>(k-1)*(s.bit_count()//2)]
    em=set(edges)
    def classify(m,independent=False):
        masks=[(1<<a)|(1<<b) for a,b in m]; covered=0
        for e in masks:
            check(not(covered&e),'not a matching'); covered|=e
        sat=major&covered==major
        safe=sat and all(sum(s&e==e for e in masks)>=r for s,r in relevant)
        tight_ok=all(sum(s&e==e for e in masks)==s.bit_count()//2 for s in tight)
        if independent:
            rem=sorted(em-set(m)); rd=degrees(n,rem)
            direct=max(rd,default=0)<=k-1 and overfull_witness(n,rem,k-1) is None
            check(safe==direct,f'matching criterion differs: {n=} {edges=} {k=} {m=} {sat=} {safe=} {direct=} {relevant=} {rem=} {rd=}')
        return sat,safe,tight_ok
    c=checked_coloring(n,edges,k)
    if c is not None:
        for color in range(k):
            sat,safe,tight_ok=classify([e for e,a in zip(edges,c) if a==color])
            check(sat and safe and tight_ok,'color class not safe'); row['safe_color_classes']+=1
    elif n<3*k: raise RuntimeError('eligible nonoverfull graph not colorable')
    example=None
    if exhaust:
        for m in matchings(n,edges):
            sat,safe,tight_ok=classify(m,True); row['all_matchings']+=1
            if not sat: row['unsafe_degree_fail']+=1; continue
            row['saturating_matchings']+=1
            if safe: row['safe_matchings']+=1
            elif tight_ok:
                row['unsafe_tight_pass']+=1
                if example is None: example=dict(n=n,k=k,edges=[list(e) for e in edges],matching=[list(e) for e in m])
            else: row['unsafe_tight_fail']+=1
    return example

def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows=[]; example=None
    for n in range(9):
        p=list(combinations(range(n),2)); row=fresh(n)
        masks=atlas[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
        for m in masks:
            ex=inspect(n,[e for i,e in enumerate(p) if m>>i&1],row,n<=7)
            if ex and example is None: example=ex
        rows.append(row); print('[ODDSET] '+json.dumps(row),flush=True)
    p=sorted({tuple(sorted(e)) for i in range(5) for e in [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]})
    edges=[(a-1,b-1) for a,b in p if 0 not in (a,b)]
    boundary=fresh(9); inspect(9,edges,boundary,True)
    check(boundary['safe_matchings']==0 and boundary['saturating_matchings']>0,'Petersen boundary safe matching')
    print('[ODDSET BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[TIGHT-ONLY OBSTRUCTION] '+json.dumps(example),flush=True)
    return rows,boundary,example

if __name__=='__main__': run()
