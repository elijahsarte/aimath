"""R08: exact regular double, odd cuts, and integral matching obstruction.
Standard library, no writes. Multiedges represented by distinct edge indices.
"""
import json
from itertools import combinations
from collections import Counter
from pathlib import Path
from critical_checks import check, checked_coloring, degrees, witnesses
from fan_checks import missing
ROOT=Path(__file__).resolve().parent


def double(n, edges, k):
    d=degrees(n,edges)
    check(all(x<=k for x in d),'Degree exceeds palette')
    return edges+[(a+n,b+n) for a,b in edges]+[(v,v+n) for v in range(n) for _ in range(k-d[v])]


def cuts(n,edges):
    em=[(1<<a)|(1<<b) for a,b in edges]
    return [sum((s&e).bit_count()==1 for e in em) for s in range(1<<n)]


def odd_min(n,cut):
    return min((cut[s] for s in range(1<<n) if s.bit_count()%2),default=None)


def subset_def(n,edges,k):
    d=degrees(n,edges)
    return [sum(k-d[v] for v in range(n) if s>>v&1) for s in range(1<<n)]


def perfect(n,edges,ids):
    return len(ids)*2==n and len(set(ids))==len(ids) and all(0<=i<len(edges) for i in ids) and len({v for i in ids for v in edges[i]})==n


def perfect_matchings(n,edges):
    incident=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        incident[a].append((b,i)); incident[b].append((a,i))
    def walk(rem,ids):
        if not rem:
            yield tuple(ids); return
        v=(rem&-rem).bit_length()-1
        for u,i in incident[v]:
            if rem>>u&1:
                yield from walk(rem^(1<<v)^(1<<u),ids+[i])
    yield from walk((1<<n)-1,[])


def lift(n,edges,k,c,D):
    cc=list(c)+list(c)+[a for m in missing(n,k,edges,c) for a in sorted(m)]
    check(len(cc)==len(D),'Lift length')
    matchings=[[i for i,a in enumerate(cc) if a==b] for b in range(k)]
    check(all(perfect(2*n,D,m) for m in matchings),'Lift did not give perfect matchings')
    check(sorted(i for m in matchings for i in m)==list(range(len(D))),'Lift not a partition')
    if k:
        # Removing one matching leaves a (k-1)-regular graph with every odd cut >= k-1,
        # because the remaining k-1 disjoint perfect matchings cross each odd cut.
        first=set(matchings[0]); rem=[e for i,e in enumerate(D) if i not in first]
        check(all(x==k-1 for x in degrees(2*n,rem)),'Residual degree')
    return len(matchings)


def inspect(n,edges,k,exhaust=False):
    D=double(n,edges,k)
    check(all(x==k for x in degrees(2*n,D)),'Double not regular')
    c=cuts(n,edges); df=subset_def(n,edges,k)
    score=[a+b for a,b in zip(c,df,strict=True)]
    internal=[sum((s>>a&1) and (s>>b&1) for a,b in edges) for s in range(1<<n)]
    for s in range(1<<n):
        check(score[s]==k*s.bit_count()-2*internal[s],'Deficiency-cut identity')
    odd=odd_min(n,score)
    w=witnesses(n,edges,k)
    check(bool(w)==(odd is not None and odd<k),'Odd-cut / overfull mismatch')
    tested=0
    if exhaust:
        dc=cuts(2*n,D)
        for A in range(1<<n):
            for B in range(1<<n):
                t=A^(B); actual=dc[A|(B<<n)]
                check(actual==c[A]+c[B]+df[t] and actual>=score[t],'Double cut identity or subadditivity')
                tested+=1
        check(odd_min(2*n,dc)==odd,'Double minimum odd cut mismatch')
    elif w:
        # Explicit odd cut witness in left copy of the double.
        S=w[0]
        check(S.bit_count()%2==1 and sum(((S>>a&1) != (S>>b&1)) for a,b in D)<k,'Invalid odd cut witness')
    return D,odd,tested


def boundary_case():
    p=sorted({tuple(sorted(e)) for i in range(5) for e in [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]})
    edges=[(a-1,b-1) for a,b in p if 0 not in (a,b)]
    n,k=9,3
    D,odd,tested=inspect(n,edges,k,True)
    check(odd==k and checked_coloring(n,edges,k) is None,'Boundary changed')
    # Explicit fractional matching decomposition of original graph: all six
    # Petersen perfect matchings, each weighted 1/2, restricted to the nine vertices.
    pm=list(perfect_matchings(10,p))
    check(len(pm)==6 and all(perfect(10,p,m) for m in pm),'Petersen perfect matching list')
    freq=Counter(i for m in pm for i in m)
    check(all(freq[i]==2 for i in range(len(p))),'Fractional multiplicities')
    restricted=[]
    for m in pm:
        es=[(p[i][0]-1,p[i][1]-1) for i in m if 0 not in p[i]]
        check(len({v for e in es for v in e})==2*len(es),'Restricted matching invalid')
        restricted.append(es)
    check(Counter(e for m in restricted for e in m)==Counter({e:2 for e in edges}),'Fractional coverage')
    # Exact enumeration of all perfect matchings of the double: removing any
    # leaves a 2-regular multigraph. A safe matching exists iff that residual
    # has no odd cut of size 0 (equivalently no odd component).
    allpm=list(perfect_matchings(2*n,D)); safe=0; obstruction=0
    for m in allpm:
        check(perfect(2*n,D,m),'Invalid double matching')
        ids=set(m); rem=[e for i,e in enumerate(D) if i not in ids]
        check(all(x==2 for x in degrees(2*n,rem)),'Residual not 2-regular')
        unseen=set(range(2*n)); oddcomponents=[]
        while unseen:
            comp={min(unseen)}
            while True:
                nxt=comp|{v for a,b in rem for u,v in ((a,b),(b,a)) if u in comp}
                if nxt==comp: break
                comp=nxt
            unseen-=comp
            if len(comp)%2: oddcomponents.append(comp)
        if oddcomponents:
            s=oddcomponents[0]
            check(not any((a in s)!=(b in s) for a,b in rem),'Odd residual component not closed')
            obstruction+=1
        else: safe+=1
    check(allpm and safe==0,'Boundary has safe perfect matching')
    return dict(n=n,delta=k,double_vertices=2*n,double_edges=len(D),min_odd_cut=odd,cut_pairs_checked=tested,
                fractional_matchings=len(restricted),fractional_denominator=2,perfect_matchings=len(allpm),unsafe_perfect_matchings=obstruction,safe_perfect_matchings=safe)


def run():
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows=[]
    for n in range(8):
        pairs=list(combinations(range(n),2))
        row=dict(n=n,representatives=0,subset_identities=0,overfull_cut_witnesses=0,integer_factorizations=0,perfect_matchings_in_lifts=0,critical_doubles=0,cut_pairs_checked=0,nonoverfull_noncolorable=0)
        for mask in data[str(n)]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            k=max(degrees(n,edges),default=0)
            col=checked_coloring(n,edges,k)
            critical=col is None and all(checked_coloring(n,edges[:i]+edges[i+1:],k) is not None for i in range(len(edges)))
            D,odd,tested=inspect(n,edges,k,critical)
            row['representatives']+=1; row['subset_identities']+=1<<n
            row['critical_doubles']+=int(critical); row['cut_pairs_checked']+=tested
            if odd is not None and odd<k:
                check(col is None,'Overfull graph colorable'); row['overfull_cut_witnesses']+=1
            elif col is not None:
                row['perfect_matchings_in_lifts']+=lift(n,edges,k,col,D)
                row['integer_factorizations']+=1
            else:
                row['nonoverfull_noncolorable']+=1
                check(n>=3*k,'Eligible nonoverfull noncolorable graph')
        rows.append(row); print('[DOUBLE] '+json.dumps(row),flush=True)
    b=boundary_case(); print('[DOUBLE BOUNDARY] '+json.dumps(b),flush=True)
    return rows,b

if __name__=='__main__': run()
