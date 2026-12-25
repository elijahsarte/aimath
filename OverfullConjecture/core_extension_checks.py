"""R41 exhaustive degree-four supergraphs of R29 residual cores.
Read-only standard-library verifier.  All labels of the fixed core are covered
by relabeling; the two possible unused vertices are explicitly included.
"""
import json
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from critical_checks import ROOT, check, degrees, checked_coloring
from overfull_checks import verify_coloring
from strip_checks import make_core, nonoverfull, independent_three
from oddset_checks import matchings


def automorphisms(n,b,C):
    """Degree-2 vertices and their disjoint major pairs determine all core maps."""
    m=b-3; cs=set(C); out=[]
    for p in permutations(range(3)):
        for flips in product(range(2),repeat=3):
            for tail in permutations(range(6,m)):
                f=tuple(2*p[i//2]+((i%2)^flips[i//2]) for i in range(6))+tail+tuple(m+j for j in p)
                if {tuple(sorted((f[u],f[v]))) for u,v in C}!=cs:continue
                for extra in permutations(range(b,n)):
                    g=f+extra
                    check(sorted(g)==list(range(n)),'invalid automorphism')
                    out.append(g)
    check(len(out)==len(set(out)) and tuple(range(n)) in out,'automorphism list')
    return out


def count_all(n,cap,missing,reverse=False):
    """Independent count by first/last vertex capacity recursion."""
    order=tuple(reversed(range(n))) if reverse else tuple(range(n))
    @lru_cache(None)
    def go(i,c):
        if i==n:return 1
        v=order[i]
        avail=[j for j in range(1,len(c)) if c[j] and tuple(sorted((v,order[i+j]))) in missing]
        res=0
        for t in range(min(c[0],len(avail))+1):
            for S in combinations(avail,t):
                d=list(c[1:])
                for j in S:d[j-1]-=1
                res+=go(i+1,tuple(d))
        return res
    return go(0,tuple(cap[v] for v in order))


def maximal_extensions(n,cap,missing,idx):
    """Enumerate every degree-maximal extension by finalized-vertex recursion.
    A finalized deficient vertex cannot have a missing edge to another such
    vertex.  Prune only when that condition is already violated.
    """
    d=list(cap);opts=[[j for j in range(i+1,n) if (i,j) in missing] for i in range(n)]
    prev=[[(j,idx[j,i]) for j in range(i) if (j,i) in missing] for i in range(n)]
    def go(i,mask,deficient):
        if i==n:
            yield mask;return
        avail=[j for j in opts[i] if d[j]]
        allow_def=all(not(deficient>>j&1) or mask&bit for j,bit in prev[i])
        for t in range(0 if allow_def else d[i],min(d[i],len(avail))+1):
            for S in combinations(avail,t):
                for j in S:d[j]-=1
                yield from go(i+1,mask|sum(idx[i,j] for j in S),deficient|((1<<i) if t<d[i] else 0))
                for j in S:d[j]+=1
    yield from go(0,0,0)


def brute_maxima(n,cap,missing,idx,rows):
    """Unpruned independent traversal, in reverse vertex order, with maximality
    both under the degree cap and under the full density constraints."""
    d=list(cap); order=list(reversed(range(n))); maxima=set();safe_maxima=set();total=safe=0
    missing=tuple(sorted(missing))
    def go(i,mask):
        nonlocal total,safe
        if i==n:
            total+=1
            free=[idx[u,v] for u,v in missing if d[u] and d[v] and not mask&idx[u,v]]
            if not free:maxima.add(mask)
            blocked=0
            for _,avail,t in rows:
                c=(mask&avail).bit_count()
                if c>t:return
                if c==t:blocked|=avail
            safe+=1
            if all(bit&blocked for bit in free):safe_maxima.add(mask)
            return
        u=order[i];avail=[v for v in order[i+1:] if d[v] and (v,u) in idx]
        for t in range(min(d[u],len(avail))+1):
            for S in combinations(avail,t):
                d[u]-=t
                for v in S:d[v]-=1
                go(i+1,mask|sum(idx[v,u] for v in S))
                for v in S:d[v]+=1
                d[u]+=t
    go(0,0);return total,maxima,safe,safe_maxima


def inspect(n,b,C,pattern):
    check(nonoverfull(n,C,3) and not independent_three(n,C)[0],'core boundary premise')
    cap=tuple(4-d for d in degrees(n,C));E=tuple(sorted(set(combinations(range(n),2))-set(C)));missing=set(E)
    idx={e:1<<i for i,e in enumerate(E)}
    total=count_all(n,cap,missing);other=count_all(n,cap,missing,True)
    check(total==other,'independent capacity count mismatch')
    # Every possible overfull witness is represented. Even subsets cannot
    # violate the bound under degree <=4. For an odd subset, use only rows
    # whose optional capacity can exceed the original slack.
    rows=[];row_checks=0
    for s in range(1,1<<n):
        h=s.bit_count()//2
        if not s.bit_count()%2:continue
        core_count=sum(1 for u,v in C if s>>u&1 and s>>v&1)
        avail=sum(idx[u,v] for u,v in E if s>>u&1 and s>>v&1)
        slack=4*h-core_count
        check(slack>=0,'base overfull')
        capacity=min(avail.bit_count(),sum(cap[v] for v in range(n) if s>>v&1)//2)
        if capacity>slack:rows.append((s,avail,slack))
        row_checks+=1
    maps=automorphisms(n,b,C)
    # Small table for exact bit-permutation; no canonical labeling heuristic.
    tables=[]
    for f in maps:
        target=[idx[tuple(sorted((f[u],f[v])))] for u,v in E]
        check(len(set(target))==len(E),'edge map not bijective')
        chunks=[]
        for start in range(0,len(E),8):
            vals=[0];seg=target[start:start+8]
            for bit in seg:vals+= [x|bit for x in vals]
            chunks.append(vals)
        tables.append(chunks)
    def orbit(mask):
        parts=[(mask>>i)&255 for i in range(0,len(E),8)]
        return {sum(tab[x] for tab,x in zip(chunks,parts)) for chunks in tables}
    row=dict(n=n,core_order=b,pattern=pattern,all_extensions=total,independent_count=other,automorphisms=len(maps),odd_rows=row_checks,active_rows=len(rows),degree_maxima=0,independent_maxima=0,nonoverfull_extensions=0,overfull_extensions=0,nonoverfull_maxima=0,unique_states=0,orbit_states=0,overfull_states=0,density_branches=0,positive_states=0,coloring_edges=0,independent_colorings=0,independent_matching_checks=0,noncolorable=0,restriction_checks=0)
    seen=set();maxima=set();positive=[]
    def edges(mask):return tuple(sorted(C+tuple(e for i,e in enumerate(E) if mask>>i&1)))
    def visit(mask):
        if mask in seen:return
        o=orbit(mask);check(mask in o and not(o&seen),'orbit partition mismatch');seen.update(o)
        row['unique_states']+=1;row['orbit_states']+=len(o)
        best=None
        for s,avail,t in rows:
            present=mask&avail;q=present.bit_count()-t
            if q>0:
                score=comb(present.bit_count(),q)
                if best is None or score<best[0]:best=(score,s,present,q)
        G=edges(mask)
        check(max(degrees(n,G))<=4 and len(G)==len(C)+mask.bit_count(),'invalid extension')
        if best is not None:
            _,s,present,q=best
            actual=sum(s>>u&1 and s>>v&1 for u,v in G)-4*(s.bit_count()//2)
            check(actual==q>0,'invalid overfull witness')
            row['overfull_states']+=1
            bits=[1<<i for i in range(len(E)) if present>>i&1]
            for deleted in combinations(bits,q):
                child=mask^sum(deleted);row['density_branches']+=1
                visit(child)
            return
        # Independent count of every odd set for a deterministic subset of
        # positive orbit representatives; every other positive has an explicit
        # proper coloring, which itself proves all odd-set inequalities.
        c=checked_coloring(n,G,4)
        if c is None:
            row['noncolorable']+=1
            raise RuntimeError(f'Nonoverfull degree-four core extension not colorable: {G}')
        check(verify_coloring(n,G,4,c),'invalid four-color certificate')
        row['positive_states']+=1;row['coloring_edges']+=len(G)
        check(verify_coloring(n,C,4,[dict(zip(G,c))[e] for e in C]),'restriction to core invalid')
        row['restriction_checks']+=1
        if row['positive_states']<=32:
            check(nonoverfull(n,G,4),'independent density count disagrees')
            # Independent matching/three-color test and explicit certificate
            # of the first color removal, without using the supplied coloring.
            major={v for v,d in enumerate(degrees(n,G)) if d==4};found=False
            for M in matchings(n,G):
                row['independent_matching_checks']+=1
                if not major<={v for e in M for v in e}:continue
                H=tuple(e for e in G if e not in M)
                if independent_three(n,H)[0]:found=True;break
            check(found,'independent four-color search disagrees')
            row['independent_colorings']+=1
        positive.append(mask)
    for mask in maximal_extensions(n,cap,missing,idx):
        check(mask not in maxima,'duplicate maximal extension');maxima.add(mask)
        G=edges(mask);d=degrees(n,G)
        check(all(mask&idx[u,v] or d[u]==4 or d[v]==4 for u,v in E),'nonmaximal leaf')
        visit(mask)
    row['degree_maxima']=len(maxima)
    count,ind,safe,safe_maxima=brute_maxima(n,cap,missing,idx,rows)
    check(count==total and ind==maxima,'independent maximal coverage mismatch')
    row['independent_maxima']=len(ind)
    row['nonoverfull_extensions']=safe
    row['overfull_extensions']=total-safe
    row['nonoverfull_maxima']=len(safe_maxima)
    positive_orbits=set().union(*(orbit(mask) for mask in positive))
    check(safe_maxima<=positive_orbits,'independent nonoverfull maximal extension not covered')
    check(maxima<=seen and row['positive_states'] and row['unique_states']==row['positive_states']+row['overfull_states'],'incomplete extension cover')
    # Verify the entire recursive cover DAG: a positive node terminates;
    # every overfull node has all its required children present modulo orbit.
    # visit performed these checks at creation; degree-maximal roots cover
    # all degree-bounded extensions by finite greedy addition.
    print('[CORE EXTENSION COVER] '+json.dumps(row,sort_keys=True),flush=True)
    return row


def run():
    data=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))['catalog'];out=[]
    for r in data:
        b=r['n']
        for i,p in enumerate(r['patterns']):
            C=make_core(b,tuple(map(tuple,p['direct'])))
            for n in range(b,12):out.append(inspect(n,b,C,i))
    return out

if __name__=='__main__':run()
