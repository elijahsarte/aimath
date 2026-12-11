"""R43: exhaustive necessary degree-four critical profiles; exact, read-only."""
import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import factorial
from critical_checks import ROOT, check, degrees, checked_coloring, connected_support
from strip_checks import degree_graphs, degree_count, nonoverfull
from oddset_checks import matchings
from low_cut_checks import cubic_witnesses
from overfull_checks import verify_coloring


def profiles(n):
    # Vizing adjacency lemma, parity, and earlier deficient-vertex restrictions.
    for a in range(n):
        for b in range(n-a):
            c=n-a-b; D=2*a+b
            if c<2 or a+b<3 or D%2 or D<4 or c<2*a+b:continue
            if n%2==0 and a and D<6:continue
            for t in range(b//2+1):
                if 4*a+3*b-2*t>2*c or (a+b==3 and t):continue
                if n%2==0 and t and D<6:continue
                if n%2 and a+b==3 and min([2]*a+[1]*b)<(D-4)//2+1:continue
                yield a,b,c,t


def incidence(a,b,c,t):
    r=a+b; target=(2,)*a+(2,)*(2*t)+(3,)*(b-2*t)
    masks=[0]+[1<<i for i in range(r)]+[(1<<i)|(1<<j) for i,j in combinations(range(a,r),2)]
    masks.sort()
    def go(i,left,rows):
        if len(rows)==c:
            if not any(left):yield tuple(rows)
            return
        for m in masks[i:]:
            rem=tuple(x-((m>>j)&1) for j,x in enumerate(left))
            if min(rem,default=0)<0 or max(rem,default=0)>c-len(rows)-1:continue
            if sum(rem)>2*(c-len(rows)-1):continue
            yield from go(masks.index(m),rem,rows+[m])
    yield from go(0,target,[])


def incidence_count(a,b,c,t):
    target=(2,)*a+(2,)*(2*t)+(3,)*(b-2*t)
    @lru_cache(None)
    def go(i,left):
        if i==0:return int(not any(left))
        active=[j for j,x in enumerate(left) if x]
        total=go(i-1,left)
        for j in active:
            total+=go(i-1,tuple(x-(v==j) for v,x in enumerate(left)))
        for j,k in combinations([j for j in active if j>=a],2):
            total+=go(i-1,tuple(x-(v in (j,k)) for v,x in enumerate(left)))
        return total
    return go(c,target)


def multiplicity(rows):
    m=factorial(len(rows))
    for v in Counter(rows).values():m//=factorial(v)
    return m


def val(n,e,d,k):
    nbr=[set() for _ in range(n)]
    for u,v in e:nbr[u].add(v);nbr[v].add(u)
    return all(sum(d[w]==k for w in nbr[u] if w!=v)>=k-d[v]+1 for x,y in e for u,v in ((x,y),(y,x)))


def quartic_run():
    out=[]
    for n in (9,10,11):
        for a,b,c,t in profiles(n):
            row=dict(n=n,a=a,b=b,c=c,t=t,incidence=0,labeled_incidence=0,independent_incidence=incidence_count(a,b,c,t),graphs=0,labeled_graphs=0,independent_graphs=0,val=0,connected=0,nonoverfull=0,colorable=0,safe=0,matching_checks=0,negative=0)
            for masks in incidence(a,b,c,t):
                row['incidence']+=1; mult=multiplicity(masks);row['labeled_incidence']+=mult
                caps=tuple(4-m.bit_count() for m in masks)
                count=degree_count(tuple(sorted(caps)));row['independent_graphs']+=count*mult
                # Low-low matching fixed by relabeling; major vertex masks sorted.
                cross=tuple((j,a+b+i) for i,m in enumerate(masks) for j in range(a+b) if m>>j&1)
                low=tuple((a+2*i,a+2*i+1) for i in range(t))
                seen=0
                for direct in degree_graphs(caps):
                    seen+=1;row['graphs']+=1;row['labeled_graphs']+=mult
                    e=tuple(sorted(low+cross+tuple((u+a+b,v+a+b) for u,v in direct)))
                    d=degrees(n,e);check(d==[2]*a+[3]*b+[4]*c,'profile degree')
                    if not val(n,e,d,4):continue
                    row['val']+=1
                    if not connected_support(n,e,d):continue
                    row['connected']+=1
                    if not nonoverfull(n,e,4):continue
                    row['nonoverfull']+=1
                    coloring=checked_coloring(n,e,4)
                    if coloring is None:
                        row['negative']+=1;raise RuntimeError(f'quartic profile obstruction {n} {e}')
                    row['colorable']+=1
                    M={edge for edge,col in zip(e,coloring) if col==0}
                    check(not cubic_witnesses(n,tuple(f for f in e if f not in M)),'color class unsafe')
                    row['safe']+=1
                    # Independently seek a safe matching, no input coloring.
                    if row['nonoverfull']<=32:
                        major={i for i in range(n) if d[i]==4}
                        for m in matchings(n,e):
                            row['matching_checks']+=1
                            if not major<={v for f in m for v in f}:continue
                            if not cubic_witnesses(n,tuple(f for f in e if f not in m)):break
                        else:raise RuntimeError('independent safe matching absent')
                check(seen==count,'major degree enumeration coverage')
            check(row['labeled_incidence']==row['independent_incidence'],'incidence coverage')
            check(row['labeled_graphs']==row['independent_graphs'],'major coverage')
            out.append(row);print('[QUARTIC PROFILE]',row,flush=True)
    return out

def low_capacity(k, ds, even=False, nonoverfull_support=False):
    """Profile-only upper bound on low-neighbor count, and rational major budget."""
    D=sum(k-d for d in ds);r=len(ds);caps=[]
    for i,d in enumerate(ds):
        possible=sorted((e for j,e in enumerate(ds) if i!=j and d+e>=k+2
                         and (not even or D>=2*(2*k-d-e+1))),reverse=True)
        cap=max([0]+[j for j,e in enumerate(possible,1) if j<=d-2 and j<=d+e-k-1])
        if r==3 and (even or nonoverfull_support):cap=0
        caps.append(cap)
    budget=sum((Fraction(d-c,d-1) for d,c in zip(ds,caps)),Fraction(0))
    return caps,budget


def general_run():
    result=dict(profiles=0,old_pass=0,new_pass=0,new_exclusions=0,critical_graphs=0,vertex_checks=0,strict_critical=0,independent_cap_checks=0)
    for k in range(2,9):
        for n in range(k+1,3*k):
            for r in range(3,n-1):
                c=n-r
                for ds in combinations_with_replacement(range(2,k),r):
                    D=sum(k-d for d in ds)
                    if (k*n-D)%2 or (n%2 and D<k) or (n%2==0 and D<2*(k-min(ds)+1)):continue
                    old=sum((Fraction(2,d-1) for d in ds),Fraction(0))
                    if old>c:continue
                    result['profiles']+=1;result['old_pass']+=1
                    caps,new=low_capacity(k,ds,n%2==0,True)
                    check(new>=old,'charge bound weakened')
                    result['new_pass']+=new<=c;result['new_exclusions']+=new>c
                    # Independent subset enumeration, on bounded profiles only.
                    if r<=6:
                        for i,d in enumerate(ds):
                            feasible=0
                            for j in range(min(d-2,r-1)+1):
                                for S in combinations([v for v in range(r) if v!=i],j):
                                    if r==3 and j:continue
                                    if all(j<=d+ds[v]-k-1 and (n%2 or D>=2*(2*k-d-ds[v]+1)) for v in S):feasible=max(feasible,j)
                            check(feasible==caps[i],'independent low capacity');result['independent_cap_checks']+=1
    def inspect(n,e,k):
        d=degrees(n,e);U=[i for i,x in enumerate(d) if x];L=[i for i in U if d[i]<k];c=len(U)-len(L)
        even=len(U)%2==0;no=nonoverfull(n,e,k)
        ds=[d[i] for i in L];caps,bound=low_capacity(k,ds,even,no)
        old=sum((Fraction(2,x-1) for x in ds),Fraction(0));actual=Fraction(0)
        for v,cap in zip(L,caps):
            low=sum(v in f and all(d[w]<k for w in f) for f in e)
            check(low<=cap,'critical low-neighbor capacity');result['vertex_checks']+=1
            actual+=Fraction(d[v]-low,d[v]-1)
        check(old<=bound<=actual<=c,'critical sharpened major charge')
        result['critical_graphs']+=1;result['strict_critical']+=bound>old
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(2,8):
        pairs=list(combinations(range(n),2))
        for mask in data[str(n)]:
            e=tuple(f for i,f in enumerate(pairs) if mask>>i&1);k=max(degrees(n,e))
            if k<2 or checked_coloring(n,e,k) is not None:continue
            if all(checked_coloring(n,e[:i]+e[i+1:],k) is not None for i in range(len(e))):inspect(n,e,k)
    catalog=json.loads((ROOT/'results/R29.json').read_text())['catalog']
    from strip_checks import make_core
    for row in catalog:
        for p in row['patterns']:inspect(row['n'],make_core(row['n'],tuple(map(tuple,p['direct']))),3)
    return result


def run():
    return dict(quartic=quartic_run(),general=general_run())

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True),flush=True)
