"""R44: integer incidence packing and exact quintic low-component catalog.
All verification is deterministic, integer/rational, read-only.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from math import factorial
import json
from critical_checks import ROOT,check,degrees,checked_coloring,connected_support
from quartic_profile_checks import low_capacity,val,multiplicity
from strip_checks import degree_count,degree_graphs,nonoverfull,make_core


def packing(ds,demands):
    # Relax distinct low vertices, retain integer capacities of major columns.
    tokens=[d-1 for d,m in sorted(zip(ds,demands)) for _ in range(m)]
    i=bins=0
    while i<len(tokens):
        bins+=1;i+=tokens[i]
    return bins


def bounds(k,ds,c,caps):
    demand=tuple(d-h for d,h in zip(ds,caps))
    return (packing(ds,demand)<=c and max(demand,default=0)<=c
            and (not ds or c>=k-min(ds)+2)
            and sum(ds)>=c*max(0,k-c+1))


def profiles(k,n):
    for r in range(3,n-1):
        for ds in combinations_with_replacement(range(2,k),r):
            D=sum(k-d for d in ds);c=n-r
            if (k*n-D)%2 or (n%2 and D<k) or (n%2==0 and D<2*(k-min(ds)+1)):continue
            if n%2 and r==3 and min(k-d for d in ds)<(D-k)//2+1:continue
            caps,b=low_capacity(k,ds,n%2==0,True)
            if b<=c:yield ds,c,caps


def parts(s,start=(1,0)):
    # (length,cycle flag), paths include singleton; cycles >=3.
    if s==0:yield ();return
    for l in range(start[0],s+1):
        for cyc in range(2 if l>=3 else 1):
            p=(l,cyc)
            if p<start:continue
            for tail in parts(s-l,p):yield (p,)+tail


def low_catalog(ds,n):
    a,b,c=(ds.count(i) for i in (2,3,4));D=sum(5-d for d in ds)
    for t in range(min(b,c)+1):
        for pp in parts(c-t):
            e=[(a+i,a+b+i) for i in range(t)];p=a+b+t
            for l,cyc in pp:
                e.extend((i,i+1) for i in range(p,p+l-1))
                if cyc:e.append((p,p+l-1))
                p+=l
            if len(ds)==3 and e:continue
            if n%2==0 and any(D<2*(11-ds[u]-ds[v]) for u,v in e):continue
            yield tuple(sorted(e)),(t,pp)


def signature(ds,e):
    adj=[set() for _ in ds]
    for u,v in e:adj[u].add(v);adj[v].add(u)
    t=sum(ds[u]!=ds[v] for u,v in e)
    active={v for v,d in enumerate(ds) if d==4 and not any(ds[w]==3 for w in adj[v])};pp=[]
    while active:
        U={min(active)};todo=list(U)
        for v in todo:
            for w in adj[v]:
                if w not in U:U.add(w);todo.append(w)
        active-=U;pp.append((len(U),int(all(len(adj[v])==2 for v in U))))
    return t,tuple(sorted(pp))


def valid_low(ds,n,e):
    h=degrees(len(ds),e);D=sum(5-d for d in ds)
    return (all(x<=d-2 for x,d in zip(h,ds)) and (len(ds)!=3 or not e)
            and all(h[u]<=ds[u]+ds[v]-6 and h[v]<=ds[u]+ds[v]-6
                    and (n%2 or D>=2*(11-ds[u]-ds[v])) for u,v in e))


def oracle_catalog(ds,n):
    # Independently enumerate labeled low graphs; only bounded sizes used.
    pairs=[(u,v) for u,v in combinations(range(len(ds)),2) if ds[u]+ds[v]>=7]
    seen=set();count=0
    for bits in range(1<<len(pairs)):
        e=tuple(f for i,f in enumerate(pairs) if bits>>i&1)
        if valid_low(ds,n,e):seen.add(signature(ds,e));count+=1
    return seen,count


def masks_for(ds,c):
    r=len(ds);minimum=max(0,6-c)
    return tuple(m for m in range(1<<r) if minimum<=m.bit_count()<=min((ds[i]-1 for i in range(r) if m>>i&1),default=3))


def incidence(ds,c,target):
    masks=masks_for(ds,c);r=len(ds)
    def go(start,left,rows):
        remain=c-len(rows)
        if not remain:
            if not any(left):yield tuple(rows)
            return
        if max(left,default=0)>remain or sum(left)<remain*max(0,6-c) or packing(ds,left)>remain:return
        for j in range(start,len(masks)):
            m=masks[j];rem=tuple(x-(m>>i&1) for i,x in enumerate(left))
            if min(rem,default=0)>=0:yield from go(j,rem,rows+[m])
    yield from go(0,tuple(target),[])


def ordered_count(ds,c,target):
    masks=masks_for(ds,c);r=len(ds)
    @lru_cache(None)
    def go(rem,left):
        if not rem:return int(not any(left))
        if max(left,default=0)>rem or sum(left)<rem*max(0,6-c):return 0
        total=0
        for m in masks:
            a=tuple(x-(m>>i&1) for i,x in enumerate(left))
            if min(a,default=0)>=0:total+=go(rem-1,a)
        return total
    return go(c,tuple(target))


def complete_small():
    result=[]
    for n in (9,10):
        for ds,c,caps in profiles(5,n):
            r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,excluded=0,incidences=0,ordered=0,independent_ordered=0,graphs=0,labeled=0,independent_labeled=0,connected=0,nonoverfull=0,colorings=0,oracle_low_graphs=0)
            catalog=list(low_catalog(ds,n));expected,ct=oracle_catalog(ds,n);row['oracle_low_graphs']=ct
            check({s for _,s in catalog}==expected and len(catalog)==len(expected),'low catalog coverage')
            for low,s in catalog:
                row['components']+=1;check(valid_low(ds,n,low),'catalog invalid')
                target=tuple(d-h for d,h in zip(ds,degrees(r,low)))
                if not bounds(5,ds,c,tuple(d-x for d,x in zip(ds,target))):
                    row['excluded']+=1
                    check(ordered_count(ds,c,target)==0,'packing excluded feasible incidence')
                    continue
                independent=ordered_count(ds,c,target);row['independent_ordered']+=independent
                for masks in incidence(ds,c,target):
                    row['incidences']+=1;mult=multiplicity(masks);row['ordered']+=mult
                    major_deg=tuple(5-m.bit_count() for m in masks)
                    num=degree_count(tuple(sorted(major_deg)));row['independent_labeled']+=num*mult
                    cross=tuple((i,r+j) for j,m in enumerate(masks) for i in range(r) if m>>i&1)
                    actual=0
                    for E in degree_graphs(major_deg):
                        actual+=1;row['graphs']+=1;row['labeled']+=mult
                        e=tuple(sorted(low+cross+tuple((u+r,v+r) for u,v in E)))
                        d=degrees(n,e);check(d==list(ds)+[5]*c and val(n,e,d,5),'quintic incidence invalid')
                        if not connected_support(n,e,d):continue
                        row['connected']+=1
                        if not nonoverfull(n,e,5):continue
                        row['nonoverfull']+=1
                        check(checked_coloring(n,e,5) is not None,f'quintic obstruction {n} {e}')
                        row['colorings']+=1
                    check(actual==num,'quintic major recursion count')
            check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'quintic counts')
            result.append(row);print('[QUINTIC SMALL]',row,flush=True)
    return result


def general_run():
    rows=[]
    for k in range(2,9):
        row=dict(k=k,charge_pass=0,packing_fail=0,distinct_fail=0,major_capacity_fail=0,total_capacity_fail=0,remaining=0)
        for n in range(k+1,3*k):
            for ds,c,caps in profiles(k,n):
                row['charge_pass']+=1;demands=tuple(d-h for d,h in zip(ds,caps))
                if packing(ds,demands)>c:row['packing_fail']+=1
                elif max(demands)>c:row['distinct_fail']+=1
                elif c<k-min(ds)+2:row['major_capacity_fail']+=1
                elif sum(ds)<c*max(0,k-c+1):row['total_capacity_fail']+=1
                else:row['remaining']+=1
        rows.append(row);print('[INTEGER PACKING]',row,flush=True)
    return rows


def graphical(seq):
    # Erdos-Gallai inequalities, integer only.
    d=sorted(seq,reverse=True);n=len(d)
    return (all(0<=v<n for v in d) and sum(d)%2==0 and
            all(sum(d[:j])<=j*(j-1)+sum(min(j,x) for x in d[j:]) for j in range(1,n+1)))


def realize_incidence(ds,c,target):
    """Exact feasibility, including graphical major residual degree sequence.
    Quotient partial demands by permutations within equal original degrees.
    Return actual labeled mask witness by backtracking through feasible states.
    """
    minimum=max(0,6-c);r=len(ds)
    @lru_cache(None)
    def solve(state,history):
        rem=c-len(history);degrees0=tuple(x[0] for x in state);left=tuple(x[1] for x in state)
        if not rem:return not any(left) and graphical(tuple(5-m for m in history))
        if max(left,default=0)>rem or sum(left)<rem*minimum or packing(degrees0,left)>rem:return False
        active=[i for i,x in enumerate(left) if x]
        for size in range(minimum,min(3,len(active))+1):
            seen=set()
            for S in combinations(active,size):
                if any(size>degrees0[i]-1 for i in S):continue
                new=tuple(sorted((d,a-(i in S)) for i,(d,a) in enumerate(state)))
                if new in seen:continue
                seen.add(new)
                if solve(new,tuple(sorted(history+(size,)))):return True
        return False
    left=tuple(target);history=();witness=[]
    if not solve(tuple(sorted(zip(ds,left))),history):return None,solve.cache_info().currsize
    masks=masks_for(ds,c)
    while len(history)<c:
        for m in masks:
            nxt=tuple(a-((m>>i)&1) for i,a in enumerate(left))
            if min(nxt,default=0)<0:continue
            new=tuple(sorted(history+(m.bit_count(),)))
            if solve(tuple(sorted(zip(ds,nxt))),new):
                witness.append(m);left=nxt;history=new;break
        else:raise RuntimeError('incidence reconstruction')
    check(not any(left),'unfulfilled incidence demand')
    return tuple(witness),solve.cache_info().currsize


def realization_run():
    rows=[]
    for n in range(9,15):
        row=dict(n=n,components=0,packing_excluded=0,dp_excluded=0,feasible=0,states=0,independent=0,profiles=0,profiles_feasible=0,witnesses=0)
        for ds,c,caps in profiles(5,n):
            row['profiles']+=1;found=False;r=len(ds)
            for low,s in low_catalog(ds,n):
                row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
                if not bounds(5,ds,c,h):row['packing_excluded']+=1;continue
                m,states=realize_incidence(ds,c,target);row['states']+=states
                if n<=10:
                    brute=any(degree_count(tuple(sorted(5-x.bit_count() for x in z)))>0 for z in incidence(ds,c,target))
                    check(brute==(m is not None),'independent feasibility enumeration');row['independent']+=1
                if m is None:row['dp_excluded']+=1;continue
                row['feasible']+=1;found=True
                check(tuple(sum((x>>i)&1 for x in m) for i in range(r))==target,'incidence witness row sums')
                cap=tuple(5-x.bit_count() for x in m)
                E=next(degree_graphs(cap),None);check(E is not None,'graphical residual no witness')
                e=tuple(sorted(low+tuple((i,r+j) for j,x in enumerate(m) for i in range(r) if x>>i&1)+tuple((u+r,v+r) for u,v in E)))
                d=degrees(n,e);check(d==list(ds)+[5]*c and val(n,e,d,5),'realization witness invalid')
                row['witnesses']+=1
            row['profiles_feasible']+=found
        rows.append(row);print('[QUINTIC REALIZATION]',row,flush=True)
    return rows


def quintic_catalog_run():
    # Exact low-component catalog across the full conjecture range; only
    # incidence-budget exclusions here, not a full coloring enumeration.
    rows=[]
    for n in range(9,15):
        row=dict(n=n,profiles=0,components=0,packing_excluded=0,profiles_excluded=0,remaining=0,oracle_graphs=0,oracle_profiles=0)
        for ds,c,caps in profiles(5,n):
            row['profiles']+=1;catalog=list(low_catalog(ds,n));ok=0
            if len(ds)<=6:
                expected,ct=oracle_catalog(ds,n);check({s for _,s in catalog}==expected,'full low catalog oracle');row['oracle_profiles']+=1;row['oracle_graphs']+=ct
            for e,s in catalog:
                check(valid_low(ds,n,e) and signature(ds,e)==s,'low component certificate')
                row['components']+=1;h=degrees(len(ds),e)
                if bounds(5,ds,c,h):ok+=1
                else:row['packing_excluded']+=1
            row['remaining']+=ok;row['profiles_excluded']+=not ok
        rows.append(row);print('[QUINTIC CATALOG]',row,flush=True)
    return rows


def oracle_run():
    # Independently enumerate every partition of a small token multiset.
    @lru_cache(None)
    def opt(tokens):
        if not tokens:return 0
        return 1+min(opt(tuple(x for i,x in enumerate(tokens[1:]) if i not in S))
                     for j in range(min(tokens[0]-1,len(tokens)-1)+1)
                     for S in map(set,combinations(range(len(tokens)-1),j)))
    counts=dict(token_profiles=0,critical_graphs=0,critical_incidences=0)
    for r in range(9):
        for t in combinations_with_replacement(range(1,7),r):
            check(packing(tuple(x+1 for x in t),(1,)*r)==opt(t),'integer packing optimum');counts['token_profiles']+=1
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    def inspect(n,e,k):
        d=degrees(n,e);L=[i for i,x in enumerate(d) if 0<x<k];P=[i for i,x in enumerate(d) if x==k];ds=tuple(d[i] for i in L)
        h=tuple(sum(v in f and all(w in L for w in f) for f in e) for v in L)
        check(bounds(k,ds,len(P),h),'critical packing bound')
        for p in P:
            neighbors=[v for v in L if tuple(sorted((p,v))) in e]
            check(max(0,k-len(P)+1)<=len(neighbors)<=min((d[v]-1 for v in neighbors),default=k),'actual major column')
            counts['critical_incidences']+=len(neighbors)
        counts['critical_graphs']+=1
    for n in range(2,8):
        pairs=list(combinations(range(n),2))
        for mask in data[str(n)]:
            e=tuple(f for i,f in enumerate(pairs) if mask>>i&1);k=max(degrees(n,e))
            if k>=2 and checked_coloring(n,e,k) is None and all(checked_coloring(n,e[:i]+e[i+1:],k) is not None for i in range(len(e))):inspect(n,e,k)
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for p in row['patterns']:inspect(row['n'],make_core(row['n'],tuple(map(tuple,p['direct']))),3)
    return counts


def run():
    return dict(small=complete_small(),catalog=quintic_catalog_run(),realization=realization_run(),general=general_run(),oracle=oracle_run())

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
