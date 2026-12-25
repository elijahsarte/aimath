"""Explicit cyclic colorings for dense graph subclasses, exact and read-only."""
from itertools import combinations
from critical_checks import check, degrees, ROOT
from overfull_checks import verify_coloring, overfull_witness
import json


def near_matching(n, absent):
    # Find a matching of floor(n/2) edges in the complement, or None.
    def search(vertices, skip):
        if not vertices: return []
        a,*rest=vertices
        for b in rest:
            if (min(a,b),max(a,b)) in absent:
                m=search([x for x in rest if x!=b],skip)
                if m is not None: return [(a,b)]+m
        if skip: return search(rest,False)
        return None
    return search(list(range(n)),bool(n%2))


def cyclic_factorization(n):
    # n even: infinity plus residues modulo n-1. n odd: residues modulo n.
    mod=n-1 if n%2==0 else n
    inv=(mod+1)//2
    p=list(combinations(range(n),2))
    c={e:(e[0] if n%2==0 and e[1]==n-1 else ((e[0]+e[1])*inv)%mod) for e in p}
    check(verify_coloring(n,p,mod,tuple(c[e] for e in p)),'Cyclic coloring invalid')
    for a in range(mod):
        cls=[e for e in p if c[e]==a]
        check(len(cls)==n//2 and len({v for e in cls for v in e})==2*len(cls),'Invalid matching class')
    return c


def remove_class_coloring(n, edges, absent_matching):
    colors=cyclic_factorization(n); zero=sorted(e for e,c in colors.items() if c==0)
    check(len(zero)==len(absent_matching)==n//2,'Incorrect matching size')
    f={}
    for (a,b),(x,y) in zip(absent_matching,zero,strict=True): f[a]=x; f[b]=y
    rem=set(range(n))-set(f); unused=set(range(n))-set(f.values())
    check(len(rem)==len(unused)==n%2,'Matching map is not bijective')
    f.update(zip(sorted(rem),sorted(unused),strict=True))
    result=tuple(colors[tuple(sorted((f[a],f[b])))]-1 for a,b in edges)
    k=(n-1 if n%2==0 else n)-1
    check(verify_coloring(n,edges,k,result),'Restricted factorization invalid')
    return result


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    row=dict(cyclic_orders=0,cyclic_classes=0,even_universal=0,odd_universal_complement_matching=0,even_delta_minus_two_complement_matching=0,odd_universal_overfull=0,odd_universal_unresolved_by_this_route=0)
    for n in range(2,41):
        c=cyclic_factorization(n); row['cyclic_orders']+=1; row['cyclic_classes']+=n if n%2 else n-1
        # Test removal of one class, with arbitrary relabeling of its pairs.
        p=list(combinations(range(n),2)); m=[(i,i+1) for i in range(0,n-1,2)]
        remove_class_coloring(n,[e for e in p if e not in m],m)
    for n in range(2,9):
        p=list(combinations(range(n),2)); c=cyclic_factorization(n)
        for mask in atlas[str(n)]:
            e=[x for i,x in enumerate(p) if mask>>i&1]; k=max(degrees(n,e),default=0)
            if n%2==0 and k==n-1:
                check(verify_coloring(n,e,k,tuple(c[x] for x in e)),'Even universal restriction failed')
                row['even_universal']+=1
            elif (n%2 and k==n-1) or (not n%2 and n>=4 and k==n-2):
                m=near_matching(n,set(p)-set(e))
                if m is not None:
                    remove_class_coloring(n,e,m)
                    row['odd_universal_complement_matching' if n%2 else 'even_delta_minus_two_complement_matching']+=1
                elif n%2:
                    if len(e)>k*(n//2):
                        check(overfull_witness(n,e,k)==(1<<n)-1,'Universal odd witness not full')
                        row['odd_universal_overfull']+=1
                    else: row['odd_universal_unresolved_by_this_route']+=1
    print('[DENSE] '+json.dumps(row),flush=True)
    return row

if __name__=='__main__': run()
