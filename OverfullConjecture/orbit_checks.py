"""Independent exact orbit coverage and witness checks; standard library only.
The atlas is a candidate list, not trusted for completeness or uniqueness.
"""
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json
from overfull_checks import edge_coloring, verify_coloring
ROOT=Path(__file__).resolve().parent

def canonical_orbit(n, edges):
    deg=[0]*n
    for a,b in edges:
        deg[a]+=1; deg[b]+=1
    # Any isomorphism preserves degree. Map vertices to degree-sorted positions,
    # considering every permutation within each degree block.
    groups=[[i for i in range(n) if deg[i]==d] for d in sorted(set(deg))]
    bits={(a,b):1<<i for i,(a,b) in enumerate(combinations(range(n),2))}
    bits.update({(b,a):v for (a,b),v in list(bits.items())})
    best=None; aut=0
    for blocks in product(*(permutations(g) for g in groups)):
        inverse=[0]*n
        for new,old in enumerate(i for block in blocks for i in block):
            inverse[old]=new
        mask=sum(bits[inverse[a],inverse[b]] for a,b in edges)
        if best is None or mask<best:
            best=mask; aut=1
        elif mask==best:
            aut+=1
    if not aut or factorial(n)%aut:
        raise RuntimeError('Invalid orbit stabilizer')
    return best,factorial(n)//aut,max(deg,default=0)

def run():
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    if set(data)!=set(map(str,range(8))):
        raise RuntimeError('Incorrect order coverage')
    rows=[]
    for n in range(8):
        pairs=list(combinations(range(n),2)); seen=set()
        row=dict(n=n,representatives=0,labeled_graphs=0,eligible_representatives=0,
                 eligible_labeled=0,colorable_labeled=0,overfull_labeled=0,counterexamples=0)
        for mask in data[str(n)]:
            if type(mask) is not int or not 0<=mask<1<<len(pairs):
                raise RuntimeError('Invalid graph mask')
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            canon,weight,d=canonical_orbit(n,edges)
            if canon in seen: raise RuntimeError('Duplicate isomorphism class')
            seen.add(canon); row['representatives']+=1; row['labeled_graphs']+=weight
            if 3*d<=n: continue
            row['eligible_representatives']+=1; row['eligible_labeled']+=weight
            # Check ALL subsets, including even ones, independently of R01's odd-set optimization.
            witness=next((S for r in range(n+1) for S0 in combinations(range(n),r)
                          for S in [set(S0)] if sum(a in S and b in S for a,b in edges)>d*(r//2)),None)
            c=edge_coloring(n,edges,d)
            if c is not None and not verify_coloring(n,edges,d,c):
                raise RuntimeError('Invalid coloring')
            if (c is None)==(witness is None):
                raise RuntimeError(f'Conjecture violation or inconsistent checker: n={n}, mask={mask}')
            row['colorable_labeled' if c is not None else 'overfull_labeled']+=weight
        if row['labeled_graphs']!=1<<len(pairs):
            raise RuntimeError('Orbit sizes do not cover every labeled graph')
        if row['eligible_labeled']!=row['colorable_labeled']+row['overfull_labeled']:
            raise RuntimeError('Missing eligible witnesses')
        rows.append(row); print(json.dumps(row),flush=True)
    return rows

if __name__=='__main__': run()
