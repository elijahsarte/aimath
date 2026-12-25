"""R22 independent exact controls for the new Lean consolidation, no writes."""
from itertools import combinations, permutations, product


def require(ok, label):
    if not ok:
        raise RuntimeError('R22 '+label)


def run():
    stats = dict(small_graphs=0, eligible=0, colorings=0, overfull=0,
                 vertex_permutations=0, incidence_checks=0, induced_counts=0,
                 multigraph_formulas=0, block_arithmetic=0, quadratic_arithmetic=0,
                 contraction_arithmetic=0, balancing_arithmetic=0, mixed_cut_arithmetic=0)
    for n in range(4):
        pairs=list(combinations(range(n),2))
        subsets=[set(v for v in range(n) if mask>>v&1) for mask in range(1<<n)]
        for bits in range(1<<len(pairs)):
            es=[e for i,e in enumerate(pairs) if bits>>i&1]
            ds=[sum(v in e for e in es) for v in range(n)]
            k=max(ds,default=0)
            stats['small_graphs']+=1
            over=any(sum(set(e)<=S for e in es)>k*(len(S)//2) for S in subsets)
            if n<3*k:
                stats['eligible']+=1
                if over: stats['overfull']+=1
                else:
                    require(len(es)<=k,'small-order edge count')
                    col={e:i for i,e in enumerate(es)}
                    require(all(0<=c<k for c in col.values()) and len(set(col.values()))==len(es),'injective coloring')
                    stats['colorings']+=1
            for p in permutations(range(n)):
                image=[tuple(sorted((p[u],p[v]))) for u,v in es]
                require(len(set(image))==len(es),'edge injection')
                stats['vertex_permutations']+=1
                for e,f in zip(es,image):
                    for v in range(n):
                        require((v in e)==(p[v] in f),'incidence transport')
                        stats['incidence_checks']+=1
                for S in subsets:
                    T={p[v] for v in S}
                    require(sum(set(e)<=S for e in es)==sum(set(f)<=T for f in image),'induced transport')
                    stats['induced_counts']+=1
    for a,b,c,d,e,f in product(range(5),repeat=6):
        require(max(a,f)+max(b,e)+max(c,d)==max(a+b+c,a+d+e,b+d+f,c+e+f,a+b+d,a+c+e,b+c+f,d+e+f),'four-vertex formula')
        stats['multigraph_formulas']+=1
    for r in range(1,101):
        for b in range(1,r+1):
            require(r<=b*(r-b+1),'block bound')
            stats['block_arithmetic']+=1
    for r,s in product(range(101),repeat=2):
        require(4*r*s<=(r+s)**2,'quadratic bound')
        stats['quadratic_arithmetic']+=1
    for k,s,t in product(range(21),range(1,42,2),range(41)):
        require(k*((s+t)//2)==k*(s//2)+k*((t+1)//2),'contraction capacity')
        stats['contraction_arithmetic']+=1
    for a in range(2,101):
        for b in range(a-1):
            require((a-1)**2+(b+1)**2<a*a+b*b,'potential drop')
            stats['balancing_arithmetic']+=1
    for cut in range(101):
        for flow in range(-cut,cut+1):
            require(cut-flow>=0 and cut+flow>=0,'mixed cut')
            stats['mixed_cut_arithmetic']+=1
    return stats

if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True))
