"""Exclude six unordered pairs of absolute inner product >=9."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from large_graph import RECORD, book, forest

def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
               for j,x in enumerate(a[0]))

def clique():
    count = 0
    cap = 0
    for e in product((-13,-9,11,15),repeat=6):
        count += 1
        a = [[23]*4 for _ in range(4)]
        for (i,j),x in zip(combinations(range(4),2),e):
            a[i][j] = a[j][i] = x
        if any(69+2*sum(a[i][j] for i,j in combinations(t,2)) <= 0
               for t in combinations(range(4),3)):
            continue
        norm = 92+2*sum(e)
        if norm <= 0:
            continue
        loss = min(F(9,23), F(16,norm))
        cap = max(cap,det(a)*(23-loss)**19)
    assert count == 4096
    return cap

def topology():
    tally = [0,0,0,0]
    for edges in combinations(combinations(range(5),2),6):
        adj = [set() for _ in range(5)]
        for i,j in edges:
            adj[i].add(j)
            adj[j].add(i)
        if any(len(adj[i]&adj[j])>=2 for i,j in edges):
            tally[0] += 1
        elif any(len(adj[i]&adj[j])>=3 for i,j in combinations(range(5),2)):
            tally[1] += 1
        elif any(set(a) & set(b) == {v}
                       and all(j in adj[i] for t in (a,b) for i,j in combinations(t,2))
                       for v in range(5) for a in combinations(range(5),3)
                       for b in combinations(range(5),3)):
            tally[2] += 1
        else:
            from itertools import permutations
            assert any(b in adj[a] and c in adj[b] and a in adj[c]
                       and d in adj[a] and e in adj[d] and b in adj[e]
                       and a not in adj[e]
                       for a,b,c,d,e in permutations(range(5)))
            tally[3] += 1
    assert sum(tally)==210
    print('diamond, K23, bowtie, house',tally)

if __name__ == '__main__':
    topology()
    triangle = max((529-h*h)*(23-F(162,23+h)) for h in (11,13,15))
    caps = {
        'clique':clique(),
        'house':triangle*23**20*(1-F(81,529))*(1-F(162,23*30))*F(160,161)**18,
        'bowtie or disjoint triangles':triangle**2 * 23**17 * F(160,161)**17,
        'K23':max(book(h,9,3,4,18) for h in range(1,16,2)),
        'long cycle':forest(9,4)*(1-F(162,23*30))*F(160,161)**16,
    }
    for name,value in caps.items():
        assert 0 < value < RECORD**2
        print(name,isqrt(value.numerator//value.denominator)//2**22)
