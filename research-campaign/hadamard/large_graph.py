"""Determinant ceilings and forbidden subgraphs at absolute thresholds 9,11."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pair import RECORD

def forest(g,r):
    return 23**23 * (1-F(g*g,529))**r

def book(h,g,t,r,outside):
    # t extra rows adjacent to the two distinguished rows.
    # Remaining forest edges each add one child to a component.
    return (529-h*h)*(23-F(2*g*g,23+h))**t*(23-F(81,23))**(r-1-t)*23**(22-r)*(1-F(1,161))**outside

def caps():
    yield "11 rank 4",forest(11,4)
    yield "9 rank 6",forest(9,6)
    for h in (11,13,15):
        yield f"11 diamond {h}",book(h,11,2,3,0)
        yield f"9 triangle rank 5 {h}",book(h,9,1,5,14)
        yield f"9 diamond rank 4 {h}",book(h,9,2,4,17)
    yield "9 diamond spine 9",book(9,10,2,4,17)
    for h in range(1,16,2):
        yield f"9 square rank 5 diagonal {h}",book(h,9,2,5,15)

def edge_limit(n,kind):
    # Exhaust forbidden subgraph masks on n nonisolated or padded vertices.
    pairs = list(combinations(range(n),2))
    def allowed(edges):
        adj = [set() for _ in range(n)]
        for i,j in edges:
            adj[i].add(j)
            adj[j].add(i)
        if kind == 'diamond':
            return all(len(adj[i]&adj[j])<2 for i,j in edges)
        assert kind == 'cycles'
        return (all(not (adj[i]&adj[j]) for i,j in edges)
                and all(len(adj[i]&adj[j])<2 for i,j in pairs))
    for m in range(len(pairs),-1,-1):
        if any(allowed(e) for e in combinations(pairs,m)):
            return m
    raise AssertionError

if __name__ == '__main__':
    values = dict(caps())
    assert len(values)==20
    assert all(0 < c < RECORD**2 for c in values.values())
    for name,cap in values.items():
        print(name,isqrt(cap.numerator//cap.denominator)//(2**22))
    for kind,rank,goal in [('diamond',3,4),('diamond',4,6),('cycles',5,6)]:
        best = [0]
        for r in range(1,rank+1):
            best.append(max([edge_limit(r+1,kind)] +
                            [best[j]+best[r-j] for j in range(1,r)]))
        print(kind,best)
        assert best[-1] == goal
