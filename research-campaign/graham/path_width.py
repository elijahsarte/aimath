"""OpenAI Codex. Exact local alternatives for mixed gateway and exit widths."""
from itertools import combinations,product

def paths(m):
    return [(i,j) for i in range(3) for j in range(3) if m>>(3*i+j)&1]

def audit():
    rows=[paths(m) for m in range(512)]
    rows=[r for r in rows if len({a for a,b in r})==len({b for a,b in r})==3]
    pairs=0
    for r in rows:
        for s in rows:
            assert any(i!=u and j!=v for i,j in r for u,v in s)
            pairs+=1
    reduced=0
    for r in rows:
        if not any(len({a for a,b in r if b==j})>1 for j in range(3)):
            assert len(r)==3 and len({a for a,b in r})==3
            reduced+=1
    return len(rows),pairs,reduced

def budgets():
    checked=0
    for h in (3,4,5):
        for b in range(h):
            holes=h-1-b
            for j in range(b+1):
                far=h+1-j
                assert far>holes
                if h==4 and b==2:
                    assert far-1>b-j
                if h==4 and b==3:
                    assert far>b-j
                if h==5 and b in (2,3,4):
                    slots=2*(b-j)
                    if b==2:
                        assert far-1>slots
                    if b==3:
                        assert far>=slots and (far>slots or j==0)
                    if b==4:
                        assert 2*far>slots
                checked+=1
    return checked

def example():
    # Cartesian labels for two cliques and two tips. Cross graph has
    # matching number two, while both shores have arbitrary size.
    for m,n in product(range(2,13),repeat=2):
        if m+n<6:
            continue
        E={(a,b) for a in range(m) for b in range(n) if (a==0)!=(b==0)}
        assert len({a for a,b in E})==m and len({b for a,b in E})==n
        assert not any(len({a for a,b in S})==len({b for a,b in S})==3
                       for S in combinations(E,3))
        assert all((a,b) in E or any((a,y) in E and (x,b) in E
                   for x,y in product(range(m),range(n))) for a,b in product(range(m),range(n)))

if __name__=='__main__':
    example()
    print(audit(),budgets())
