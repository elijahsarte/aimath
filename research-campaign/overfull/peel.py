"""OpenAI Codex. Match the surplus private omissions before core coloring."""
from itertools import combinations, product, permutations
from collections import Counter


def pair_cases():
    counts = Counter()
    # Two removed tips numbered 0,1 and six others of a common type.
    # Missing neighbors outside the pair have arbitrary overlap.
    for adjacent in [False,True]:
        for a,b in product(list(combinations(range(2,8),1+adjacent)),repeat=2):
            a,b = set(a),set(b)
            marked = a|b
            own = a-b,b-a
            assert len(own[0])==len(own[1])
            peel = len(own[0])==2
            for avoid in range(2,8):
                options = [(x,y) for x,y in product(*own) if avoid not in (x,y)] if peel else [(None,None)]
                assert options
                for x,y in options:
                    # x is missing to 0 and matched to 1, y vice versa.
                    edges = [(int(i not in a)-int(i==y),int(i not in b)-int(i==x))
                             for i in range(2,8)]
                    assert all(min(e)>=0 for e in edges)
                    assert sum(u>v for u,v in edges)==sum(u<v for u,v in edges)<=1
                    assert sum(u==v==0 for u,v in edges)<=2
                    assert all(u+v==2 for i,(u,v) in enumerate(edges,2) if i not in marked)
                    counts['peeled' if peel else 'direct'] += 1
    return counts


def check():
    counts = pair_cases()
    for n in range(13,151):
        for d in range((n-13)//2+1):
            for h in [0,1]:
                e = 2*d+h
                assert n-h-e>=11
                assert n-2-e-4>=5
                assert n-2>e+1
                m = n-4-(n%2)
                assert m%2==0 and 2*(m-1)-e-4>=m
                if n%2==0:
                    assert n-2-(n//2+d)>=1
                counts['sizes'] += 1
                for t in range(1,e+3):
                    # Enforce that the two current vertices and earlier
                    # high vertices jointly fit in the excess.
                    rest = e-max(0,t-2)
                    for s in range(1,rest+3):
                        done = rest-max(0,s-2)+4
                        assert n-3-s+1-done>=t+2
                        counts['windows'] += 1
    for l in range(1,151):
        for t in range(1,151):
            assert t+2+max(0,l-3)>l-1+t-1
        assert 4+max(0,l-3)>l
        assert 3+max(0,l-3)>l-1
        assert 3+max(0,l-2)>l
        counts['fan lengths'] += 1
    # Four remaining degree-two deficient tips are a clique. The
    # matching can remove one neighbor, and the temporary edge excludes one.
    for lost,temp in product(range(4),repeat=2):
        assert set(range(1,4))-{lost,temp}
        counts['last edge'] += 1
    # Two triangles with a missing 3-by-3 cut. Remove one matching
    # from that cut to recover all possible original missing pairs.
    for right in combinations(range(1,6),3):
        left = sorted(set(range(6))-set(right))
        for order in permutations(right):
            lost = set(zip(left,order))
            closed = [{i} for i in range(6)]
            for i,j in product(left,right):
                if (i,j) not in lost:
                    closed[i].add(j)
                    closed[j].add(i)
            assert all(len(x)==3 for x in closed)
            for group in combinations(range(6),4):
                assert any(closed[a] & closed[b] for a,b in combinations(group,2))
                counts['six vertices'] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(check())
