"""OpenAI Codex. First star or dedicated matching with k=n-3."""
from collections import Counter
from itertools import combinations, product


def check():
    out = Counter()
    for n in range(21,201):
        k = n-3
        for h in range(3,n+1):
            higher = min(h-3,n-h)
            if n%2==0:
                assert k-(n-3)//2>=2
            if 3*h<=n:
                m = n-4-n%2
                assert m%2==0 and 2*(m-1)-h-3>=m
                assert h+7<=n-3
                assert n-6-higher>=7
                out['disjoint'] += 1
            for adjacent in [False,True]:
                q = 2 if adjacent else 0
                z = 1 if adjacent else 2
                assert n-5-higher>=5
                for big in range(4,h+1):
                    # Two upper bounds on t+s+j with a third star.
                    cap = min(h+7+q-big,2*big+n-h+q)
                    assert cap<=n-z
                    out['first star'] += 1
                assert 6+q<=n-z
                out['low'] += 1
        for t in range(2,n):
            for z in (1,2):
                for l in [1,2,3,4,n]:
                    assert t-1+z+max(0,l-1-z)>l-1+t-2
                    out['fan'] += 1
    # Every pattern of degree-two omissions by B with two other low tips.
    # When no adjacent low pair exists, a third low tip is unmarked.
    for adjacent in (False,True):
        for a,b in product(combinations(range(2,9),1+adjacent), repeat=2):
            private = set(a)-set(b),set(b)-set(a)
            assert len(private[0])==len(private[1])
            marked = set(a)|set(b)
            if len(private[0])<=1:
                assert len(marked)<=3
                if not adjacent:
                    assert len(set(a)&set(b))<=1
                out['close'] += 1
                continue
            assert len(marked)==4
            for avoid in range(2,9):
                i,j = (min(v-{avoid}) for v in private)
                assert i not in b and j not in a and i!=j
                assert len((set(a)|{j})-(set(b)|{i}))==1
                out['matched'] += 1
    return out


if __name__ == '__main__':
    assert __debug__
    print(check())
