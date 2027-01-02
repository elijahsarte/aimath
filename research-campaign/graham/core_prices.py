"""OpenAI Codex. Check the meeting-site comparison on clique cores."""
from itertools import combinations
from math import comb


def threshold(t):
    # Largest core size with 3a-2t < t ceil((t+1)/2).
    return (t*(t//2+1)+2*t-1)//3


def complete(a,t):
    # All t-subsets serve as satellite neighborhoods, with no satellite edges.
    # By permutation symmetry only one satellite root and one core root matter.
    sites = set(range(a))
    initial = set(range(t))
    costs = tuple(1 if i in initial else 3 for i in sites)
    assert sum(costs) == 3*a-2*t
    assert sum(costs) < (t//2+1)*t
    assert a-1 < (t//2+1)*t
    far = 0
    total = 0
    for row in combinations(range(a),t):
        total += 1
        target = set(row)
        assert len(sites & target) >= t
        if 0 not in target:
            assert len(target & (sites-{0})) >= t
        common = len(initial & target)
        if not common:
            assert sum(1 for i in initial for j in target if i!=j)==t*t
            far += 1
    assert (total,far)==(comb(a,t),comb(a-t,t))
    return total,far


if __name__=='__main__':
    for t in range(6,1001):
        a = threshold(t)
        assert a>=2*t-1 and 3*a-2*t < t*(t//2+1) <= 3*(a+1)-2*t
    for t in range(6,10):
        a=threshold(t)
        print(t,a,*complete(a,t),flush=True)
