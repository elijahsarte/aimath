"""OpenAI Codex. Bound the tensor norm on each test support separately."""
from direct_correction import (Q, labels, product, tensor, alpha, N, edges, radial,
                               key, credit, select, AG, signed_direct)
from functools import lru_cache


@lru_cache(None)
def trace_cap(weights, pattern):
    # Cover both zero and active choices for every shear.
    hi = max(sum(tensor(weights, p)[:2]).hi()
             for p in product(*({k, 0} for k in pattern)))
    left, right = 1000000, 1025000
    while right-left > 1:
        mid = (left+right)//2
        c = Q(mid,10**6)
        if hi <= c+1/c:
            right = mid
        else:
            left = mid
    c = Q(right,10**6)
    assert hi <= c+1/c and 1 < c <= Q('1.025')
    return c


def local(weights):
    weights = tuple(weights)
    records = {}
    lab = labels(records)
    patterns = {k:tuple(next(iter(t),0) for t in pat) for k,pat in lab.items()}
    assert all(len(t)<=1 for a in lab.values() for t in a)
    caps = {k:trace_cap(weights, pat) for k,pat in patterns.items()}
    r = Q('.79')
    cap = r*(alpha.hi()+r**3)/(1+alpha.hi()*r**3)
    rho = Q('.433')
    assert cap < Q('.65') and rho**2+Q(1,4) < Q('.662')**2 and rho*rho < Q(3,16)
    mx = 1/((1-r**2)*(Q('.65')-cap)*(1-cap))
    tail = mx*(Q('.662')/r)**N/(1-Q('.662')/r)
    center = {k:credit(weights,v,16)/caps[k] for k,v in records.items()}
    pairs = {}
    for p,q,w,u,l in edges():
        raw = radial(weights,p,q,w,u,l,tail)*Q('1.025')
        for j in range(3):
            for sign in (-1,1):
                def image(v):
                    return key(tuple((j+sign*t)%3 for t in v))[0]
                i,h = image(w),image(u)
                pair = tuple(sorted((i,h)))
                c = max(caps.get(i,1),caps.get(h,1),
                        trace_cap(weights,p),trace_cap(weights,q))
                pairs[pair] = max(pairs.get(pair,0),raw/c)
    return select(center,pairs)


if __name__=='__main__':
    assert __debug__
    from reverse_shear import W
    gain = Q('.00000994089320')  # reverse_shear.py prerequisite
    extra = local(W)
    print(W, float(extra), float(gain+extra), float(AG/(1+gain+extra)), flush=True)
    assert extra>Q('.00000081526400')
    assert gain+extra>Q('.00001075615720')
    assert AG/(1+gain+extra)<Q('.471856578090')
