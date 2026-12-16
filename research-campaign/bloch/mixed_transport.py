"""OpenAI Codex. Compare the dual perturbation using full mixed-face moments."""
from transport import Q,W,candidate,scale,root,M
from edge_credit import one,ii,exact,tensor as raw_tensor
from functools import lru_cache
from direct_price import moments
from local_price import U,L
from log_cap import cap


cached=lru_cache(None)(raw_tensor)

def tensor(weights,p):
    return cached(tuple(weights),p)

def residual(p,new,m):
    x,y,b=tensor(W,p)
    u,v,c=tensor(new,p)
    a=u-one-exact(m)*(x-one)
    d=v-one-exact(m)*(y-one)
    e=c-exact(m)*b
    return (a*a*y-a*e*b*2+e*e*x,
            e*e*y-d*e*b*2+d*d*x,
            a*e*y+e*d*x-(a*d+e*e)*b)


def dominates(p,new,g):
    x,y,b=tensor(W,p)
    u,v,c=tensor(new,p)
    a=x*exact(g)-u
    d=y*exact(g)-v
    e=b*exact(g)-c
    return a.lo()>0 and d.lo()>0 and (a*d-e*e).lo()>0


def metric(patterns,new):
    hi=Q(2)
    for p in patterns:
        assert dominates(p,new,hi)
    lo=Q(1)
    for _ in range(24):
        mid=(lo+hi)/2
        if all(dominates(p,new,mid) for p in patterns):hi=mid
        else:lo=mid
    return hi


def signed_max(a,l,u):
    return max(v*w for v in (a.lo(),a.hi()) for w in (l,u))


def perturb(rows,new,m,strip_moments=None):
    total=Q(0)
    for i in range(1,8):
        a,d,e=residual((i,0,0),new,m)
        mass=Q(M[i],10**9)
        value=(a+d).hi()*mass/2
        if strip_moments is None:
            imaginary = Q(L[i], 10**9), mass
            real = Q(U[i], 10**9), mass
        else:
            imaginary, real = strip_moments[i-1]
        value += signed_max((a-d)/2, *real)
        value += signed_max(e, *imaginary)
        total+=6*value
    mixed=Q(0)
    for p,mass,G in rows:
        a,d,e=residual(p,new,m)
        for j in range(3):
            x,y,b=residual(tuple(p[i] if i==j else 0 for i in range(3)),new,m)
            a,d,e=a-x,d-y,e-b
        mixed+=((a+d)*mass+(a-d-ii*e*2)*G).hi()/2
    assert total+mixed>=0
    return total+mixed


def enhanced_gain(weights, strip_moments):
    """Improve the signed direct gain with the tighter strip intervals."""
    from direct_price import signed_direct
    from strip_family import strip
    from local_price import paths, R
    gain = signed_direct(weights)
    for i, (imaginary, real) in enumerate(strip_moments, 1):
        a = Q(weights[i], 10**6)
        width = 1-R*a*a
        anisotropy = ((1-a*a)/width-width)/2
        assert width > 0 and anisotropy >= 0
        before = Q(L[i], 10**9)
        after = imaginary[0]
        if a < 0:
            _, before = strip(list(map(int, paths[i-1])))
            after = imaginary[1]
        gain += 6*(a/width*(after-before)+anisotropy*(real[0]-Q(U[i], 10**9)))
    return gain

if __name__ == '__main__':
    from precision_direct import precise_intervals
    from local_price import paths
    assert __debug__
    pats, rows = moments()
    strip_moments = [precise_intervals(path) for path in paths]
    g = metric(pats, candidate)
    D = perturb(rows, candidate, scale, strip_moments)
    E = Q('.000001601083569')  # mask_table.md
    diff = scale*root(E, False)-root(D, True)
    assert diff > 0
    price = diff**2/g
    direct = enhanced_gain(candidate, strip_moments)
    assert g < Q('1.000459791')
    assert price > Q('.000001722887335')
    assert direct+price > Q('.000011490168875')
    assert cap(direct+price) < Q('.471856231714')
    print(float(g), float(root(D, True)), float(price), float(direct+price),
          float(cap(direct+price)), flush=True)
