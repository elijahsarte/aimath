"""OpenAI Codex. A contour-free bound from positivity of the inverse series."""
from math import isqrt
from edge_credit import Q, key, N, lru_cache, rho
from strip_certs import C
from integrated_tail import geometry

vertex = Q('.607')
assert 0<vertex<1 and 1-C.lo()*vertex+vertex**2<0

@lru_cache(None)
def majorant(word):
    z=key(word)[1][0]
    z2=(z*z.cc()).lo()
    a=Q(isqrt(int(z2*10**12)),10**6)
    assert a*a<=z2 and vertex<a<=1
    return (1-a*a)*vertex/(a-vertex)

def uniform(word,A):
    assert 0<A and (N+2)*A<=N+1
    return majorant(word)*(N+1)*A**N

def midpoint(word):
    A=Q('.662')
    assert Q('.25')+rho*rho<=A*A
    return uniform(word,A)

@lru_cache(None)
def translated(word,j):
    r,d,A=geometry(j)
    lam=N/(2*A*A)
    return uniform(word,A)*min(Q(1),1/(3*d*lam**2*r*r))

if __name__=='__main__':
    assert __debug__
    from edge_credit import edges
    from integrated_tail import tail
    from spectral_modes import tail as middle
    count=0
    improved=0
    worst=Q(0)
    for p,q,w,u,l in edges():
        for word,active in ((w,p),(u,q)):
            if not any(active):continue
            assert midpoint(word) < middle(word)
            for j in (80,107,124,134,144):
                new=translated(word,j)
                old=tail(word,j)
                assert old is None or new < old
                count+=1
                improved+=int(old is None)
                worst=max(worst,new)
    assert (count,improved)==(595,9) and worst<Q('.000004008')
    print(count,improved,float(worst))
