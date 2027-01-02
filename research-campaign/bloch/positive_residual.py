"""OpenAI Codex. Remove certified derivative prefix from positive log mass."""
from math import isqrt
from edge_credit import Q, alpha, P, D, exact, N, lru_cache, key
from strip_certs import C
from positive_chart import majorant

vertex=Q('.605000334')
assert 0<vertex<1 and 1-C.lo()*vertex+vertex**2<0

@lru_cache(None)
def remainder(j):
    a=Q(j,100)
    assert vertex<a<1
    # log((1-a b)/(1-b/a)) = -log(1-u)
    u=(1-a*a)*vertex/(a*(1-a*vertex))
    assert 0<u<1
    total=(sum(u**m/m for m in range(1,49))+u**49/(49*(1-u)))/(1-a*a)
    # Evaluate alpha / ((P+aD)(D+aP)) using the supplied balls.
    t=exact(a)
    x=[p+t*d for p,d in zip(P,D)]
    y=[d+t*p for p,d in zip(P,D)]
    v=[sum(x[k]*y[i-k] for k in range(i+1)) for i in range(N)]
    inv=v[0].inv()
    series=[alpha*inv]
    for i in range(1,N):
        series.append(-sum(series[k]*v[i-k] for k in range(i))*inv)
    lower=sum(max(Q(0),(v*((-1)**i)).lo())/(i+1) for i,v in enumerate(series))
    assert 0<lower<total
    den=10**12
    return Q(1+int((total-lower)*den),den)

@lru_cache(None)
def residual(word):
    z=key(word)[1][0]
    z2=(z*z.cc()).lo()
    j=isqrt(int(10**4*z2))
    assert 0<j<100 and Q(j*j,10**4)<=z2<=1
    return (1-z2)*remainder(j)

if __name__=='__main__':
    assert __debug__
    from edge_credit import edges
    ratios=[]
    for p,q,w,u,l in edges():
        for word,active in ((w,p),(u,q)):
            if not any(active):continue
            v=residual(word)
            assert 0<=v<majorant(word)
            ratios.append(v/majorant(word))
    assert len(ratios)==119 and max(ratios)<Q(".115")
    print(len(ratios),float(min(ratios)),float(max(ratios)))
