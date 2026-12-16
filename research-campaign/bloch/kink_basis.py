"""OpenAI Codex. Resolve a polynomial flux profile on each interface."""
from spectral_modes import (Q, rho, basis, norm, half, exact, polynomial,
                            box, square, AG, tests, one, zero)
from functools import lru_cache


def atan_pair(d):
    lo = sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(50))
    return lo,lo+Q(1,101*d**101)


a,b = atan_pair(5)
c,d = atan_pair(239)
pi_lo,pi_hi = 16*a-4*d,16*b-4*c
assert 3 < pi_lo < pi_hi < 4
invpi = box(1/pi_hi, 1/pi_lo)


@lru_cache(None)
def moment(a,b):
    d = a-b
    assert d%2
    r = rho**(a+b+2)/(a+b+2)
    return invpi*exact((2 if d%4==3 else -2)*r/d)


@lru_cache(None)
def panel(e,depth):
    p = e+1
    vectors = []
    smooth = [k for k in basis if k[1]==e and (k[0]+e)%2==0]
    for i in range(depth):
        f = polynomial(p,i)[1]
        row = {}
        for m,u,j in smooth:
            q = polynomial(m,j)[0]
            def piece(r):
                return moment(p+r,m+r)+moment(p+m+r,r)*((-1)**e)
            row[m,u,j] = sum(piece(a+b)*exact(2*(m+1+a)*v*w*rho**(2-2*(a+b)))
                             for a,v in enumerate(q) for b,w in enumerate(f))
        vectors.append(row)
    gram = []
    for i in range(depth):
        row = []
        for j in range(depth):
            x = exact(norm(p,e,i)) if i==j else zero
            row.append(x-sum(vectors[i][k]*vectors[j][k]*exact(1/norm(*k))
                             for k in smooth))
        gram.append(row)
    shifts = []
    for i in range(depth):
        assert gram[i][i].lo()>0, (i, e, float(gram[i][i].lo()),float(gram[i][i].hi()))
        shifts.append((gram[i][i].hi(),[]))
        for j in range(i+1,depth):
            t = gram[j][i]*gram[i][i].inv()
            shifts[i][1].append((j,t))
            for k in range(i+1,depth):
                gram[j][k] = gram[j][k]-t*gram[i][k]
    return [{k:v*exact(1/norm(*k)) for k,v in row.items()} for row in vectors],shifts


def price(weights,p,q,w,u,l):
    left,err1 = half(weights,p,w,l)
    right,err2 = half(weights,q,u,l)
    allowance = max(err1,err2)
    total = Q(0)
    pairings = {}
    jump = {}
    for (m,e,j),b,c in zip(basis,left,right):
        err = allowance*(m+2)*rho**(m+3)*polynomial(m,j)[2]/2
        pair = b+c*((-1)**(m+e))
        value = box(pair.lo()-err,pair.hi()+err)
        pairings[m,e,j] = value
        if m==e+1:
            s = b+c
            jump[e,j] = box(s.lo()-err,s.hi()+err)
        total += square(value)/norm(m,e,j)
    for e in (0,1):
        vectors,shifts = panel(e,8)
        rhs = [jump[e,i]-sum(pairings[k]*v for k,v in row.items())
               for i,row in enumerate(vectors)]
        for i,(d,transform) in enumerate(shifts):
            total += square(rhs[i])/d
            for j,t in transform:
                rhs[j] = rhs[j]-t*rhs[i]
    return total


if __name__=='__main__':
    assert __debug__
    from projected_price import W
    gain = Q('.00000991384115')
    for e in (0,1):
        print([float(x/norm(e+1,e,j)) for j,(x,_) in enumerate(panel(e,8)[1])],flush=True)
    extra = tests(W, price)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra > Q('.000001083798662')
    assert gain+extra > Q('.000010997639812')
    assert AG/(1+gain+extra) < Q('.471856464146')
