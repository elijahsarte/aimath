"""OpenAI Codex. Exact replay of sparse-binomial valence thresholds."""
from fractions import Fraction as Q
from math import acos, cos
from cayley_valence import eval_poly, sturm, variation
from polynomial_winding import root_count


def chebyshev(n):
    out = [[Q(1)],[Q(0),Q(1)]]
    for _ in range(2,n+1):
        result = [Q(0)]+out[-1]
        for j,a in enumerate(out[-2]):
            result[j] -= a
        out.append(result)
    return out[:n+1]


def extremum(a, rank):
    derivative = [j*v for j,v in enumerate(a)][1:]
    seq = sturm(derivative)
    high_var = variation(seq,Q(2))
    lo,hi = Q(0),Q(2)
    assert variation(seq,lo)-high_var >= rank
    while not eval_poly(derivative,lo) or variation(seq,lo)-variation(seq,hi)>1:
        mid = (lo+hi)/2
        while not eval_poly(derivative,mid):
            mid = (lo+mid)/2
        if variation(seq,mid)-high_var >= rank:
            lo = mid
        else:
            hi = mid
    sign = eval_poly(derivative,lo)
    assert sign*eval_poly(derivative,hi)<0
    for _ in range(144):
        mid = (lo+hi)/2
        val = eval_poly(derivative,mid)
        if not val:
            lo = hi = mid
            break
        if val*sign>0:
            lo = mid
        else:
            hi = mid
    mid = (lo+hi)/2
    val = abs(eval_poly(a,mid))
    lip = sum(j*abs(v)*2**(j-1) for j,v in enumerate(a) if j)
    error = (hi-lo)*lip/2
    return mid,val-error,val+error


def check():
    profiles = intervals = near_threshold = 0
    for n in range(3,17):
        polys = chebyshev(n-1)
        a,b = polys[-1],polys[-2]
        a_seq,b_seq = sturm(a),sturm(b)
        for s in [Q(i,10) for i in range(1,20)]:
            if not eval_poly(a,s) or not eval_poly(b,s):
                continue
            vals = [eval_poly(f,s) for f in polys]
            h = list(reversed(vals[:-1]))
            prod = [Q(0)]*(n+1)
            for j,v in enumerate(h):
                for shift,factor in [(0,1),(1,-s),(2,1)]:
                    prod[j+shift] += factor*v
            assert prod == [vals[-2],-vals[-1]]+[0]*(n-2)+[1]
            k = variation(a_seq,s)-variation(a_seq,Q(2))
            l = variation(b_seq,s)-variation(b_seq,Q(2))
            assert l in (k-1,k)
            count = root_count([(v,0) for v in h])
            assert count == (n-k-1 if l<k else k)
            profiles += 1
        prev = Q(n)
        for p in range(2,n//2+1):
            s,lo,hi = extremum(a,p-1)
            assert 1<lo<=hi<prev and hi-lo<Q(1,10**24)
            prev = lo
            intervals += 1
            if n == 4:
                assert lo**2 <= Q(32,27) <= hi**2
            if n == 5:
                assert lo <= Q(5,4) <= hi
            if n <= 12:
                # Floating point only proposes a target. Winding checks it exactly.
                height = Q(round(100000*(1.02/float(lo))),100000)
                if eval_poly(a,s)<0:
                    height = -height
                assert abs(height)*lo>1
                theta = acos(float(s)/2)
                r = (1/(float(abs(height))*float(lo)))**(1/(n-1))
                w = r*cos(theta)-float(height)*r**n*cos(n*theta)
                vals = [(0,0),(1,0)]+[(0,0)]*(n-2)+[(-height,0)]
                assert root_count(vals,(Q(round(w*10**8),10**8),0))>p
                near_threshold += 1
    print(profiles,intervals,near_threshold)


if __name__ == '__main__':
    check()
