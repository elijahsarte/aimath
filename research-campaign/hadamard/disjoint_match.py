"""No two disjoint -5 edges can accompany a seven. Exact arithmetic."""
from fractions import Fraction as F
from disjoint_shift import data,trials,blocks,det,RECORD,ceiling
from disjoint_residual import census,EXPECTED

HIGH=(671000000*2**22)**2
CHECK={
    (-1,-1,-1,-1): (212777,671,0),
    (-1,-1,-1,3): (414,0,0),
    (-1,3,-1,3): (4099,10,0),
}


def smaller(A):
    d,_,tests=trials(A)
    D=det(A)
    cap=400*D*blocks(15)[0][0]
    for h,w,p in blocks(17):
        if h*D<=cap:
            break
        a,b=w.numerator,w.denominator
        s=max(a*u-b*v for u,v,r,cost in tests)
        cap=max(cap,h*d*max(0,1-F(s,b*400*d))**4)
    return cap


def verify():
    assert {x for x,(l,c,h) in EXPECTED.items() if h}==set(CHECK)
    assert 69*(529-69)**22<22**22*RECORD**2
    z=F(84,69)
    for key,A in data():
        if key not in CHECK:
            continue
        low=smaller(A)
        assert 400*low<RECORD**2<HIGH
        counts=census(A,HIGH)
        assert counts==CHECK[key]
        bound=(F(9,10)-z/40)*HIGH+(36+8*z-z*z/4)*low
        assert bound<RECORD**2
        print(key,counts,ceiling(400*low),ceiling(bound),flush=True)


if __name__=='__main__':
    verify()
