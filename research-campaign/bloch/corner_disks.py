"""OpenAI Codex. Add terminal disks near each vertex using positive residuals."""
from math import isqrt
from edge_credit import Q, N
from side_disks import half,trace_cap
from side_kinks import projected
from side_metric import trial,W,AG,tests
from positive_residual import residual
from gap_disks import gaps

r=Q('.048')
d=Q('.769')
assert d-r==Q('.577')+Q('.144')
assert d+2*r<Q('.866') and Q('.866')**2<Q('.75')
assert (Q('.866')-d)*Q('.866')>r
assert Q('.75')>Q('.433')+r

def tail(word,r,d):
    s=Q('.25')+(d+r)**2
    A=Q(isqrt(int(s*10**12))+1,10**6)
    assert A*A>=s and (N+2)*A<=N+1
    lam=N/(2*A*A)
    return residual(word)*(N+1)*A**N*min(Q(1),1/(3*d*lam**2*r*r))

def center(word):
    return residual(word)*(N+1)*Q('.662')**N

def collar(weights,p,q,w,u,l,r,d):
    cap=max(trace_cap(weights,p),trace_cap(weights,q))
    total=Q(0)
    err=max(tail(v,r,d)*(trace_cap(weights,a)-1) if any(a) else Q(0)
            for v,a in ((w,p),(u,q)))
    for sign in (-1,1):
        left=half(weights,p,w,l,sign,r,d)
        right=half(weights,q,u,l,sign,r,d)
        total+=max(projected(r,left,right,err)/cap,
                   trial(weights,p,q,w,u,l,r,left,right,err))
    return total

def enlarged(weights,p,q,w,u,l):
    return (collar(weights,p,q,w,u,l,Q('.144'),Q('.577'))+
            collar(weights,p,q,w,u,l,r,d))

if __name__=='__main__':
    assert __debug__
    gain=Q('.000009876247806')
    extra=tests(W,rescale=True,translated=enlarged,midpoint=center,selector=gaps)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra>Q('.000001594628711')
    assert gain+extra>Q('.000011470876517')
    assert AG/(1+gain+extra)<Q('.471856240849')
