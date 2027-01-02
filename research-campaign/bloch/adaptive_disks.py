"""OpenAI Codex. Select a translated radius independently on each side."""
from edge_credit import Q
from metric_price import AG, tests
from integrated_tail import tail, geometry
from kink_reprice import W
from side_kinks import projected
from side_disks import half,trace_cap


def adaptive(weights,p,q,w,u,l):
    cap=max(trace_cap(weights,p),trace_cap(weights,q))
    best=[Q(0),Q(0)]
    for j in (80,107,124,134,144):
        r,delta,A=geometry(j)
        bounds=[tail(v,j) for v,a in ((w,p),(u,q)) if any(a)]
        if not bounds or None in bounds:continue
        err=max(bounds)*(cap-1)
        for k,sign in enumerate((-1,1)):
            left=half(weights,p,w,l,sign,r,delta)
            right=half(weights,q,u,l,sign,r,delta)
            best[k]=max(best[k],projected(r,left,right,err)/cap)
    return sum(best)


if __name__=='__main__':
    assert __debug__
    gain=Q('.000009876247806') # kink_reprice.py
    extra=tests(W,rescale=True,translated=adaptive)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra>Q('.000001308906178')
    assert gain+extra>Q('.000011185153984')
    assert AG/(1+gain+extra)<Q('.471856375667')
