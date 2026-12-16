"""OpenAI Codex. Fit additional incircles in tiles occupied by edge trials."""
from math import comb, isqrt
from collections import Counter
from edge_credit import Q, key, edges, n, zero, N, exact, box, select, square, labels
from disk_credit import hessian, tensor, rt
from local_spectrum import trace_cap
from positive_chart import midpoint,vertex
from side_metric import AG, W, tests, side_metric

axes=[(2,0),(-1,1),(-1,-1)]

def geometry(touched):
    assert touched and touched<=set(range(3))
    if len(touched)==1:
        k=next(iter(touched))
        offset,r=-Q('.29'),Q('.355')
    elif len(touched)==2:
        k=next(iter(set(range(3))-touched))
        offset,r=Q('.2625'),Q('.2375')
    else:
        k,offset,r=0,Q(0),Q('.067')
    for j in range(3):
        dot=offset if j==k else -offset/2
        assert Q('.5')-dot>=r
        if j in touched:
            assert Q('.5')-dot>=r+Q('.144')
            assert Q('.25')-dot+offset**2>=(r+Q('.433'))**2
    return n[k]*exact(offset),abs(offset),r

def shifted(z,center,d,count=12,*,coeffs=None):
    h=hessian(z,N-1) if coeffs is None else coeffs
    assert len(h)==N-1
    powers=[exact(Q(1))]
    for _ in range(len(h)):
        powers.append(powers[-1]*center)
    a=Q(isqrt(int((z*z.cc()).lo()*10**12)),10**6)
    assert vertex<a<=1
    major=(1-a*a)*vertex/(a-vertex)
    result=[]
    i=len(h)
    for k in range(count):
        assert d*(i+3)<=i+1-k
        tail=major*(i+1)*(i+2)*comb(i,k)*d**(i-k)
        value=sum(h[j]*powers[j-k]*comb(j,k) for j in range(k,len(h)))
        result.append(value+box(-tail,tail))
    return result

def bonus(weights,tile,others,records):
    j,_,(z,s,o)=records[0]
    orient=1-2*o
    normal={tuple(orient*x for x in axes[(s+j+orient*i)%3]):i for i in range(3)}
    touched={normal[(u[0]-tile[0],u[1]-tile[1])] for u in others}
    assert len(touched)==len(others)
    center,d,r=geometry(touched)
    pattern=tuple(next((v for k,v,_ in records if i==k),0) for i in range(3))
    a,b=tensor(weights,pattern)
    h=shifted(z,center,d)
    c=-n[(s+j)%3]*(h[0].cc() if o else h[0])
    u=square(a*c-b*c.imag()*rt/3)*r**4/16
    v=square(a)+square(b)
    val=u+v*sum(max(Q(0),(h[k]*h[k].cc()).lo())*r**(2*k+4)/
                (16*(k+1)**2*(k+2)) for k in range(1,len(h)))
    return val/trace_cap(weights,pattern)

def gaps(center,pairs):
    chosen=set()
    base=select(center,pairs,chosen_out=chosen)
    records={}
    labels(records)
    assert set(center)==set(records)
    extra=Q(0)
    hist=Counter()
    for tile,rec in records.items():
        others={u for pair in chosen if tile in pair for u in pair if u!=tile}
        if not others:continue
        hist[len(others)]+=1
        extra+=bonus(tuple(W),tile,others,rec)
    assert extra>0
    print(dict(hist),float(base),float(extra),flush=True)
    return base+extra

if __name__=='__main__':
    assert __debug__
    gain=Q('.000009876247806')
    extra=tests(W,rescale=True,translated=side_metric,midpoint=midpoint,selector=gaps)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    assert extra>Q('.000001594526944')
    assert gain+extra>Q('.000011470774750')
    assert AG/(1+gain+extra)<Q('.471856240897')
