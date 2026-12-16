"""OpenAI Codex. Exact spectral and harmonic-moment rebates for overlap charges."""
from edge_credit import tensor, reduce, ii
from strip_certs import Q, one, n, alpha
from strip_cover import labels
from disk_credit import ball, hessian
from strip_width import I, ROT, matrix, product
from local_price import R, K, H, excesses

SCALED=[0,3987,3898,1421,0,2046,3520,0]
AG=Q('.471861653452682')
CAP=Q('1.005335')

def trace_check(weights,patterns):
    assert len(patterns)==106
    for p in patterns:
        x,y,_=tensor(weights,p)
        assert (x+y).hi()<=CAP+1/CAP

def gap(weights,p,fee):
    # The exact tensor price less actual conductivity.
    x,y,b=tensor(weights,p)
    s=tuple(Q(weights[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
    shear=matrix([a+R*a**3 for a in s])
    T=((x,b),(b,y))
    def entry(i,j):
        a=I[i][j]*(1+fee)-shear[i][j]-shear[j][i]
        for v,(c,d) in zip(s,ROT):
            g=(-d,c)
            a+=v*v*((K-H)*I[i][j]+2*H*g[i]*g[j])
        return ball(a)-T[i][j]
    return entry(0,0),entry(1,1),entry(0,1)

def average(rec,gap):
    # Positive energy on the open incircle, dA/(2 pi).
    j,_,(z,s,o)=rec
    val=alpha*(one-z*z.cc())*z.inv()
    gradient=-ii*((-1)**o)*n[(s+j)%3]*(val if o else val.cc())
    a,b,c=gap
    h=gradient*gradient
    mean=(a+b)*(gradient*gradient.cc())+(a-b)*h-ii*c*h*2
    # Twice the constant quadratic form; incircle normalized area 1/8.
    base=max(0,mean.lo()/16)
    # Dirichlet moments from the first sixteen nonconstant derivative modes.
    higher=sum(max(0,(v*v.cc()).lo())/((i+1)**2*(i+2)*4**(i+1))
               for i,v in enumerate(hessian(z,16)))
    return base+max(0,(a+b).lo())*higher/16

def rebate(weights):
    fees=excesses(weights)
    trace_check(weights,fees)
    records={}
    words={}
    lab=labels(records,words)
    total=0
    count=0
    for key,recs in records.items():
        if len(recs)<2:continue
        assert len(set(map(reduce,words[key])))==1
        assert len(recs)==len({j for j,_,_ in recs})
        p=tuple(next(iter(a),0) for a in lab[key])
        fee=max(fees[t] for t in product(*({0,j} for j in p)))
        total+=average(recs[0],gap(weights,p,fee))
        count+=1
    assert count==78
    return total

if __name__=='__main__':
    assert __debug__
    r=rebate(SCALED)
    total=Q('.00000594318325')+Q('.00000022124130')*(Q('1.025')/CAP-1)+r
    print(float(r),float(total),float(AG/(1+total)))
    assert r>Q('.00000087948277')
    assert total>Q('.00000682699364')
    assert AG/(1+total)<Q('.471858432079')
