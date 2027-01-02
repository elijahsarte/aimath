"""OpenAI Codex. Integrating anisotropic tensor rebates on whole triangles."""
from trace_credit import *
from strip_certs import B, box, S, sqrt, zero
from math import comb

radius=Q(13,10)
end=1/radius

def numerator(N):
    # Unscaled inverse and denominator coefficients at r=-W.
    L=180
    J=sum(Q(comb(2*j,j),8**j)*sum((-1)**a*comb(j,a)*(Q(1,3*a+1)+Q(2,6*a+1))
             for a in range(j+1)) for j in range(L))
    y=[zero,box(J**3/16,(J+Q(6,2**L))**3/16)*sqrt(Q(2))]
    for i in range(N-2):
        y.append(sum(y[j]*y[i-j] for j in range(i+1))*6/((i+1)*(i+2)))
    def sol(a,b):
        g=[a,b]
        for i in range(N-2):
            g.append(-sum(y[j]*g[i-j] for j in range(i+1))*3/(16*(i+1)*(i+2)))
        return g
    X,D=sol(zero,one),sol(one,zero)
    A=[]
    for i in range(N):
        A.append(X[i]-sum((D[j]*A[i-j] for j in range(1,i+1)),zero))
    return A

def radial_coeff(N):
    A=numerator(N)
    # r=(2(R-1/R)x-(R²-R^-2)x²)/(1−x/R)².
    u=2*(radius-end)
    v=end**2-radius**2
    out=[zero]*N
    for k in range(1,N):
        for i in range(k,N):
            val=sum(comb(k,j)*u**(k-j)*v**j*comb(i+k-j-1,i-k-j)*end**(i-k-j)
                    for j in range(min(k,i-k)+1))
            out[i]+=A[k]*box(val,val)
    return [a*alpha for a in out]


from strip_simpson import edge
from functools import lru_cache
from edge_credit import exact,invpi,rt
from math import factorial

def cotes(m):
    # Exact interpolatory quadrature on nodes j/m.
    out=[]
    for j in range(m+1):
        p=[1]
        for i in range(m+1):
            if i==j:continue
            p=[a*m-i*b for a,b in zip([0]+p,p+[0])]
        out.append(sum(Q(c,k+1) for k,c in enumerate(p)) *
                   (-1)**(m-j)/(factorial(j)*factorial(m-j)))
    for k in range(m+1):
        assert sum(u*Q(i,m)**k for i,u in enumerate(out))==Q(1,k+1)
    return out

@lru_cache(None)
def table(N=106,panels=90,m=14):
    coeff=radial_coeff(N)
    weights=cotes(m)
    scale=end/panels
    assert end+Q('.04')<Q('.81')
    assert 1/(1-Q('.81')**2)<3
    assert Q('.606')+Q('.04')*3==Q('.726')
    assert (Q('.80')-Q('.726'))*(1-Q('.726'))>Q('.02')
    assert (1+radius*Q('.81'))*(1+end*Q('.81'))/(2*(radius-end))<4
    ratio=scale/2/Q('.04')
    err=90000*ratio**(m+1)/(1-ratio)*end*(1+sum(map(abs,weights)))
    w={}
    for i in range(panels):
        for j,v in enumerate(weights):
            w[i*m+j]=w.get(i*m+j,0)+v*scale
    def at(i,q):
        x=end*i/(m*panels)
        z=exact(x)
        v=d=zero
        for a in reversed(coeff):
            d=d*z+v
            v=v*z+a
        ev=x**N/(1-x)
        ed=x**(N-1)*(N-(N-1)*x)/(1-x)**2
        v+=box(-ev,ev)
        d+=box(-ed,ed)
        price=q*(1-radius*x)*(1-end*x)/(2*(radius-end))
        return v,d*d*exact(price)
    return err, [at(i,v) for i,v in w.items()]

@lru_cache(None)
def anisotropy(z):
    err,nodes=table()
    total=zero
    for u in n:
        a=zero
        for value,weight in nodes:
            t=u*value
            inv=((t+z)*(one+t*z.cc())).inv()
            a+=weight*inv*inv
        total+=a
    # Chart z has modulus less than 1; bound includes its numerator.
    assert Q('.64')<(z*z.cc()).lo() and (z*z.cc()).hi()<1
    area=rt*invpi/4
    s=one-z*z.cc()
    return (total*s*s+B(0,0,1+int(S*3*err)))*area

@lru_cache(None)
def forms(rec):
    j,_,V=rec
    z,s,o=V
    second=anisotropy(z)
    G2=-n[(2*(s+j))%3]*(second if o else second.cc())
    lo=sum(edge(V,l,256)[0] for l in range(3))
    assert lo>0
    mass=lo/Q('6.283185307180')
    assert G2.upper<=mass*S
    return mass,G2

def full(rec,gap):
    mass,G2=forms(rec)
    a,b,c=gap
    scalar=max(0,(a+b).lo())*mass
    return max(0,(scalar+((a-b)*G2-ii*c*G2*2).lo())/2)

def recover(weights):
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
        g=gap(weights,p,fee)
        a=average(recs[0],g)
        b=full(recs[0],g)
        assert b+Q(1,10**16)>=a,(p,float(a),float(b))
        total+=max(a,b)
        count+=1
    assert count==78
    return total

if __name__=='__main__':
    assert __debug__
    r=recover(SCALED)
    total=Q('.00000594318325')+Q('.00000022124130')*(Q('1.025')/CAP-1)+r
    print(float(r),float(total),float(AG/(1+total)))
    assert r>Q('.00000204676996')
    assert total>Q('.00000799428083')
    assert AG/(1+total)<Q('.471857881289')
