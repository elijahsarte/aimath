"""Test the correction equation by Poisson solutions inside flat incircles."""
from strip_cover import labels,Q
from strip_certs import alpha,P,D,one,n,sqrt,box
from strip_width import matrix,I,det,ROT,mm,tr
from local_price import R,W

rt=sqrt(Q(3))
def ball(s):
    return box(s.a,s.a)+rt*box(s.b,s.b)

def tensor(weights,p):
    s=tuple(Q(weights[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
    M=matrix(s)
    A=[[I[i][j]+M[i][j]-sum(v*v*R*(-d,c)[i]*(-d,c)[j] for v,(c,d) in zip(s,ROT))
        for j in range(2)] for i in range(2)]
    C=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    B=mm(C,tr(C))
    return (ball((B[0][0]-B[1][1])/det(A)),ball(2*B[0][1]/det(A)))

def hessian(z,N):
    # L'=-alpha*(1-|z|²)/((P-zD)(D-bar(z)P))
    A=[p-z*d for p,d in zip(P[:N+1],D)]
    B=[d-z.cc()*p for p,d in zip(P[:N+1],D)]
    C=[sum(A[j]*B[i-j] for j in range(i+1)) for i in range(N+1)]
    inv=C[0].inv()
    E=[-alpha*(one-z*z.cc())*inv]
    for i in range(1,N+1):
        E.append(-sum(E[j]*C[i-j] for j in range(i))*inv)
    return [e*i for i,e in enumerate(E) if i]

def square(a):
    return max(Q(0),a.lo(),-a.hi())**2

def credit(weights,records,N):
    j,_,(z,s,o)=records[0]
    a,b=tensor(weights,tuple(next((r for i,r,_ in records if i==k),0) for k in range(3)))
    h=hessian(z,N)
    c=-n[(s+j)%3]*(h[0].cc() if o else h[0])
    u=square(a*c-b*c.imag()*rt/3)/256
    v=square(a)+square(b)
    return u+v*sum(max(Q(0),(h[k]*h[k].cc()).lo())/
                   (16*(k+1)**2*(k+2)*2**(2*k+4)) for k in range(1,N))

def lower(weights,N=16):
    rec={}
    labels(rec)
    total=Q(0)
    d=Q(max(weights),10**6)
    assert 3*(d+R*d*d)<Q(".012")
    for r in rec.values():
        assert len(r)==len(set(j for j,_,_ in r))<=3
        t=credit(weights,r,N)
        if len(r)>1:
            single=[credit(weights,[u],N) for u in r]
            t=min(t,sum(single))
            if len(r)==3:
                for i in range(3):
                    t=min(t,single[i]+credit(weights,r[:i]+r[i+1:],N))
        total+=t
    assert (1+Q('.012'))/(1-Q('.012'))<Q('1.025')
    return total/Q('1.025')

if __name__=='__main__':
    assert __debug__
    c=lower(W)
    print(float(c),float(Q('.471861653452682')/(1+Q('.00000572559089')+c)))
    assert W==[0,3863,3777,1377,0,1983,3411,0]
    assert c>Q(".00000016447355")
    assert Q('.471861653452682')/(1+Q('.00000572559089')+c)<Q('.471858874174')
