"""OpenAI Codex. Rational certificates for the saturated third row."""
from projection_error import Q,norm,plus,times
from collections import defaultdict


class Polynomial(dict):
    def __add__(self,v):
        if not isinstance(v,Polynomial):
            v=Polynomial({(0,0):v})
        r=defaultdict(Q,self)
        for i,b in v.items():
            r[i]+=b
        return Polynomial(r)
    __radd__=__add__

    def __mul__(self,v):
        if not isinstance(v,Polynomial):
            v=Polynomial({(0,0):v})
        r=defaultdict(Q)
        for (i,j),a in self.items():
            for (k,l),b in v.items():
                r[i+k,j+l]+=a*b
        return Polynomial(r)
    __rmul__=__mul__

    def __sub__(self,v):
        return self+(-1)*v


def certificate():
    L=11+Polynomial({(1,0):1})
    x=Q(19,20)+Polynomial({(0,1):1})
    A=L*(L+1)*Q(1,3)
    w=1+(L+2)*x
    poly=A*(A*(1+x+x*x)+w*(1+x-Q(54,5))-Q(2,3)*(1+4*x+x*x))-4*(L*L*x*Q(1,3)+Q(1,5))
    assert min(poly.values())>=0 and poly[0,0]==Q(261,100)
    assert 44**2*(1+Q(19,40))**2*Q(1,20)>4*(Q(121,3)+Q(1,5))
    k=3+Polynomial({(1,0):1})
    assert min((54*(k-1)*(k+2)-120*(k+1)).values())>=0
    assert Q(24,5)*(Q(9,2)*Q(4,3)-Q(4,3))+6+4==Q(162,5)
    return len(poly)


def identity(p,r,y,z):
    def scale(t,v):
        return times((t,0),v)
    x=r*r
    L=2*p+1
    A=Q(L*(L+1),3)
    w=1+(L+2)*x
    d=plus(z,scale(-2*r,y))
    m2=1-norm(plus((x,0),scale(2,y)))
    m3=1+3*x-3*norm(plus((x,0),y))-norm(plus((-r**3,0),scale(3,d)))
    t=plus(scale(L*r,y),z)
    Y=plus((A*r**3,0),scale(-2,t))
    lower=(1-x)*(A*(1+x+x*x)+w*(1+x)-Q(2,3)*(1+4*x+x*x))
    rhs=lower-w*(m2+4*norm(y))+2*norm(y)+Q(2,3)*m3+6*norm(d)-4*norm(t)/A
    assert (A*A-norm(Y))/A==rhs


if __name__=='__main__':
    assert __debug__
    size=certificate()
    count=0
    for p in range(2,21):
        for i in range(9):
            for j in range(-3,4):
                for k in range(-3,4):
                    identity(p,Q(i,8),(Q(j,7),Q(k,6)),(Q(k,5),Q(j,10)))
                    count+=1
    print(size,'shifted coefficients and',count,'loss identities passed')
