"""Exact Q(sqrt(3)) face geometry and energy-matrix certificates.
No floating point is used in any pass/fail decision.
"""
from fractions import Fraction as Q
from itertools import product
import json
T=Q(164,10**6)
K=Q(301,100)
SHAPE=Q(113,100)
AG=Q('0.47186165345268178488')
GAIN=Q(166,10**9) # chosen below the exact negative logarithmic bound
UPPER=Q('0.471861575124')

class S:
    """a+b*sqrt(3), ordered by exact rational squared comparisons."""
    def __init__(self,a=0,b=0):
        if isinstance(a,S): self.a,self.b=a.a,a.b
        else: self.a,self.b=Q(a),Q(b)
    def __add__(self,x):
        x=S(x);return S(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self):return S(-self.a,-self.b)
    def __sub__(self,x):return self+-S(x)
    def __rsub__(self,x):return S(x)+-self
    def __mul__(self,x):
        x=S(x);return S(self.a*x.a+3*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=S(x);d=x.a*x.a-3*x.b*x.b
        assert d;return self*S(x.a/d,-x.b/d)
    def __pow__(self,n):
        a=S(1)
        for _ in range(n):a=a*self
        return a
    def sign(self):
        a,b=self.a,self.b
        if not a:return (b>0)-(b<0)
        if not b or a*b>0:return (a>0)-(a<0)
        v=a*a-3*b*b
        return ((v>0)-(v<0))*((a>0)-(a<0))
    def __le__(self,x):return (S(x)-self).sign()>=0
    def __lt__(self,x):return (S(x)-self).sign()>0
    def approx(self):return float(self.a)+float(self.b)*3**.5

I=[[S(1),S(0)],[S(0),S(1)]]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def shear(c,s):return [[-c*s,c*c],[-s*s,s*c]]
ROT=[(S(1),S(0)),(S(Q(-1,2)),S(0,Q(1,2))),(S(Q(-1,2)),S(0,Q(-1,2)))]
SS=[shear(c,s) for c,s in ROT]
EDGES=[(S(1),S(0)),(S(Q(1,2)),S(0,Q(1,2))),(S(Q(-1,2)),S(0,Q(1,2)))]

def geometry(t=T,k=K,shape=SHAPE):
    assert 0<t<Q(1,100)
    max_shape=max_energy=0.;mindet=1.
    for signs in product((-1,0,1),repeat=3):
        M=[[sum(s*A[i][j] for s,A in zip(signs,SS)) for j in range(2)] for i in range(2)]
        A=[[I[i][j]+M[i][j]*t for j in range(2)] for i in range(2)]
        D=det(A); assert S(0)<D
        mindet=min(mindet,D.approx())
        sides=[]
        for v in EDGES:
            av=[sum(A[i][j]*v[j] for j in range(2)) for i in range(2)]
            sides.append(sum(x*x for x in av))
        P=sides[0]*sides[1]*sides[2]
        assert P<=D*D*(1+2*shape*t*t),('circumradius',signs)
        # det(A)*A^-1*A^-T = adj(A)*adj(A)^T / det(A).
        C=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
        P2=mm(C,tr(C)); B=[[P2[i][j]/D for j in range(2)] for i in range(2)]
        V=[[I[i][j]*k*t*t-(B[i][j]-I[i][j]+t*(M[i][j]+M[j][i])) for j in range(2)] for i in range(2)]
        assert S(0)<=V[0][0] and S(0)<=V[1][1] and S(0)<=det(V),('energy',signs)
        max_shape=max(max_shape,((P/(D*D)-1)/(2*t*t)).approx())
        # reporting only: eigenvalue of the remainder / t^2
        X=[[((B[i][j]-I[i][j]+t*(M[i][j]+M[j][i]))/(t*t)).approx() for j in range(2)] for i in range(2)]
        max_energy=max(max_energy,(X[0][0]+X[1][1]+((X[0][0]-X[1][1])**2+4*X[0][1]**2)**.5)/2)
    return {'face_cases':27,'minimum_determinant':mindet,'max_shape_coefficient':max_shape,'max_energy_coefficient':max_energy}

def check():
    g=geometry()
    gain=Q(2022,10**6)*T-(K*Q(5,3)+SHAPE)*T*T
    assert gain>GAIN>0, float(gain)
    assert AG/(1+GAIN)<UPPER<Q('0.471861609104'),float(AG/(1+GAIN))
    return {**g,'t':str(T),'gain_lower':str(GAIN),'gain_exact_approx':float(gain),'upper_candidate':str(UPPER),'upper_enclosure':float(AG/(1+GAIN))}
if __name__=='__main__':print(json.dumps(check(),indent=2))
