"""Exact feasibility and inverse-disk test of an actual Bloch-normalized polynomial.
No sampled inequality is trusted. All arithmetic in the certificate is rational.
"""
from fractions import Fraction as Q
from math import comb
from contour_certificate import val,sub,add,sq,winding
RAW=['-.995','-4.71471593','-.22344796','-5.3988472','2.64311081','-1.95677267','-1.06018558','-.02122439','2.64716114','-2.31905882','-1.10623849','1.61741044']
A=[Q(1)]+[Q(x)*Q(199,200) for x in RAW]
P=[(Q(0),Q(0)) for _ in range(2*len(A))]
for j,a in enumerate(A): P[2*j+1]=(a/Q(2*j+1),Q(0))

def chebyshev(n):
    t=[[1],[-1,2]]
    for k in range(2,n+1):
        p=[0]*(k+1)
        for j,x in enumerate(t[-1]):p[j]-=2*x;p[j+1]+=4*x
        for j,x in enumerate(t[-2]):p[j]-=x
        t.append(p)
    return t[:n+1]

def power_polynomial(a):
    # x=|z|², u=(cos(arg z²)+1)/2. Q=(1-(1-x)^2|g(z²)|²)/x.
    n=len(a)-1;t=chebyshev(n);p=[[Q(0)]*(n+1) for _ in range(2*n+3)];p[0][0]=1
    for i,ai in enumerate(a):
        for j,aj in enumerate(a):
            for k,v in enumerate(t[abs(i-j)]):
                c=ai*aj*v
                p[i+j][k]-=c;p[i+j+1][k]+=2*c;p[i+j+2][k]-=c
    assert not any(p[0]);return p[1:]

def bernstein(p):
    n=len(p)-1;m=len(p[0])-1
    t=[[sum(p[i][j]*Q(comb(k,i),comb(n,i)) for i in range(k+1)) for j in range(m+1)] for k in range(n+1)]
    return [[sum(t[i][j]*Q(comb(k,j),comb(m,j)) for j in range(k+1)) for k in range(m+1)] for i in range(n+1)]

def split_line(v):
    l=[v[0]];r=[v[-1]]
    while len(v)>1:
        v=[(a+b)/2 for a,b in zip(v,v[1:])];l.append(v[0]);r.append(v[-1])
    return l,r[::-1]

def split(b,axis):
    if axis==0:
        l,r=split(list(map(list,zip(*b))),1)
        return list(map(list,zip(*l))),list(map(list,zip(*r)))
    halves=[split_line(row) for row in b];return [x[0] for x in halves],[x[1] for x in halves]

def normalize(a=A):
    assert a[0]==1
    b=bernstein(power_polynomial(a)); todo=[(b,0)];leaves=0;depth=0;minimum=None
    while todo:
        b,d=todo.pop();lo=min(map(min,b));hi=max(map(max,b))
        if lo>=0:
            leaves+=1;depth=max(depth,d);minimum=lo if minimum is None else min(lo,minimum);continue
        if hi<0 or d>=22:raise ValueError('normalization not certified')
        l,r=split(b,d%2);todo.extend([(l,d+1),(r,d+1)])
    return {'bernstein_leaves':leaves,'depth':depth,'minimum_lower':float(minimum)}

CENTER=(Q('0.545'),Q('-.355')); TARGET=(Q('.991'),Q('-.281')); S=Q('.339'); RHO=Q('.991'); R=Q('.59'); ERROR=Q('.001')
def point(t,k):
    x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
    for _ in range(k):x,y=-y,x
    return add(CENTER,(S*x,S*y))
def inverse(radius=R,error=ERROR):
    assert radius>0 and error>=0 and RHO>S and sq(CENTER)<(RHO-S)**2 and RHO<1
    lip=sum(j*abs(p[0])*RHO**(j-1) for j,p in enumerate(P) if j)
    # Each arc from a to b and its endpoint chord in the image lie in the
    # same convex disk around the image of the arc's start, of radius 2*S*lip*(b-a).
    # If that disk avoids D(TARGET,radius+error), the chord homotopy is valid.
    poly=[];depth=0
    for k in range(4):
        stack=[(Q(0),Q(1),0)]
        while stack:
            a,b,d=stack.pop();v=sub(val(P,point(a,k)),TARGET)
            if sq(v)>(radius+error+2*S*lip*(b-a))**2:
                poly.append(v);depth=max(depth,d);continue
            if d>=18:raise ValueError('inverse boundary not certified')
            m=(a+b)/2;stack.extend([(m,b,d+1),(a,m,d+1)])
    assert winding(poly)==1
    return {'inverse_radius':str(radius),'uniform_boundary_error':str(error),'arc_count':len(poly),'depth':depth,'radial_at_059':float(val(P,(Q('.59'),Q(0)))[0])}

RADIAL_CAP=Q('0.44975')
def radial_ceiling(cap=RADIAL_CAP):
    # On the positive real axis F(x) is real. Bernstein coefficients of
    # cap-F(x) enclose its range on [0,1], with exact dyadic subdivision.
    assert cap>0 and all(p[1]==0 for p in P)
    assert all(p[0]==0 for p in P[::2]) # oddness, including constant
    power=[-p[0] for p in P];power[0]+=cap;n=len(power)-1
    b=[sum(power[i]*Q(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]
    todo=[(b,0)];leaves=0;depth=0
    while todo:
        b,d=todo.pop()
        if min(b)>=0:leaves+=1;depth=max(depth,d);continue
        if max(b)<0 or d>=22:raise ValueError('radial ceiling not certified')
        l,r=split_line(b);todo.extend([(l,d+1),(r,d+1)])
    return {'radial_ceiling':str(cap),'radial_bernstein_leaves':leaves,'radial_depth':depth}

def certify():
    # Verify the explicit Lean polynomial equals the rational checker data.
    from pathlib import Path
    text=(Path(__file__).resolve().parent/'BlochFresh/FeasiblePrototype11.lean').read_text(encoding='utf-8')
    terms=['z']
    for j,(a,b) in enumerate(P):
        assert b==0
        if j>1 and a:terms.append(('- ' if a<0 else '+ ')+f'({abs(a.numerator)}/{a.denominator} : ℂ)*z^{j}')
    expected='def feasiblePrototype11 (z : ℂ) : ℂ := '+'\n  '.join(terms)+'\n\n'
    assert expected in text, 'Lean prototype differs from exact coefficients'
    return {'normalization':normalize(),'inverse':inverse(),'radial':radial_ceiling()}
if __name__=='__main__':
    import json
    print(json.dumps(certify(),sort_keys=True))
