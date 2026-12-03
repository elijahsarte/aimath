"""Exact rational boundary and winding certificate, independent of scipy.
The analytic interpretation uses the argument principle and local inverse theorem.
The checker accepts polynomial coefficient uncertainty and an external tail bound.
"""
from fractions import Fraction as Q
from math import cos,sin,pi

def add(z,w): return (z[0]+w[0],z[1]+w[1])
def sub(z,w): return (z[0]-w[0],z[1]-w[1])
def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def sq(z): return z[0]**2+z[1]**2
def l1(z): return abs(z[0])+abs(z[1])
def val(p,z):
    w=(Q(0),Q(0))
    for a in reversed(p): w=add(mul(w,z),a)
    return w

def cross(z,w): return z[0]*w[1]-z[1]*w[0]

def winding(poly):
    n=0
    for a,b in zip(poly,poly[1:]+poly[:1]):
        if a[1]<=0<b[1] and cross(a,b)>0: n+=1
        if b[1]<=0<a[1] and cross(a,b)<0: n-=1
    return n

def source_convex_ccw(poly):
    # Every other vertex lies strictly to the left of every oriented edge.
    # This certifies a strictly convex simple CCW polygon, not just a local turn.
    n=len(poly)
    for i,a in enumerate(poly):
        b=poly[(i+1)%n]; dx,dy=sub(b,a)
        # exact integer fast path by scaling all vertices to common denominator
        for j,c in enumerate(poly):
            if j in (i,(i+1)%n): continue
            if dx*(c[1]-a[1])-dy*(c[0]-a[0])<=0: return False
    return True

def simple_ccw(poly):
    # Fast convex case; otherwise exact segment-intersection test.
    if source_convex_ccw(poly): return True
    n=len(poly)
    if len(set(poly))!=n: return False
    if sum(cross(a,b) for a,b in zip(poly,poly[1:]+poly[:1]))<=0: return False
    def orient(a,b,c): return cross(sub(b,a),sub(c,a))
    def between(a,b,c):
        return min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
    def intersects(a,b,c,d):
        x,y,u,v=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
        return (x*y<0 and u*v<0) or (x==0 and between(a,b,c)) or (y==0 and between(a,b,d)) or (u==0 and between(c,d,a)) or (v==0 and between(c,d,b))
    for i,a in enumerate(poly):
        b=poly[(i+1)%n]
        if orient(poly[i-1],a,b)==0: return False
        for j in range(i+1,n):
            if j==i+1 or (i==0 and j==n-1): continue
            if intersects(a,b,poly[j],poly[(j+1)%n]): return False
    return True

def normalized_tail(degree,rho):
    """For F'=f in normalized Bloch class, |a_k| <= (34/25)(k+2).
    Thus |[z^j]F| <= (34/25)(1+1/j), j>=2.
    """
    assert degree>=1 and 0<rho<1
    return Q(34,25)*(1+Q(1,degree+1))*rho**(degree+1)/(1-rho)

def certify(p,poly,center,R,rho,errors=None,tail=Q(0)):
    assert 0<rho<1 and R>0 and tail>=0 and len(poly)>=3
    assert all(sq(z)<=rho*rho for z in poly)
    # exact integer convexity check with common denominator
    from math import lcm
    scale=lcm(*(x.denominator for z in poly for x in z))
    ip=[(int(x*scale),int(y*scale)) for x,y in poly]
    assert simple_ccw(ip), 'source contour not simple CCW'
    if errors is None: errors=[Q(0)]*len(p)
    assert len(errors)==len(p) and all(e>=0 for e in errors)
    error=tail+sum(e*rho**k for k,e in enumerate(errors))
    lip=sum(k*l1(a)*rho**(k-1) for k,a in enumerate(p) if k)
    image=[sub(val(p,z),center) for z in poly]
    for j,(a,b) in enumerate(zip(poly,poly[1:]+poly[:1])):
        # Convexity of rho-disk bounds all segments. L1 bounds Euclidean length.
        margin=R+error+lip*l1(sub(a,b))
        assert sq(image[j])>margin**2, f'boundary margin failed on edge {j}'
    assert winding(image)==1, 'degree is not one'
    return True

def regular_polygon(r=Q(82,100),n=1024):
    # Floating point only selects rational vertices. All checks are exact.
    scale=10**9
    return [(Q(round(float(r)*cos(2*pi*j/n)*scale),scale),Q(round(float(r)*sin(2*pi*j/n)*scale),scale)) for j in range(n)]

if __name__=='__main__':
    z=(Q(0),Q(0)); p=[z,(Q(1),Q(0)),z,z,(Q(1,2),Q(0))]
    poly=regular_polygon(); rho=Q(821,1000)
    assert certify(p,poly,z,Q(57,100),rho)
    print('PASS: F(z)=z+z^4/2, schlicht radius >= 0.57 (classical argument principle).')
    # Perturb each of five coefficients by up to 1e-5 in complex modulus;
    # additionally allow a holomorphic tail <= 1e-4 on the source contour.
    assert certify(p,poly,z,Q(57,100),rho,[Q(1,100000)]*len(p),Q(1,10000))
    print('PASS: same certificate with uniform coefficient and tail uncertainty.')
    try: certify(p,poly,z,Q(3,5),rho)
    except AssertionError: print('PASS: rejects unsupported radius 0.60.')
    else: raise AssertionError('expected boundary certificate rejection')
    try: certify(p,list(reversed(poly)),z,Q(57,100),rho)
    except AssertionError: print('PASS: rejects reversed source orientation.')
    else: raise AssertionError('expected orientation rejection')
    assert simple_ccw([(0,0),(4,0),(4,4),(2,2),(0,4)])
    assert not simple_ccw([(0,0),(4,4),(0,4),(4,0)])
    print('PASS: simple concave contours accepted; self-intersecting contours rejected.')
    print('These are local-family certificates, NOT global bounds on Bloch constant.')
