"""Conditional shifted circle certificates at R=.590.
All polynomial and sample row data reconstructed from rationals. The
condition is an upper bound on the *actual* antipodal primitive projection.
"""
from conditional52 import *
from circular52 import grouped_rows
A0=(Q(0),Q(11,80));S=Q(59,100);C0=(Q(0),Q(151,1000));Q0=Q(73,100);Q1=Q(85,100)
GRID=64
TARGET=Q('.455')

def geometry(i):
    assert type(i) is int and 0<=i<4*GRID
    q,k=divmod(i,GRID);u=j.mul([(1,0),(0,1),(-1,0),(0,-1)][q],j.unit(Q(k,GRID)))
    z=j.add(A0,j.scale(u,S));assert z[0]**2+z[1]**2<=Q0**2
    return u,z

def lower(r,rows):
    assert __debug__
    u,z=geometry(r['i']);e=j.conj(u);const=j.mul(j.add(z,j.scale(C0,-1)),e)[0];lam=Q(r['lambda']);assert lam>=0
    # Min P_z given P_antipodal <= T. Add nonnegative multiples of
    # all upper constraints to the objective; subtract their costs.
    res=[[0,0] for _ in range(j.N-1)]
    a,b,d=triple_int(j.mul(e,z))
    for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d*(k+1))
    cost=ceil(lam*(THRESHOLD-R+primitive_tail(R))*D)
    for k in range(2,j.N+1,2):
        a,b,d=triple_int((lam*R**(k+1)/Q(k+1),0));add_product(res,k-2,D,0,a,b,d)
    atoms,_=j.triple(Q(0),Q(0));seen=set();total=Q(1)+lam
    for i,w in r['dual']:
        assert i not in seen;seen.add(i);w=Q(w);assert w>=0
        kind,zz,eta,rhs=selected_row(i,atoms,rows);cost+=ceil(w*rhs*D);total+=w
        if kind=='a2':
            a,b,d=triple_int(j.scale(zz,w));add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,w))
            for k,(x,y) in enumerate(powers(zz),2):add_product(res,k-2,x,y,a,b,d)
    W=ceil(total);count=len(seen)+5
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return const-Q(cost,D)-err-primitive_tail(Q0)

def curvature():
    # u'=2i u/(1+t²), |u'|<=2, |u''|<=8. Cauchy f'' bound on Q0.
    assert S+abs(A0[1])<=Q0<Q1<1
    M=1/(1-Q0*Q0);M2=1/((1-Q1*Q1)*(Q1-Q0));F=Q0*M+abs(C0[1]);return M2*S*S*4+M*S*8+2*M*S*4+8*F

def certify_shift():
    data=read('shifted_circle52.json');assert Q(data['threshold'])==THRESHOLD and Q(data['target'])==TARGET and data['grid']==GRID
    rs=data['records'];assert [r['i'] for r in rs]==list(range(4*GRID));rows=data['extra']
    V=[lower(r,rows) for r in rs];assert all(v==Q(r['lower']) for v,r in zip(V,rs));m=min(V)-curvature()/Q(8*GRID*GRID);assert m>=TARGET,float(m)
    return {'threshold':str(THRESHOLD),'target':str(TARGET),'samples':len(V),'min_sample':float(min(V)),'curvature':float(curvature()),'minimum_interpolated':float(m)}
if __name__=='__main__':
    import json;print(json.dumps(certify_shift(),indent=2))
