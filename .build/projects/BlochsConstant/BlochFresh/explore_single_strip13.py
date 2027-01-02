"""Exploratory single lifted cylinder shear integral, NOT interval certified.
Needs numpy, scipy. Schwarz triangle coordinates: Zhang (2026), §8.4.
Each tile is a distinct lift; never identify by the Euclidean image alone.
"""
import numpy as np
from scipy.special import hyp2f1, gamma
from numpy.polynomial.legendre import leggauss
from collections import deque
import json
from functools import lru_cache
h=np.sqrt(3)/2
phase=np.exp(7j*np.pi/6)
c=gamma(2/3)/(np.sqrt(3)*gamma(4/3)*gamma(1/3))
k=gamma(2/3)*gamma(11/12)/(np.sqrt(1+np.sqrt(3))*gamma(4/3)*gamma(1/4))
rot=np.exp(2j*np.pi*np.arange(3)/3)
vz=rot*k*hyp2f1(3/4,5/12,4/3,1)/hyp2f1(5/12,1/12,2/3,1)
vw=phase*rot/np.sqrt(3) # center at zero in base coordinates
# A tile is (Mobius matrix, euclidean multiplier, euclidean shift, parity).
base=(np.eye(2,dtype=complex),1+0j,.5+1j*h/3,False)
R=[]
for i in range(3):
    x,y=vz[i],vz[(i+1)%3]
    C=np.linalg.solve([[x.real,x.imag],[y.real,y.imag]],[(1+abs(x)**2)/2,(1+abs(y)**2)/2])
    C=complex(*C); M=np.array([[C,-1],[1,-C.conjugate()]])
    a=(vw[(i+1)%3]-vw[i])/(vw[(i+1)%3]-vw[i]).conjugate()
    b=vw[i]-a*vw[i].conjugate();R.append((M,a,b))
def move(T,i):
    M,a,b,p=T; N,A,B=R[i]
    M=M@(N.conjugate() if p else N);M=M/np.max(abs(M))
    return M,a*(A.conjugate() if p else A),b+a*(B.conjugate() if p else B),not p

def key(T):
    M=T[0]; z=M[0,1]/M[1,1];return round(z.real,11),round(z.imag,11)
def verts(T):
    _,a,b,p=T;return a*(vw.conjugate() if p else vw)+b

def bounds(T,y):
    v=verts(T);ans=[]
    for i in range(3):
        x,z=v[i],v[(i+1)%3]
        if min(x.imag,z.imag)+1e-9<y<max(x.imag,z.imag)-1e-9:
            ans.append((x.real+(z.real-x.real)*(y-x.imag)/(z.imag-x.imag),i))
    if len(ans)!=2:raise ValueError(('crossings',T,y,ans))
    return sorted(ans)

@lru_cache(maxsize=1024)
def chart(wr,wi):
    w=(wr+1j*wi)/phase
    z=w/c
    for j in range(25):
        W=c*z*hyp2f1(1/3,2/3,4/3,z**3)
        Wp=c*(1-z**3)**(-2/3)
        d=(W-w)/Wp;z-=d
        if abs(d)<1e-13:break
    if abs(z)>1+1e-8 or abs(W-w)>1e-9:raise ValueError(('inverse',w,z,W))
    t=z**3
    A=hyp2f1(3/4,5/12,4/3,t);B=hyp2f1(5/12,1/12,2/3,t)
    # Schwarz map derivative via hypergeometric Wronskian, normalized at 0
    Z=k*z*A/B
    Zp=k*(1-t)**(-5/6)/(B*B)
    # exponent -5/6: hyperbolic triangle angle pi/6, flat derivative exponent -2/3
    return Z,Zp/(phase*c*(1-t)**(-2/3))

def integrate_tile(T,y,nodes,weights):
    M,a,b,p=T; (l,_),(r,_)=bounds(T,y)
    vals=[]
    for x in (l+r)/2+(r-l)/2*nodes:
        wb=(x+1j*y-b)/a
        if p:wb=wb.conjugate()
        z,d=chart(round(wb.real,13),round(wb.imag,13))
        if p:z,d=z.conjugate(),d.conjugate()
        num=M[0,0]*z+M[0,1];den=M[1,0]*z+M[1,1]
        vals.append((np.linalg.det(M)*d/a/(num*den))**2)
    return (r-l)/2*np.dot(weights,vals)

def strip(T,steps=14,n=24):
    nodes,weights=leggauss(n); y=(min(verts(T).imag)+max(verts(T).imag))/2
    val=integrate_tile(T,y,nodes,weights); ends=[]; keys={key(T)}
    for side in [0,1]:
        U=T;contrib=[]
        for _ in range(steps):
            i=bounds(U,y)[side][1];U=move(U,i);keys.add(key(U))
            q=integrate_tile(U,y,nodes,weights);val+=q;contrib.append(q)
        ends.append(abs(contrib[-1]))
    return float(h/(2*np.pi)*val.imag),max(ends),keys

def search():
    queue=deque([(base,())]);seen={key(base)};strips=set();out=[]
    while queue:
        T,path=queue.popleft(); ident=key(T)
        if ident not in strips:
            q,tail,keys=strip(T);strips.update(keys)
            q2,tail2,_=strip(T,18,48)
            out.append(dict(path=path,coefficient=q,refined=q2,last_tile_magnitude=tail2))
        if len(path)<4:
            for i in range(3):
                U=move(T,i); kk=key(U)
                if kk not in seen:seen.add(kk);queue.append((U,path+(i,)))
    return sorted(out,key=lambda x:abs(x['refined']),reverse=True)
if __name__=='__main__':
    print(json.dumps(search(),indent=2))
