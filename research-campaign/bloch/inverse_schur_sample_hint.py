"""OpenAI Codex. Numerical coordinate descent for Schur residual samples."""
from inverse_schur import ROWS
from math import sqrt
import cmath


def run(n,row,d):
    rho,*s=[x/1e7 for x in row]
    q=[1.]
    B=1/(1-rho*rho)**2
    for a in s:
        v=q+[0]
        q=[x+a*y for x,y in zip(v,v[::-1])]
        B/=1-a*a
    B-=1+q[1]**2
    K=[0,0]+[d*(1j**n)*(.59/rho)**k*k**n/(k+1) for k in range(2,90)]
    L=[sum(x*y for x,y in zip(q,K[k:])) for k in range(84)]
    fixed=(L[0]-q[1]*L[1]).real
    initial=sum(abs(x)**2 for x in L[2:])
    grid=[]
    for l in range(3,20):
        for j in range(-42,43):
            z=l/20*cmath.exp(1j*j*.065)
            V=sum(x*z**k for k,x in enumerate(q))
            C=V*(1-q[1]*z)
            v=abs(V)**2*abs(z)**4/(1-abs(z)**2)
            U=V*sum(x.conjugate()*z**k for k,x in enumerate(L[2:],2))
            grid.append((z,V,C,v,U))
    def gram(i,j):
        z,V,*_=grid[i]
        w,W,*_=grid[j]
        x=z*w.conjugate()
        return V*W.conjugate()*x*x/(1-x)
    active={}
    def residual():
        r=initial
        for i,y in active.items():
            r+=(y*(-2*grid[i][-1]+sum(gram(i,j)*u.conjugate() for j,u in active.items()))).real
        return r
    def update(indices):
        r=residual()
        best=(0,)
        for i in indices:
            z,V,C,v,U=grid[i]
            U-=sum(gram(i,j)*u.conjugate() for j,u in active.items())
            e=(C+U*sqrt(B/r)).conjugate()
            if abs(e)<=1/(1-abs(z*rho)**2):continue
            e/=abs(e)
            u=(e*U).real
            a=1/(1-abs(z*rho)**2)-(e*C).real
            if B*v<=a*a:continue
            t=(u-a*sqrt((r*v-u*u)/(B*v-a*a)))/v
            shift=a*t+sqrt(B*(r-2*u*t+v*t*t))-sqrt(B*r)
            if shift<best[0]:best=(shift,i,e*t)
        if best[0]<0:active[best[1]]=best[2]
    for k in range(12):
        update(set(range(len(grid)))-active.keys())
        for repeat in range(4):
            for i in list(active):
                del active[i]
                update([i])
    cost=sum(abs(y)/(1-abs(grid[i][0]*rho)**2)-(y*grid[i][2]).real for i,y in active.items())
    print(n,d,.59*(fixed+cost+sqrt(B*residual())),flush=True)
    return [[round(x*10**7) for x in (z.real,z.imag,y.real,y.imag)] for i,y in active.items()
            for z in [grid[i][0]]]


def generate():
    return [run(n,row,d) for n,row in enumerate(ROWS,2) for d in (1,-1)]
