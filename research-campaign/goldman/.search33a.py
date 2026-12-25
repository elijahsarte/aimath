from math import *
import cmath
def solve(H,g):
 n=len(g)
 for i in range(n):
    inv=1/H[i][i]
    for j in range(i+1,n):
        k=H[j][i]*inv
        for h in range(i+1,n):H[j][h]-=k*H[i][h]
        g[j]-=k*g[i]
 for i in reversed(range(n)):
    g[i]=(g[i]-sum(H[i][j]*g[j] for j in range(i+1,n)))/H[i][i]
 return g

def LP(a,d=4,alpha=.48,delta=.45,u=.73,cuts=(0,.085,.16,.31,.56,.76,.886),T=(.9999,.74,.56,.38,.22,.105,.04),n=35):
 W=u*(1+u);r=1/W+.001;beta=(1+u)/u
 data=[]; cuts=(*cuts,alpha+delta)
 for idx,t in enumerate(T):
    R=min(2/t,1/t+sqrt(-log(1-t*t)),2.189 if t==.74 else inf)
    Z=1/t
    S=-log(1-t*t)
    l=Z+t
    for _ in range(40):
        v=(l+R)/2
        if (v-Z)**2+.5*(v*v-Z*Z-2)**2<S:l=v
        else:R=v
    val=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in cuts[idx:idx+2])
    for i in range(n+1):
        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)
        fac=exp((val+alpha*log(abs(w)))*d/delta)
        data.append([fac]+[fac*((w/5)**j-(-r/5)**j) for j in range(1,d+1)])
 x=[1]+[0]*d
 def evaluate(x):
    v=[sum(c*b for c,b in zip(row,x)) for row in data]
    return v,max(map(abs,v))
 for k in range(35):
    v,m=evaluate(x)
    grad=[0]*d;H=[[0]*d for _ in range(d)]
    total=0
    gamma=min(1e5,2**(k//2+2))
    for h,row in zip(v,data):
        t=(abs(h)/m)**2
        y=exp(gamma*(t-1))
        total+=y
        if y<1e-10:continue
        g=[(h.conjugate()*c).real/m**2 for c in row[1:]]
        for i in range(d):
            grad[i]+=y*g[i]
            for j in range(i+1):
                H[i][j]+=y*((row[i+1].conjugate()*row[j+1]).real/m**2+2*gamma*g[i]*g[j])
    for i in range(d):
        for j in range(i+1):H[i][j]-=2*gamma*grad[i]*grad[j]/total
        H[i][i]+=1e-10
        for j in range(i):H[j][i]=H[i][j]
    step=solve(H,grad)
    fac=1
    while fac>1e-6:
        nxt=[1]+[a-fac*b for a,b in zip(x[1:],step)]
        vv,mm=evaluate(nxt)
        if mm<=m and gamma*(1-(mm/m)**2)>log(len(vv)/total) or gamma*((mm/m)**2-1)<10 and sum(exp(gamma*((abs(h)/m)**2-1)) for h in vv)<=total:break
        fac*=.5
    x=nxt
 B=[a/5**i for i,a in enumerate(x)]
 B[0]-=sum(c*(-r)**i for i,c in enumerate(B) if i)
 return log(mm)*delta/d,[round(c/B[0]*1e8) for c in B]
if __name__=='__main__':
 for d in (3,4,5,6):
    for a in (.5,1,1.4,1.7,2):
        print(d,a,LP(a,d))
