from separated_491 import rows, knots, W,beta
from math import *
import cmath
from sys import argv
cuts=(0,.026,.093,.129,.197,.24,.322,.43,.535,.63,.72,.79,.821,.845,.87,.89,.91,.935)
rows[1:2]=[(.88,2.04252,None),(.8,2.06155,None)]
rows.insert(12,(.09,11.2012,None))
rows[3]=(.67,2.16599,None)
alpha=float(argv[1]); rate=float(argv[2]);r=1/float(W)
def project(a):
    j=max(k for k in knots if k<=100*a)
    u=min((k for k in knots if k>100*a),default=201)
    knots[201]=knots[200]
    B=[1]+[(x+(100*a-j)/(u-j)*(y-x))/1e8 for x,y in zip(knots[j],knots[u])]
    M=sum(b*(-r)**i for i,b in enumerate(B))
    scale=[.2,.06,.008,.0003]
    y=[b/M/z for b,z in zip(B[1:],scale)]
    places=[];data=[];ends=[0]
    for k,(t,R,_) in enumerate(rows):
        if k==3 and a>=1.68:t,R=.72,2.11413
        t,R=map(float,(t,R));R+=.00022
        z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in (cuts+(2*alpha,))[k:k+2])
        L=exp((log(rate)-z)/alpha)
        aa=(a-.00022)**2; b=.35*t
        u=1.5 if t < .75 else 1.25 if t < .85 else 1
        h=min(R,sqrt((u*b/(3*t*t))**2+2/(u*t*t)+(1-1/u)*R**2/2-aa/2+2*sqrt((4-aa)/3*(1+b*b*(aa/4+.6)))+2*u*(1+b*b*(R*R/4+.6/t**2))/(3*t*t))-u*b/(3*t*t))
        edge=sqrt(R*R-h*h)
        ang=asin(h/R)
        n=110
        sites=[-a+sig*R*cmath.exp(1j*ang*i/n) for sig in (1,-1) for i in range(n+1)]
        if edge>0:sites.extend(-a+1j*h+edge*i/n for i in range(-n,n+1))
        for w in sites:
            fac=(abs(w)/L)**4
            places.append((w+a))
            data.append((fac,*[fac*(w**j-(-r)**j)*scale[j-1] for j in range(1,5)]))
        ends.append(len(data))
    H=[[float(i==j) for j in range(4)] for i in range(4)]
    best=inf
    for it in range(240):
        A,B,C,D=y
        vals=[x+b*A+c*B+d*C+e*D for x,b,c,d,e in data]
        idx=max(range(len(vals)),key=lambda i:abs(vals[i]))
        v=vals[idx]
        if abs(v)<best:
            best=abs(v)
            co=[z*b for z,b in zip(scale,y)]
            init=1-sum(z*(-r)**j for j,z in enumerate(co,1))
            saved=[round(z*1e8/init) for z in co]
        if abs(v)<.992:break
        g=[(q*v.conjugate()).real for q in data[idx][1:]]
        hd=[sum(a*b for a,b in zip(h,g)) for h in H]
        norm=sqrt(sum(a*b for a,b in zip(hd,g)))
        for i in range(4):
            y[i]-=hd[i]/(5*norm)
            for j in range(4):
                H[i][j]=(H[i][j]-2*hd[i]*hd[j]/(5*norm**2))*16/15
    print(a,best,it,saved,flush=True)
    B=[1]+[s/1e8 for s in saved]
    M=sum(b*(-r)**i for i,b in enumerate(B))
    y=[b/M/z for b,z in zip(B[1:],scale)]
    A,B,C,D=y
    vals=[abs(x+b*A+c*B+d*C+e*D) for x,b,c,d,e in data]
    print([round(max(vals[u:v]),5) for u,v in zip(ends,ends[1:])])
for a in argv[3:]:
    project(float(a))
