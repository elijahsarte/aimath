from separated_sixteen import rows
from math import *
s=open('.search33a.py').read().split("if __name__")[0].replace('r=1/W+.001','r=1/W')
s=s.replace('    val=max','    R=rr[t]\n    val=max')
s=s.replace('        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)', '''        h=min(R,sqrt(8*(1+t**-2)/3-a*a))
        edge=sqrt(max(0,R**2-h**2))
        ang=asin(h/R)
        if i<=n//3: w=-a+R*cmath.exp(1j*ang*i/(n//3))
        elif i<=2*n//3:w=-a+1j*h+edge*(3-6*i/n)
        else: w=-a-R*cmath.exp(-1j*ang*(n-i)/(n-2*n//3))''')
exec(s)
rr={float(t):float(r) for t,r,l in rows}
T=tuple(rr)
cuts=(0,.04,.128,.17,.24,.322,.43,.535,.63,.72,.79,.83,.86,.88,.905,.93)
if __name__=='__main__':
 for a in [1.4,1.9,1.95,1.98,1.7,1.5,1.3,1.25,1.2,1.8,1.6,2]:
    print(a,LP(a,4,.491,.491,u=.69,n=96,T=T,cuts=cuts),flush=True)
