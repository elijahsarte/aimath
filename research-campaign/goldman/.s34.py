from math import *
import cmath
exec(open('.opt33.py').read().split('TT=')[0])
for a in (1.5,1.6,1.7,1.8,1.9,2):
 coef=eval(open('.ang33out').readlines()[round(10*a)].split('[')[1].split(']')[0]) if a<1.8 else (1e8,60560340,14448050,1407644,24890)
 alpha=.485;delta=.485;u=.73;W=u*(1+u);r=.793;beta=(1+u)/u
 cuts=(0,.085,.16,.31,.56,.76,.886,.97);T=(.9999,.74,.56,.38,.22,.105,.04)
 for idx,t in enumerate(T):
    R=bound(t)
    v=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in cuts[idx:idx+2])
    def cost(w):
        return v+alpha*log(abs(w))+delta/4*log(abs(sum(c*w**j for j,c in enumerate(coef))/sum(c*(-r)**j for j,c in enumerate(coef))))
    h=min(R,sqrt(8*(1+t**-2)/3-a*a))
    m=sqrt(max(0,R*R-h*h)); WN=[-a+R*cmath.exp(1j*pi*i/500) for i in range(501) if sin(pi*i/500)*R<h]+[-a+1j*h+m*i/250 for i in range(-250,251)]
    print(a,t,round(max(map(cost,WN)),6))
