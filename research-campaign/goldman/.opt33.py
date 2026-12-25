from math import *
import cmath
exec(open('.search33a.py').read().split('if __name__')[0].replace('range(35)','range(46)'))
def bound(t):
    Z=1/t;S=-log(1-t*t);l=Z+t;R=min(2*Z,Z+sqrt(S))
    for _ in range(40):
        v=(l+R)/2
        if (v-Z)**2+.5*(v*v-Z*Z-2)**2<S:l=v
        else:R=v
    return R
TT=(.9999,.85,.82,.8,.78,.76,.74,.72,.7,.67,.64,.6,.56,.52,.48,.44,.4,.36,.32,.28,.25,.22,.195,.17,.15,.13,.11,.095,.08,.065,.055,.045,.035,.025,.015,.01,.005)
def optimize(a,d,alpha,delta,u=.73,n=25,it=4):
 T=(.9999,.74,.56,.38,.22,.105,.04);cuts=(0,.085,.16,.31,.56,.76,.886)
 W=u*(1+u);r=1/W+.001;beta=(1+u)/u
 for itn in range(it):
    vv,coef=LP(a,d,alpha,delta,u,cuts,T,n)
    curve=[]
    for t in TT:
        R=bound(t)+.001
        def cost(w):
            return log(beta/4)+alpha*log(W*abs(w))+delta/d*log(abs(sum(c*w**j for j,c in enumerate(coef))/sum(c*(-r)**j for j,c in enumerate(coef))))
        curve.append((t, max(cost(-a+R*cmath.exp(1j*pi*i/n)) for i in range(n+1))))
    ss=[(min((v+s*log(t),t) for t,v in curve),s) for s in [i/1000 for i in range(round((alpha+delta)*1000)+1)]]
    T=[];cuts=[]
    for (_,t),s in ss:
        if not T or t!=T[-1]: T.append(t);cuts.append(s)
    print(d,alpha,delta,vv,max((v+(1+s)*log(1+s)+(1-s)*log(1-s),t,s) for (v,t),s in ss),coef)
 print(T,cuts)
if __name__=='__main__':
 for d in (4,5,6):
    optimize(2,d,.49,.45)
