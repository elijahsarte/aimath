from separated_fortynine import *
from math import *
import cmath
def calc(a,r=1/float(W)):
    j=max(k for k in knots if k<=100*a);h=min([k for k in knots if k>100*a] or [201]);knots[201]=knots[200]
    B=[1]+[(x+(100*a-j)/(h-j)*(y-x))/1e8 for x,y in zip(knots[j],knots[h])]
    def value(w):return abs(sum(c*w**i for i,c in enumerate(B)))
    M=value(-r)-.00001
    costs=[]
    for k,(t,R,L) in enumerate(rows):
        t,R,L=map(float,(t,R,L))
        h=min(R,sqrt(8*(1+t**-2)/3-a*a))
        edge=sqrt(R**2-h**2)
        ang=asin(h/R)
        n=80
        sites=[-a+sig*R*cmath.exp(1j*ang*i/n) for sig in (1,-1) for i in range(n+1)]
        if edge>0:sites.extend(-a+1j*h+edge*i/n for i in range(-n,n+1))
        costs.append((max(abs(w)**4*value(w) for w in sites)/M)**.25)
    return costs
def quality(ll,rate=.49,u=.69):
    vals = [ log((1+u)/u/4)+rate * log(u*(1+u)*l) for l in ll]
    ts=[log(t) for t,R,L in rows]
    ss=[(vals[i+1]-vals[i])/(ts[i]-ts[i+1]) for i in range(len(rows)-1)]
    def at(s): return min(v+s*t for v,t in zip(vals,ts))+(1+s)*log(1+s)+(1-s)*log(1-s)
    return [(round(at(s),6),i,round(s,5)) for i,s in enumerate([0]+ss+[2*rate]) if 0<=s<1]
if __name__=='__main__':
    aa=[calc(i/100) for i in range(201)]
    ll=list(map(max,zip(*aa)))
    print(ll)
    print(quality(ll))
    print(quality(ll,.491))
    print(sorted([(max(quality(l)),i) for i,l in enumerate(aa)],reverse=True)[:10])
