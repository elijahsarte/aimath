exec(open(".trial35.py").read().split("if __name__")[0])
from math import *
import cmath
def check(a):
    j=min(int(10*a),19)
    B=[1]+[(x+(10*a-j)*(y-x))/1e8 for x,y in zip(proposals[j],proposals[j+1])]
    def value(w):return abs(sum(c*w**i for i,c in enumerate(B)))
    M=value(-.8586)-.00001
    costs=[]
    for k,(t,R,L) in enumerate(rows):
        t,R,L=map(float,(t,R,L))
        h=min(R,sqrt(8*(1+t**-2)/3-a*a))
        edge=sqrt(R**2-h**2)
        ang=asin(h/R)
        n=65
        sites=[-a+sig*R*cmath.exp(1j*ang*i/n) for sig in (1,-1) for i in range(n+1)]
        if edge>0:sites.extend(-a+1j*h+edge*i/n for i in range(-n,n+1))
        costs.append((round(max(abs(w)**4*value(w) for w in sites)/(L**4*M),5),k))
    return max(costs)
for i in range(125,201):
    print(i,check(i/100))
