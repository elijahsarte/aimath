from separated_sixteen import proposals,knots
exec(open(".prices35.py").read())
import separated_sixteen as prev
rows=[(float(t),float(r),float(s.split(chr(34))[1].split()[-1])) for (t,r,l),s in zip(prev.rows,data)]
from math import *
import cmath
def check(a):
    j=max(k for k in knots if k<=100*a);h=min([k for k in knots if k>100*a] or [201]);knots[201]=knots[200]
    B=[1]+[(x+(100*a-j)/(h-j)*(y-x))/1e8 for x,y in zip(knots[j],knots[h])]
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
for x in open('.supp35dout'):
  k=round(float(x.split()[0])*100)
  if k!=197:knots[k]=tuple(ast.literal_eval(x[x.index('['):x.index(']')+1])[1:])
del knots[197]
for i in range(190,201):
    print(i,check(i/100))
