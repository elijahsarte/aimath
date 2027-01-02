"""Exploratory lifted strip angular mass, floating arithmetic only."""
from strip_line import exp,pi,n,C,sqrt,step,ctr
rho=(C-sqrt(C*C-4))/2
m=C-sqrt(C*C-1)
T=abs((rho*exp(1j*pi/3)-m)/(1-rho*m*exp(1j*pi/3)))
from math import log
def edge(V):
    z,s,o=V
    p=(-s*(-1)**o)%3
    L=z/n**p
    Z=(L-m)/(1-m*L)
    total=0
    for i in range(100):
        a=1j*T*((i+.5)/50-1)
        total+=log(abs((a-Z)/(1-a*Z.conjugate())))*(1/(a-Z)+Z.conjugate()/(1-a*Z.conjugate())).real
    return total*T/(100*pi)
def mass(path):
    V=(0,0,0)
    for j in path:
        V=step(V,int(j))
    e=edge(V)
    for i in range(2):
        W=V
        for j in range(14):
            W=step(W,ctr(W)[i])
            e+=edge(W)
    print(path,e,6*e)
    return e
if __name__=='__main__':
 print(rho,m,T)
 print(sum(mass(p) for p in ('12','202','0101','021','1020','1201','2120'))*6)
