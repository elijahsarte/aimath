"""OpenAI Codex. Charge the isolated low eigenvalue in the quartic log bound."""
import triangle34 as tr
from fractions import Fraction as Q
from itertools import product

def bound(S,P,t,four,a,b):
    M=Q(23,40)
    x=t/24-1
    assert -1<x<a<b<M
    # For exact Hermite data (1+z)h'(z)-1 has roots a,b and
    # a third root in each of (a,b), (b,M), by Rolle.
    n=23
    moments=(n,Q(-n,24),Q(529+480,24**2),
       Q(-48*S+24*23*30-23**3,24**3),
       Q(256*(2*S-60+8*four)-256*P+64*23*S+32*60**2-32*23**2*30+23**4,24**4))
    old=tr.a,tr.b
    try:
        tr.a,tr.b=a,b
        floors=[]
        end=tr.log_bounds(1+x)[1]
        for args in product(*(tr.log_bounds(1+y) for y in (a,b,M))):
            c=tr.polynomial(*args,M)
            hi=sum(k*(v-x**i) for i,(k,v) in enumerate(zip(c,moments)))+end
            floors.append((tr.goal-hi)*36/c[3])
        return min(floors)
    finally:
        tr.a,tr.b=old

def compressed(S,P):
    v=S-Q(3600,23)
    A=Q(263,23)
    C=24+4*(P-Q(120,23)*S+Q(60**3,529))/v
    B=16*v/23
    for i in range(11435,0,-1):
        t=Q(i,1000)
        if (A-t)*(C-t)>B:
            u=t+Q(1,1000)
            assert (A-u)*(C-u)<=B
            return u
    raise ValueError()

def check():
    for S,P,minimum in ((174,528,4),(178,546,5)):
        for drop,f in ((0,0),(0,1),(0,2),(0,3),(6,0),(10,0),(16,0)):
            t=compressed(S,P-drop)
            floor=bound(S,P-drop,t,f,Q(-28,100),Q(19,100))
            assert floor>minimum-1
            if f>=minimum-2 or drop>=(10 if S==174 else 16):
                assert floor>minimum
            print(S,P-drop,f,t,float(floor))
        for t in (Q(21,2),Q(10),Q(97,10)):
            floor=bound(S,P,t,0,Q(-25,100),Q(22,100))
            if S==174 or t<=10:assert floor>minimum
            print('low',S,t,float(floor))

if __name__=='__main__':
    assert __debug__
    check()
