"""Check low-valence lift budgets and moment examples exactly."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from lifting import D

def charges(p,k,j):
    return [sum((j-a+1)*D(p-1,k-i,a) for a in range(1,j+1))
            if i<=k else max(0,j+k-i+1) for i in range(3)]

def check():
    assert 2*7**2<10**2
    checks=0
    for j in range(1,101):
        for p in (2,3):
            for k in range(1,p):
                c,u,v=charges(p,k,j)
                assert c+2*u+v==D(p,k,j)
                if k==1:
                    assert u>=j*(j+1)*(j+5)//6
                    assert j==1 or u>=2*(j+1)
                else:
                    assert (u,v)==(5,4) if j==1 else u>=6*j+8
                checks+=1
    return checks

def moments():
    count=0
    for xs in combinations_with_replacement(range(-2,3),4):
        mu=Q(sum(xs),4)
        var=Q(sum(x*x for x in xs),4)-mu**2
        q=[Q(1),-mu,1-var]
        h=[Q(0)]*33
        for x in xs:
            a,b=1,x
            for i in range(len(h)):
                h[i]+=Q(a,4)
                a,b=b,x*b-a
        for j in range(1,31):
            for p in (2,3):
                if p==3 and var>2: continue
                for k in range(1,p):
                    residual=abs(sum(q[i]*h[j+k-i] for i in range(k+1)))
                    old=sum(abs(q[i])*sum(abs(h[j-a])*D(p-1,k-i,a)
                                for a in range(1,j+1)) for i in range(k+1))
                    assert residual+old<=D(p,k,j)
                    count+=1
    return count

if __name__=='__main__':
    print(check(),'budgets and',moments(),'discrete moment cases')
