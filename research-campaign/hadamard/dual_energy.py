"""Dual-column minimum energy using parity and the incidence intertwining identity."""
from dual_cut import N,gram,weights,witness,dual_value
from itertools import combinations

def energy(A,x,b,Q):
    v=(sum(x)+1)//4
    m=sum(map(sum,A))//2
    total=price=0
    steps=[]
    for row,t in zip(A,x):
        center=v-sum(y*z for y,z in zip(row,x))
        ys=sorted(t*u for u in range(-5,7)
                  if (u-sum(row)-m)%2==0 and 2*abs(center-u)<=Q+b)
        if not ys:
            return None
        total+=ys[0]
        f=[2*y*y-t*y for y in ys]
        price+=f[0]
        steps.extend(d-c for c,d in zip(f,f[1:]))
    delta=b+v-total
    if delta%2 or not 0<=delta<=2*len(steps): return None
    return price+sum(sorted(steps)[:delta//2])

def verify(X):
    Z=list(zip(*X))
    A=weights(gram(X))
    B=weights(gram(Z))
    h=sum(map(sum,B))//2
    for x,row in zip(Z,B):
        price=energy(A,x,sum(row),dual_value(x,A))
        assert price is not None and price<=h
    if any(w not in (0,1) for row in B for w in row):
        return
    tests=blocked=0
    for x in Z:
        for i,j in combinations(range(N),2):
            y=list(x)
            y[i]*=-1
            y[j]*=-1
            d=dual_value(y,A)
            if not 0<=d<N: continue
            tests+=1
            p=energy(A,y,d,d)
            if p is None or p>h: blocked+=1
    print('binary two-flip perturbations passing degree',tests,'excluded by energy',blocked)

if __name__=='__main__':
    X=witness()
    verify(X)
    verify(list(zip(*X)))
