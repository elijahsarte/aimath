"""Localized excess cost for tensor comparisons at strip crossings."""
from strip_cover import labels,paths,Q
from strip_simpson import edge,integral
from strip_width import verify,product
from strip_tensor import strip

L=[0,318075,139144,50654,39851,21318,9030,8245]
U=[0,-14576537,-6260168,-3961763,-2527972,-979986,-503198,-778173]
M=[0,73700460,33707327,22458936,11960125,5070307,2395557,3603946]
R=Q('.7501')
H=R-Q('.5')
K=Q('.500012')

def incidence(order=256):
    rec={}
    lab=labels(rec)
    totals={}
    for key,a in lab.items():
        if sum(map(len,a))<2:continue
        assert len(rec[key])==sum(map(len,a)) and all(len(u)<=1 for u in a)
        p=tuple(next(iter(u),0) for u in a)
        masses=[]
        for j,r,V in rec[key]:
            b=sum(edge(V,l,order)[1] for l in range(3))/Q('6.283185307179')
            assert b>0
            masses.append(b)
        totals[p]=totals.get(p,0)+max(masses)
    return totals

def excesses(weights):
    patterns=set()
    for a in labels().values():
        patterns.update(product(*(u|{0} for u in a)))
    assert len(patterns)==106
    assert all(tuple(j if i==a else 0 for i in range(3)) in patterns
               for a in range(3) for j in range(-7,8))
    excess={}
    for p in patterns:
        s=tuple(Q(weights[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
        h=(H,)*3
        _,top=verify(s,R,None,h,R)
        q=sum(t*t for t in s)
        e=Q(0)
        if sum(bool(t) for t in s)>=2:
            # A float proposes a fee. The rational PSD check proves it.
            e=Q(max(0,int(10**14*(top-float(K*q)))+2),10**14)
        verify(s,R,((K+e/q if q else K),)*3,h,R)
        excess[p]=e
    return excess

def price(weights,masses):
    a=Q(max(weights),10**6)
    assert 3*(a+R*a*a)<Q('.012')
    fees=excesses(weights)
    cost=0
    for p,mass in masses.items():
        f=max(fees[t] for t in product(*({0,j} for j in p)))
        cost+=f*mass
    gain=0
    for i,p in enumerate(paths,1):
        u=Q(weights[i],10**6)
        gain+=6*((u+R*u**3)*L[i]+u**2*(H*U[i]-K*M[i]))/10**9
    gain-=cost
    upper=Q('.471861653452682')/(1+gain)
    print(float(cost),float(gain),float(upper),flush=True)
    return gain,upper

W=[0,3863,3777,1377,0,1983,3411,0]
if __name__=='__main__':
    assert __debug__
    gain,upper=price(W,incidence())
    assert gain>Q(".00000572559089") and upper<Q(".471858951782")
    for i,p in enumerate(paths,1):
        if not W[i]:continue
        l,r=strip(list(map(int,p)))
        assert l>Q(L[i],10**9) and r>Q(U[i],10**9)
        assert integral(p)[1]<Q(M[i],10**9)
