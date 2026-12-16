"""Find exact integer trace shifts by averaging minimizing attachments."""
from wedge_shift import cores, blocks, det, minor, RECORD, ceiling
from itertools import product

def cap(key,A):
    n=len(A)
    B=[[a-1 for a in row] for row in A]
    D,d=det(A),det(B)
    assert all(det([row[:k] for row in M[:k]])>0 for M in (A,B) for k in range(1,n+1))
    T=[[(-1)**(i+j)*det(minor(B,i,j)) for j in range(n)] for i in range(n)]
    def q(x):
        return sum(a*b*T[i][j] for i,a in enumerate(x) for j,b in enumerate(x))
    allowed=list(product((-1,3),repeat=n))
    allowed.extend(y for y in product((-1,3),(-1,3),(-5,),*([(-1,3)]*(n-3)))
                   if y[:2]==(-1,-1) or (n==5 and key[0]==(-1,-1)))
    choices=[(q(y),[sum(a*b for a,b in zip(y,row)) for row in T],y) for y in allowed]
    unit=sum(map(sum,T))
    def trial(a,b):
        x=[0]*n
        for t in range(1,101):
            z=(b-a)*t
            r=[-a*u for u in x]
            price,v,y=min(choices,key=lambda c:c[0]*z-2*sum(i*j for i,j in zip(c[1],r)))
            x=[u+w for u,w in zip(x,y)]
        return q([z*u-v for u,v in zip(y,r)]),q(r)+z*z*unit,z*z
    tests=[trial(3,5),trial(69,112),trial(5,8),trial(7,12),trial(4,7)]
    m=23-n
    bound=D*blocks(m-4)[0][0]
    for k in (m-2,m):
        bound*=400
        for h,w,p in blocks(k):
            if h*D<=bound: break
            loss=max((w*u-v)/z for u,v,z in tests)
            bound=max(bound,h*d*max(0,1-loss/(n*d))**n)
    return bound


def stars():
    for edges in range(4):
        a,b,c=[3 if i<edges else -1 for i in range(3)]
        yield ((-1,-1),edges),[
            [23,7,-1,-1,-1,-1],
            [7,23,-1,-1,-1,-1],
            [-1,-1,23,-5,-5,-5],
            [-1,-1,-5,23,a,b],
            [-1,-1,-5,a,23,c],
            [-1,-1,-5,b,c,23]]


def verify():
    wedges=[(key,A) for key,A in cores() if key[-1]!=-5]
    assert len(wedges)==18
    for key,A in wedges:
        value=cap(key,A)
        assert (value>=RECORD**2)==(key[:3]==((-1,-1),)*3)
        print(key,ceiling(value),value<RECORD**2)
    for key,A in stars():
        value=cap(key,A)
        assert (value<RECORD**2)==(key[1]==3)
        print(key,ceiling(value),value<RECORD**2)


if __name__=='__main__':
    verify()
