"""OpenAI Codex. Degree-type compression on the opposite axis at 27 edges."""
from shape_four import patterns, solve
from collections import Counter
from functools import lru_cache

profiles=[(2,2,7,11,0,1),(3,1,6,12,0,1),(3,2,6,10,0,2),
          (3,1,5,13,1,0),(4,0,4,14,1,0),(4,1,4,12,1,1)]


def label(d):return d%2-1


def compression(D,L):
    G=[[4*L[i][j]-a*b+(24*a+(a==0))*(i==j)for j,b in enumerate(D)]for i,a in enumerate(D)]
    rhs=[a*(4*label(i)-1)for i,a in enumerate(D)]
    x,N=solve(G,rhs)
    delta=23*N-sum(a*b for a,b in zip(rhs,x))
    if delta<0:return False
    lo=hi=0
    for i,t in enumerate(D):
        if not i or not t:continue
        stubs=sorted(c for c,n in zip(x,L[i])for _ in range(n))
        tot=sum(stubs)
        assert len(stubs)==t*i
        top=sum(sum(stubs[j:j+i])**2 for j in range(0,len(stubs),i))
        if i==1:bottom=top
        elif i==2:bottom=sum((stubs[j]+stubs[-j-1])**2 for j in range(t))
        else:bottom=(tot**2+t-1)//t
        lo+=16*(bottom*t-tot**2)*232792560//(t*(24+4*i))
        hi+=-(-16*(top*t-tot**2)*232792560//(t*(24-4*i)))
    return lo<=232792560*delta*N<=hi


def signature(D,L):
    # (squared norm of opposite degrees, x², d.x)
    def dot(f,g):
        return sum(a*f(i)*g(j)for i,r in enumerate(L) for j,a in enumerate(r))
    ident=lambda i:i
    P=sum(i*label(i)*n for i,n in enumerate(D))
    return (126+4*dot(label,label)-2*P,
            24*sum(i*i*n for i,n in enumerate(D))-54**2+4*dot(ident,ident),
            23*P+9*54+4*dot(label,ident)-sum(i*i*n for i,n in enumerate(D)))


@lru_cache(None)
def index(D):
    C=Counter()
    for pattern in patterns([(t,i,0,0)for i,t in enumerate(D)]):
        L=[[0]*len(D) for _ in D]
        for i,j,a in pattern:
            L[i][j]+=a;L[j][i]+=a
        sig=signature(D,L)
        energy=sum(i*label(i)*n for i,n in enumerate(D))
        if sig[0]!=142+2*(20+energy):continue
        if compression(D,L):C[sig]+=1
    return C

def row_signature(K,g):
    d=[K[i][4]for i,r,_ in g]
    x=[23*K[i][3]+9+4*sum(K[j][3]for j in r)-K[i][4]for i,r,_ in g]
    return sum(y*y for y in d),sum(y*y for y in x),sum(a*b for a,b in zip(d,x))


def compatible(K,g,w):
    counts=Counter(i for i,_ in w)
    D=tuple(counts[i]for i in range(6))
    assert D in profiles and sum(D)==23
    return row_signature(K,g) in index(D)

if __name__=='__main__':
    for D in profiles:
        C=index(D)
        print(D,len(C),sum(C.values()),flush=True)
