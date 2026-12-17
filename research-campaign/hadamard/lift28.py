"""OpenAI Codex — coupled 28-edge tests."""
from collision import cross,solve,Counter,product
from functools import lru_cache

def frames(data):
    T,s,L=data
    n=len(s)
    def act(a):
        return tuple(sum(x*y for x,y in zip(row,a))//t for row,t in zip(L,s))
    one=(1,)*n
    center=(0,)*(n-1)+(1,)
    x=(1,)*len(T)+(-1,)*(n-len(T))
    r=(3,)*(n-1)+(7,)
    u=(1,)*(n-1)+(2,)
    deg=act(one)
    N=act(center)
    # Z^T 1_A, e_A, x_A, d_A, N_A
    A=(one,center,x,deg,N)
    B=(r,x,tuple(24*y-1+4*z for y,z in zip(center,N)),
       tuple(23*y-24+4*z-d for y,z,d in zip(u,act(u),deg)),
       tuple(y+z-2 for y,z in zip(act(x),u)))
    return A,B

@lru_cache(None)
def options(A,s):
    out={}
    for z in product(*(range(-t,t+1,2) for t in s)):
        if sum(z) not in [3,7]:continue
        tag=tuple(sum(t*x for t,x in zip(a,z)) for a in A)
        out.setdefault(tag,[]).append(z)
    return out


def check(a,b):
    T,s,L=a
    A,Aout=frames(a)
    B,Bout=frames(b)
    table=options(A,tuple(s))
    G=[[4*L[i][j]-t*v+24*t*(i==j) for j,v in enumerate(s)] for i,t in enumerate(s)]
    inv=[]
    for i in range(len(s)):
        f,N=solve(G,[int(i==j) for j in range(len(s))])
        inv.append(f)
    def ok(z):
        w=[sum(i*j for i,j in zip(row,z)) for row in inv]
        return sum(i*j for i,j in zip(w,z))<=N
    cols=[]
    for j,v in enumerate(b[1]):
        tag=tuple(row[j] for row in Bout)
        choices=[z for z in table.get(tag,[]) if ok(z)]
        if not choices:return
        cols.append(choices)
    return cols


if __name__=='__main__':
    for i,(a,b) in enumerate(cross()):
        o=check(a,b)
        if o:print(i,tuple(map(len,o)))
