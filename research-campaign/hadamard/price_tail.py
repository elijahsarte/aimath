"""OpenAI Codex. Factor out arbitrary disjoint cubic components."""
from price_extend import visit,run,Counter
from price_unique import determinant,isqrt
from functools import cache

def factor(n,edges):
    m=[[24*int(i==j) for j in range(n)] for i in range(n)]
    for i,j in edges:
        m[i][j]=m[j][i]=4
    last=1
    for k in range(n):
        pivot=m[k][k]
        assert pivot>0
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                m[i][j],r=divmod(pivot*m[i][j]-m[i][k]*m[j][k],last)
                assert not r
        last=pivot
    return last

@cache
def tails(n):
    if n==0:return {1:()}
    if n<4:return {}
    assert n%2==0
    leaves=[]
    # No spectral pruning in the separate cubic enumeration.
    assert visit([3]*n,[],None,Counter(),collect=leaves,exhaust=True)
    result={}
    for edges in leaves:
        assert len(edges)==len(set(tuple(sorted(e)) for e in edges))==3*n//2
        assert all(i!=j and 0<=i<n and 0<=j<n for i,j in edges)
        assert all(sum(i in e for e in edges)==3 for i in range(n))
        result[factor(n,edges)]=edges
    print('cubic',n,len(leaves),len(result),flush=True)
    return result

def screen(c,t,reject=None,**options):
    stats=Counter()
    squares=set()
    def complete(a,d,edges):
        active=[i for i,x in enumerate(d) if x]
        n=len(active)
        assert n%2==0 and all(a[i]==d[i]==3 for i in active)
        stats[n]+=1
        if n==0 and reject is not None and reject(edges):return True
        factors=tails(n)
        if not factors:return True
        def join(tail):
            return edges+[(active[i],active[j]) for i,j in tail]
        ref=next(iter(factors))
        base=determinant(join(factors[ref]))
        for f,w in factors.items():
            value,r=divmod(base*f,ref)
            assert not r and value>0
            if isqrt(value)**2==value:
                assert determinant(join(w))==value
                squares.add(value)
        return True
    assert run(c,t,exhaust=True,tail=complete,**options)[0]
    print(c,t,stats,len(squares),flush=True)
    return squares

if __name__=='__main__':
    assert __debug__
    assert not screen((0,4,3,14),9675000)
    assert not screen((1,3,2,15),9704000)
    assert not screen((1,3,2,15),9705000)
    assert not screen((1,3,2,15),9706000)
