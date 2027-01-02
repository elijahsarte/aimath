"""OpenAI Codex. Exact checks for the quarter-dispersion allowance."""
from projection_error import norm, plus, times, Q, comb, combinations_with_replacement


def loss(n,l):
    l=min(l,n-l)
    if not l:
        return Q(0)
    if l==1:
        return Q(1,2)
    return Q(n,2*(n-1))*(Q(10,7) if n>=10 and l>=4 else 1)


def check(nodes):
    n=len(nodes)
    e=[(1,0)]+[(0,0)]*n
    h=[(1,0)]+[(0,0)]*12
    for x in nodes:
        for j in range(n,0,-1):
            e[j]=plus(e[j],times(x,e[j-1]))
        for j in range(1,len(h)):
            h[j]=plus(h[j],times(x,h[j-1]))
    d=1-Q(norm(e[1]),n*n)
    for j in range(n+1):
        assert norm(e[j])<=(comb(n,j)*(1-d*loss(n,j)))**2
    for j in range(2,len(h)):
        assert norm(h[j])<=(comb(n+j-1,j)*(1-n*d/(n+1)))**2
    for j in range(n//2):
        # L_j(t=2) = e_{j+1} e_1 - e_{j+2}.
        a,b=e[j+2]
        val=plus(times(e[j+1],e[1]),(-a,-b))
        cap=comb(n,j+1)*n-comb(n,j+2)-d*comb(n,j)
        assert norm(val)<=cap**2
    return d,e


def run():
    count=0
    for p in range(1,7):
        for nodes in combinations_with_replacement([(1,0),(-1,0),(0,1),(0,-1)],2*p):
            check(nodes)
            count+=1
    d,e=check([(1,0),(-1,0)]*2)
    assert d==1 and norm(e[2])==4
    margins=0
    for p in range(1,101):
        n=2*p
        assert comb(n+1,2)*(Q(n,n+1)-Q(1,2))>=Q(1,2)
        for j in range(p):
            gain=Q(n-j,j+1)*loss(n,j+1)
            if j:
                gain+=Q(j,n-j+1)*loss(n,j-1)
            assert gain>=1
            if p>=2:
                assert (n-j)*(n-j-1)>=2*(j+2)
            margins+=1
    print(count,'node checks and',margins,'margins passed')


if __name__=='__main__':
    assert __debug__
    run()
