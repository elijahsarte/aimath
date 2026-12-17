"""OpenAI Codex. Quotient diameter estimates and exact cancellation at sparse harmonics."""
from projection_error import times,plus,norm,comb,Q,combinations_with_replacement


def complete(nodes,t):
    h=[(1,0)]+[(0,0)]*t
    for x in nodes:
        for i in range(1,t+1):
            h[i]=plus(h[i],times(x,h[i-1]))
    return h


def minus(x,y):
    return x[0]-y[0],x[1]-y[1]


def check(nodes):
    n=len(nodes)
    d,i,j=max((norm(minus(x,y)),i,j) for i,x in enumerate(nodes)
                                      for j,y in enumerate(nodes))
    if not d:
        return 0
    a=complete(nodes,16)
    b=complete(nodes[:j]+nodes[j+1:],16)
    c=complete(nodes[:i]+nodes[i+1:],16)
    x,y=nodes[i],nodes[j]
    for k,z in enumerate(a):
        assert times(minus(x,y),z)==minus(times(x,b[k]),times(y,c[k]))
        assert d*norm(z)<=4*comb(n+k-2,k)**2
    return len(a)


def margins():
    count=0
    for n in range(2,62,2):
        for t in range(1,61):
            H=comb(n+t-1,t-1)
            assert H==sum(l*comb(n+t-l-2,t-l) for l in range(1,t+1))
            if t>=3:
                assert Q(n,n+1)*(H-n-1)+Q(n,2)>=Q(H,2)
            count+=1
    return count


def sparse():
    frequencies={1:Q(1)}
    for j in range(1,41):
        frequencies[4**j]=Q(1,40*j*j)
    for j in range(1,41):
        n=4**j
        assert n+2 not in frequencies
        assert n*frequencies[n]/2==Q(n,80*j*j)
    assert sum(list(frequencies.values())[1:])*10<Q(1,2)


if __name__=='__main__':
    assert __debug__
    count=0
    for p in range(1,7):
        for nodes in combinations_with_replacement([(1,0),(0,1),(-1,0),(0,-1)],2*p):
            count+=check(nodes)
    sparse()
    print(count,'diameter comparisons,',margins(),'quotient budgets and 40 sparse checks passed')
