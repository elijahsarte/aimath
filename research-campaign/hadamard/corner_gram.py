"""OpenAI Codex. Test projected positivity after fixing exceptional columns."""
from corner_leaves import groups
from corner_transfer import both,Counter,stubs,pairs,lru_cache

def psd(M):
    # Division-free elimination. A zero diagonal forces a zero row.
    for i in range(len(M)):
        if M[i][i]<0:return False
        if not M[i][i]:
            if any(M[i][i:]):return False
            continue
        for j in range(i+1,len(M)):
            for k in range(j,len(M)):
                M[j][k]=M[j][k]*M[i][i]-M[i][k]*M[i][j]
    return True

@lru_cache(None)
def projected(exc,n,A,leaf,internal):
    t=[1]*5+[n,18-n]
    L=[[0]*7 for _ in t]
    for (a,b),e in zip(pairs,A):
        L[a][b]=L[b][a]=e
    for i,((s,d),a,k)in enumerate(zip(exc,stubs(A),leaf)):
        L[i][5]=L[5][i]=k
        L[i][6]=L[6][i]=d-a-k
    L[5][5]=internal
    L[5][6]=L[6][5]=n-internal-sum(leaf)
    L[6][6]=3*(18-n)-sum(L[6])
    assert min(min(row)for row in L)>=0
    assert sum(map(sum,L))==60
    z=tuple(4*s+3 for s,d in exc)+(3*n,3*(18-n))
    G=tuple(tuple(24*a*(i==j)-a*b+4*L[i][j]for j,b in enumerate(t))for i,a in enumerate(t))
    return G,z

@lru_cache(None)
def matrix(exc,c,X,B):
    T=[tuple(s*x for x in row)for row,(s,d)in zip(X,exc)]
    # Reconstruct each opposite exceptional column's leaf sum by its moments.
    a=[]
    b=[]
    for j,(s,d)in enumerate(c):
        ordinary=4*s+3-sum(row[j]for row in T)
        t=sum(e*c[u+v-j][0]for (u,v),e in zip(pairs,B)if j in (u,v))
        total=1+23*s+3*d+4*t-sum(row[j]*deg for row,(_,deg)in zip(T,exc))
        low=3*ordinary-total
        assert low%2==0
        a.append(low//2)
        b.append(ordinary-low//2)
    return tuple(T+[tuple(a),tuple(b)])

@lru_cache(None)
def viable(G,z,T):
    w=[a-sum(row)for a,row in zip(z,T)]
    M=[[18*(G[i][j]-sum(a*b for a,b in zip(u,v)))-w[i]*w[j]
        for j,v in enumerate(T)]for i,u in enumerate(T)]
    return psd(M)

@lru_cache(None)
def choices(exc,ordinary,dual,A):
    c=dual[0]
    return {matrix(exc,c,X,B)for X,B in {(x,b)for x,_,b,_ in both(exc,ordinary,dual,A)}}

def run():
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        n=o.count(1)
        assert labels[5:5+n]==(labels[5],)*n and labels[5+n]!=labels[5]
        h=sum(q.count(labels[5]) for q in row[5:5+n])
        hist[i,'before']+=int(bool(dual))
        valid=any(viable(*projected(exc,n,A,leaf,h),T)
               for A in graphs for w in dual for T in choices(exc,o,w,A))
        hist[i,'after']+=int(valid)
        if dual and not valid:
            from corner_leaves import test
            hist[i,'new']+=int(any(test(exc,o,w,A,leaf)for w in dual for A in graphs))
    print(hist,viable.cache_info())

if __name__=='__main__':run()
