"""Reverse cloning using class swaps and a partial Cauchy test."""
from reverse import groups,N,LIMIT


def equivalent(G,p,q):
    return len(p)==len(q) and all(i in p or i in q or G[p[0]][i]==G[q[0]][i]
                                  for i in range(N))


def predecessors(G,V,allowed,A):
    n=len(allowed[0])
    exterior=groups(G,n)
    for idx,group in enumerate(exterior):
        if len(group)<2 or any(equivalent(G,p,group) for p in exterior[:idx]):
            continue
        v,u=group[:2]
        gamma=A[v][v]
        assert V>20*gamma
        room=(V-LIMIT)*V
        den=4*(V-20*gamma)
        max_f=(5*room)//den
        if V>23*max_f:
            continue
        parts=[[i for i in p if i!=u and i!=v] for p in exterior]
        parts=sorted([p for p in parts if p],key=len,reverse=True)
        before=[next((j for j in reversed(range(k)) if equivalent(G,parts[j],p)),None)
                for k,p in enumerate(parts)]
        delta=[0]*N
        def visit(start,e,f,norm,cost):
            if 0<f<=max_f and den*f+80*e*e<=5*room:
                loss=16*gamma*f-8*e*V-16*e*e
                if loss<=room and (40*gamma-V)*f>=10*e*(V+4*e):
                    assert loss>0 and loss%V==0
                    new=[row[:] for row in G]
                    for i,z in enumerate(delta):
                        new[i][v]=new[v][i]=G[i][v]+4*z
                    yield new,V-loss//V
            for j in range(start,len(parts)):
                p=parts[j]
                top=len(p)
                if before[j] is not None:
                    top=sum(map(abs,(delta[h] for h in parts[before[j]])))
                    if not top:
                        continue
                i=p[0]
                sign=(1-G[i][v])//2
                b=A[i][i]
                c=A[i][p[-1]]
                inc=sign*sum(a*z for a,z in zip(A[i],delta) if z)
                inner=sign*sum(a*z for a,z in zip(G[i],delta) if z)
                for count in range(1,top+1):
                    delta[p[count-1]]=sign
                    newnorm=norm+count
                    newcost=cost+count*(20+3*count+2*inner)
                    if V*newnorm*newnorm<=max_f*newcost:
                        yield from visit(j+1,e+count*sign*A[v][i],
                                         f+count*(b+(count-1)*c+2*inc),newnorm,newcost)
                for i in p[:top]:
                    delta[i]=0
        for x in allowed:
            delta[:n]=[(a-b)//4 for a,b in zip(x,G[v][:n])]
            norm=sum(z*z for z in delta[:n])
            cost=sum(delta[i]*delta[j]*G[i][j] for i in range(n) for j in range(n))
            if V*norm*norm>max_f*cost:
                continue
            e=sum(a*z for a,z in zip(A[v],delta) if z)
            f=sum(delta[i]*delta[j]*A[i][j] for i in range(n) for j in range(n))
            yield from visit(0,e,f,norm,cost)
