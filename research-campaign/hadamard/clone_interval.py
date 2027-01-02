"""Cauchy bounds on every partial support in binary reverse cloning."""
from math import isqrt
from grouped import equivalent
from reverse import LIMIT,N,groups
def partial_predecessors(G,V,allowed,A,double_seven=False,*,twin_counts=None):
    n=len(allowed[0])
    exterior=groups(G,n)
    L = min(69,max(sum(abs(z+1) for z in row) for row in G))
    for pos,group in enumerate(exterior):
        if any(equivalent(G,p,group) for p in exterior[:pos]): continue
        if len(group)<2:
            continue
        v,u=group[:2]
        gamma=A[v][v]
        assert V>20*gamma
        room=(V-LIMIT)*V
        # Bound the number of changed entries by two Cauchy inequalities.
        max_changes=0
        for k in range(1,N-1):
            norm=L*k
            if double_seven:
                norm=min(norm,k*(20+3*k)+min(8*k*(k-1)//2,16))
            if 4*(V-20*gamma)*V*k*k<=5*room*norm:
                max_changes=k
        if not max_changes:
            continue
        parts=[[i for i in p if i!=u and i!=v] for p in exterior]
        def eligible(p):
            if not p: return False
            i=p[0]
            if G[i][v]==3: return True
            # A new 3 allows cloning i onto v, whose result is
            # independent of the changes to the row of v.
            return 40*V*gamma-400*(gamma*A[i][i]-A[v][i]**2)<=V*V
        def change(p):
            return A[v][p[0]]*((1-G[v][p[0]])//2)
        parts=sorted([p for p in parts if eligible(p)],key=lambda p:abs(change(p)),reverse=True)
        prior=[next((k for k in range(j) if equivalent(G,parts[k],p)),None)
               for j,p in enumerate(parts)]
        lower=[0]*(len(parts)+1)
        upper=lower[:]
        for j in reversed(range(len(parts))):
            step=len(parts[j])*change(parts[j])
            lower[j]=lower[j+1]+min(0,step)
            upper[j]=upper[j+1]+max(0,step)
        max_f=5*room//(4*(V-20*gamma))
        max_e=max(0,(40*gamma-V)*max_f//(10*V))
        min_e=(isqrt(LIMIT*V)-V)//4
        support=[4*(V-20*gamma)*V*k*k for k in range(max_changes+1)]
        delta=[0]*N
        def visit(start,left,e,f,norm,projection):
            if support[max_changes-left]>5*room*norm: return
            if e+upper[start]<min_e or e+lower[start]>max_e: return
            if norm and (V+4*(e+upper[start]))**2*norm < LIMIT*V*norm+16*gamma*V*(max_changes-left)**2:
                return
            if twin_counts is not None and norm:
                k=max_changes-left
                q=13*norm-projection**2
                assert k<=projection<=3*k and q>0
                twin_counts[0]+=1
                if 13*support[k]>5*room*q:
                    twin_counts[1]+=1
                    return
                if (V+4*(e+upper[start]))**2*q < LIMIT*V*q+208*gamma*V*k*k:
                    twin_counts[2]+=1
                    return
            if 0<f and 4*(V-20*gamma)*f+80*e*e<=5*room:
                loss=16*gamma*f-8*e*V-16*e*e
                if loss<=room and (40*gamma-V)*f>=10*e*(V+4*e):
                    assert loss>0 and loss%V==0
                    new=[row[:] for row in G]
                    for i,z in enumerate(delta):
                        new[i][v]=new[v][i]=G[i][v]+4*z
                    yield new,V-loss//V
            if not left:
                return
            for j in range(start,len(parts)):
                p=parts[j]
                i=p[0]
                top=min(len(p),left)
                if prior[j] is not None:
                    top=min(top,sum(abs(delta[t]) for t in parts[prior[j]]))
                    if not top: continue
                sign=(1-G[i][v])//2
                b=A[i][i]
                c=A[i][p[-1]]
                inc=sign*sum(a*z for a,z in zip(A[i],delta) if z)
                g=sign*sum(a*z for a,z in zip(G[i],delta) if z)
                for count in range(1,top+1):
                    delta[p[count-1]]=sign
                    yield from visit(j+1,left-count,e+count*sign*A[v][i],
                                     f+count*(b+(count-1)*c+2*inc),norm+count*(20+3*count+2*g),
                                     projection+count*(2-sign))
                for i in p[:top]:
                    delta[i]=0
        for x in allowed:
            delta[:n]=[(a-b)//4 for a,b in zip(x,G[v][:n])]
            changed=sum(z!=0 for z in delta)
            if changed>max_changes:
                continue
            e=sum(a*z for a,z in zip(A[v],delta) if z)
            f=sum(delta[i]*delta[j]*A[i][j] for i in range(n) for j in range(n))
            norm=sum(delta[i]*delta[j]*G[i][j] for i in range(n) for j in range(n))
            projection=-sum(G[v][i]*delta[i] for i in range(n))
            yield from visit(0,max_changes-changed,e,f,norm,projection)
