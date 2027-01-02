"""OpenAI Codex — dual square-degree constraints after star projection."""
from shape_four import cases,shapes,project
from functools import lru_cache
from collections import Counter
from one_four import range_dot

@lru_cache(None)
def dual_profiles(m,r,v,weighted):
    d,u=zip(*r)
    U=sum(u)
    V=sum(x*x for x in u)
    P=sum(i*j for i,j in r)
    S=23*V-U*U+4*weighted-2*P
    u=sorted(u)
    groups=sorted(Counter(v).items(),key=lambda a:a[1])
    allowed={z:tuple(b for b in range((m+z)%2,23,2)
                       if range_dot(u,z)[0]<=b+z<=range_dot(u,z)[1]) for z,k in groups}
    ordv=[z for z,k in groups for _ in range(k)]
    if any(not allowed[z] for z in ordv):
        return ()
    sizes = [(0,0,0,0,0,0)]*24
    for i in reversed(range(23)):
        z=ordv[i]
        a,b=allowed[z][0],allowed[z][-1]
        add=a,b,a*a,b*b,min(z*a,z*b),max(z*a,z*b)
        sizes[i]=tuple(x+y for x,y in zip(sizes[i+1],add))

    @lru_cache(None)
    def visit(i,t,p,s,last):
        n=23-i
        lo,hi,lo_s,hi_s,lo_p,hi_p=sizes[i]
        if not (lo<=t<=hi and lo_s<=s<=hi_s and lo_p<=p<=hi_p
                and n*s>=t*t and (t+s)%2==0):
            return ()
        if i==23:
            return ((),)
        z=ordv[i]
        mn,mx=min(ordv[i:]),max(ordv[i:])
        if not mn*t<=p<=mx*t:
            return ()
        bound=last if i and z==ordv[i-1] else 0
        return tuple(((z,b),)+tail for b in allowed[z] if bound<=b
                     for tail in visit(i+1,t-b,p-z*b,s-b*b,b))

    return visit(0,2*m,P,S,0)


def candidates():
    for case in cases():
        m,r,ix,qq,dd,b,vs=case
        for kinds,edges in shapes(*case,[0,0]):
            result=project(r,ix,kinds,edges)
            if result is None:continue
            K,L=result
            weighted=sum(K[i][3]*K[j][3]*x for i,row in enumerate(L) for j,x in enumerate(row))
            yield m,r,K,L,[w for v in vs for w in dual_profiles(m,tuple(r),v,weighted)]

if __name__=='__main__':
    A=Counter()
    B=Counter()
    C=Counter()
    for m,r,K,L,ws in candidates():
        A[m]+=1
        C[m]+=len(ws)
        if ws:B[m]+=1
    print(A,B,C)
    assert A=={27:169,28:44,25:34,34:5,33:3,29:2,35:2}
    assert C=={33:1419,35:984,27:339,25:58,28:44,34:37,29:30}
