"""OpenAI Codex — residual edge variance and exact graph-type counts."""
from residual_four import patterns
from one_four import survivors, star, refine, dual, Counter, lcm


def cases():
    for p,m,h,r,s,q,t in survivors():
        if m<=24 or m!=h: continue
        vs=list(dual(m,r))
        if not vs: continue
        for ix,qq,dd,b in star(m,r,s,q,t):
            if refine(qq,dd,b):
                yield m,r,ix,qq,dd,b,vs


def shapes(m,r,ix,qq,dd,b,vs,count):
    residual_edges=m-len(ix)
    w=lcm(*(v.denominator for v in qq))*residual_edges
    kinds=sorted((t,d,z,u,i) for (d,z,u,i),t in Counter((j,int(v*w),u,i) for j,v,(i,u) in zip(dd,qq,r) if j).items())
    t=sum(k*d*z for k,d,z,u,i in kinds)//residual_edges
    weights=[[(x[2]+y[2]-t)**2 for y in kinds] for x in kinds]
    upper=3*b*w*w
    den=upper.denominator
    num=upper.numerator
    for edges in patterns([row[:4] for row in kinds]):
        count[0]+=1
        g=4*sum(e*weights[i][j] for i,j,e in edges)
        if 3*g*den<num or g*den>num:continue
        count[1]+=1
        yield kinds,edges


def solve(mat, rhs):
    # Symmetric positive definite coefficient matrix.
    A=[row+[x] for row,x in zip(mat,rhs)]
    n=len(A)
    last=1
    for i in range(n):
        assert A[i][i]>0
        for j in range(i+1,n):
            h=A[j][i]
            for k in range(i+1,n+1):
                val=A[j][k]*A[i][i]-h*A[i][k]
                assert val%last==0
                A[j][k]=val//last
        last=A[i][i]
    x=[0]*n
    for i in reversed(range(n)):
        val=last*A[i][-1]-sum(A[i][k]*x[k] for k in range(i+1,n))
        assert val%A[i][i]==0
        x[i]=val//A[i][i]
    return x,last

def project(r,ix,kinds,edges):
    # Add zero residual degrees and the center.
    zero=Counter(r[i] for i in range(22) if r[i][0]==(i in ix))
    K=kinds+[(t,0,0,u,i) for (i,u),t in zero.items()]+[(1,0,0,r[-1][1],r[-1][0])]
    n=len(K)
    L=[[0]*n for _ in K]
    for i,j,e in edges:
        L[i][j]+=e
        L[j][i]+=e
    for i,(t,d,z,u,deg) in enumerate(K[:-1]):
        L[i][-1]=L[-1][i]=t*(deg-d)
    assert all(sum(row)==t*deg for row,(t,d,z,u,deg) in zip(L,K))
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K)] for i,(t,*_) in enumerate(K)]
    rhs=[t*(4*u-1) for t,d,z,u,deg in K]
    x,N=solve(G,rhs)
    delta=23*N-sum(i*j for i,j in zip(x,rhs))
    if delta<0:return
    lo=hi=0
    for i,(t,d,z,u,deg) in enumerate(kinds):
        stubs=sorted(v for j,v in enumerate(x[:-1]) for _ in range(L[i][j]))
        assert len(stubs)==d*t
        # Rational centered squared norms, scaled by 100800.
        total=sum(stubs)
        maximum=sum(sum(stubs[j:j+d])**2 for j in range(0,len(stubs),d))
        if d==1:
            minimum=maximum
        elif d==2:
            minimum=sum((stubs[j]+stubs[-j-1])**2 for j in range(t))
        else:
            minimum=(total**2+t-1)//t
        assert 100800%(24-4*deg)==0 and 100800%(24+4*deg)==0
        lo+=16*(minimum*t-total**2)*100800//((24+4*deg)*t)
        hi+=-(-16*(maximum*t-total**2)*100800//((24-4*deg)*t))
    if lo<=100800*delta*N<=hi:
        return K,L

if __name__=='__main__':
    for case in cases():
        m,r,ix,*_=case
        count=[0,0]
        good=sum(bool(project(r,ix,kinds,edges)) for kinds,edges in shapes(*case,count))
        print(m,count,good,flush=True)
