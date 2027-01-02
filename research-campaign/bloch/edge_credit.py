"""Recover correction energy on disjoint disks across active edges."""
from functools import lru_cache
from math import comb
from strip_certs import S,B,Q,box,one,zero,n,P,D,alpha,N,step
from strip_cover import move,labels
from strip_width import matrix,I,det,ROT,mm,tr
from local_price import W,R
from disk_credit import rt,ball,square

rho=Q('.433')
invpi=box(2/Q('6.283185307180'),2/Q('6.283185307179'))
ii=B(0,S)*rt/3
def exact(q):
    return box(q,q)

@lru_cache(None)
def moment(a,b):
    d=a-b
    r=rho**(a+b+2)/(a+b+2)
    if d==0:return exact(r)
    if d%2==0:return zero
    return invpi*exact((2 if d%4==3 else -2)*r/d)

@lru_cache(None)
def shifted(k,a,b):
    return sum(moment(j+a,b)*comb(k,j)/2**(k-j) for j in range(k+1))

modes=[(m,e) for m in range(7) for e in range(1+(m>0))]

def test(k,m,e,conj):
    a=ii if e else one
    def integral(x,y):
        return shifted(k,y,x) if conj else shifted(k,x,y)
    if conj:a=a.cc()
    v=-a*integral(m+1,0)-a.cc()*integral(1,m)*(m+1)
    if m:v+=a.cc()*integral(0,m-1)*exact(m*rho**2)
    return v/2

@lru_cache(None)
def terms(m,e,h):
    return [test(k,m,e,h) for k in range(N)]

@lru_cache(None)
def coefficients(word,l):
    U=zero,0,0
    for i in word:U=step(U,i)
    z,s,o=U
    assert (s+(-1)**o*l)%3==0 and (z*z.cc()).lo()>Q('.65')**2
    a=[p-z*d for p,d in zip(P,D)]
    b=[d-z.cc()*p for p,d in zip(P,D)]
    c=[sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N)]
    inv=c[0].inv()
    e=[-alpha*(one-z*z.cc())*inv]
    for i in range(1,N):
        e.append(-sum(e[j]*c[i-j] for j in range(i))*inv)
    g=[u*n[(k+1)*l%3] for k,u in enumerate(e)]
    return o,g

@lru_cache(None)
def gradients(word,l):
    o,g=coefficients(word,l)
    return o,[(sum(x*y for x,y in zip(g,terms(m,e,0))),
               sum(x*y for x,y in zip(g,terms(m,e,1)))) for m,e in modes]

def tensor(weights,p):
    s=tuple(Q(weights[abs(j)]*(1 if j>0 else -1),10**6) for j in p)
    M=matrix(s)
    A=[[I[i][j]+M[i][j]-sum(v*v*R*(-d,c)[i]*(-d,c)[j] for v,(c,d) in zip(s,ROT))
        for j in range(2)] for i in range(2)]
    C=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    B=mm(C,tr(C))
    return [ball(x/det(A)) for x in (B[0][0],B[1][1],B[0][1])]

def half(weights,p,word,l):
    if not any(weights[abs(i)] for i in p):return [zero]*len(modes)
    o,values=gradients(word,l)
    x,y,b=tensor(weights,p)
    t=(x+y)/2-one
    d=(y-x)/2-ii*b*((-1)**o)
    return [t*g+d*h for g,h in values]

def key(word):
    V=zero,0,0,zero
    for i in word:V=move(V,i)
    b=V[3]
    U=zero,0,0
    for i in reversed(word):U=step(U,i)
    z=U[0]
    a=[]
    for u,m in [(b,2),(z,10**7)]:
        for v in (u.x,u.y):
            w=round(Q(m*v,S))
            assert 2*(abs(m*v-w*S)+u.e*m)<S
            a.append(w)
    return tuple(a),V[:3]

def reduce(word):
    todo=[word]
    seen=set(todo)
    while todo:
        w=todo.pop()
        for i in range(len(w)-1):
            if w[i]==w[i+1]:
                t=w[:i]+w[i+2:]
            elif w[i:i+6]==w[i:i+2]*3:
                t=w[:i]+w[i:i+2][::-1]*3+w[i+6:]
            else:continue
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return min(seen,key=lambda t:(len(t),t))

def edges():
    words={}
    lab=labels({},words)
    for k,v in words.items():
        assert len(set(map(reduce,v)))==1
    for k,v in words.items():
        if k[0]**2+3*k[1]**2>4*6**2:continue
        p=tuple(next(iter(u),0) for u in lab[k])
        if p[0]<=0:continue
        w=v[0]
        k0,(_,s,o)=key(w)
        assert k0==k
        l=(-(-1)**o*s)%3
        w2=w+(l,)
        k2,_=key(w2)
        if k2 in lab:
            assert reduce(w2)==reduce(words[k2][0]),(w2,words[k2])
            q=tuple(next(iter(u),0) for u in lab[k2])
        else:q=(0,0,0)
        assert p[1:]==q[1:]
        yield p,q,w,w2,l

def select(center,pairs,*,chosen_out=None):
    # Maximum closure by residual reachability. A final direct sum certifies
    # the chosen subset without relying on any optimality claim.
    from collections import deque
    graph={}
    unit=10**19
    def arc(a,b,u):
        graph.setdefault(a,{})[b]=int(u*unit)
        graph.setdefault(b,{})[a]=0
    for p,v in pairs.items():
        arc(0,p,v)
        for k in p:arc(p,k,1)
    for k,v in center.items():arc(k,1,v)
    while True:
        prev={0:0}
        todo=deque([0])
        while todo and 1 not in prev:
            a=todo.popleft()
            for b,u in graph[a].items():
                if u and b not in prev:
                    prev[b]=a
                    todo.append(b)
        if 1 not in prev:break
        u=unit
        b=1
        while b:
            a=prev[b]
            u=min(u,graph[a][b])
            b=a
        b=1
        while b:
            a=prev[b]
            graph[a][b]-=u
            graph[b][a]+=u
            b=a
    chosen={p for p in pairs if p in prev}
    if chosen_out is not None:chosen_out.update(chosen)
    remove={k for p in chosen for k in p}
    return sum(pairs[p] for p in chosen)+sum(v for k,v in center.items() if k not in remove)

def pair_value(weights,p,q,w,w2,l,tail):
    left=half(weights,p,w,l)
    right=half(weights,q,w2,l)
    v=0
    for (m,e),b,c in zip(modes,left,right):
        err=Q('.025')*tail*(m+2)*rho**(m+3)/2
        energy=rho**(2*m+4)/(m+2 if m else 1)
        f=b+c*((-1)**(m+e))
        v+=square(f+box(-err,err))/(Q('1.025')*energy)
    return v

def lower(weights,price=pair_value):
    a=Q(max(weights),10**6)
    assert 3*(a+R*a*a)<Q('.012')
    assert (1+Q('.012'))/(1-Q('.012'))<Q('1.025')
    r=Q('.79')
    cap=r*(alpha.hi()+r**3)/(1+alpha.hi()*r**3)
    assert cap<Q('.65') and rho**2+Q(1,4)<Q('.662')**2 and rho*rho<Q(3,16)
    mx=1/((1-r**2)*(Q('.65')-cap)*(1-cap))
    tail=mx*(Q('.662')/r)**N/(1-Q('.662')/r)
    from disk_credit import credit
    rec={}
    labels(rec)
    center={k:credit(weights,v,16)/Q('1.025') for k,v in rec.items()}
    total=sum(center.values())
    pairs={}
    for p,q,w,w2,l in edges():
        v=price(weights,p,q,w,w2,l,tail)
        for j in range(3):
            for eps in (-1,1):
                def image(u):
                    return key(tuple((j+eps*t)%3 for t in u))[0]
                pair=tuple(sorted((image(w),image(w2))))
                pairs[pair]=max(pairs.get(pair,0),v)
    print('all disks',float(total),'all edges',float(sum(pairs.values())))
    return select(center,pairs)

if __name__=='__main__':
    assert __debug__
    c=lower(W)
    print(float(c),float(Q('.471861653452682')/(1+Q('.00000572559089')+c)))
    assert W==[0,3863,3777,1377,0,1983,3411,0]
    assert c>Q('.00000020138575')
    assert Q('.471861653452682')/(1+Q('.00000572559089')+c)<Q('.471858856757')
