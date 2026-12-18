"""OpenAI Codex. Use exact projection error on the opposite sign columns."""
from functools import lru_cache
from itertools import product
from collections import defaultdict, Counter
from label_pair28 import cases, candidates
from shape_four import solve


@lru_cache(None)
def signatures(K):
    by = defaultdict(list)
    for z in product(*(range(-t,t+1,2) for t,*_ in K)):
        if (sum(z)+1)%4:continue
        v=(sum(z)+1)//4
        b=sum(a*u for a,(_,d,w,u) in zip(z,K))-v
        if b<0:continue
        y=sum(a*d for a,(_,d,w,u) in zip(z,K))
        f=y+b-23*v+sum(t*u for t,d,w,u in K)
        if f%4:continue
        by[b,v].append((z,f//4))
    return by


def project(K,L):
    G=[[4*L[i][j]-t*a+24*t*(i==j) for j,(a,*_) in enumerate(K)] for i,(t,*_) in enumerate(K)]
    rhs=[t*(4*u-1) for t,d,w,u in K]
    x,N=solve(G,rhs)
    delta=N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    return G,rhs,x,N,delta


def compute(K,L):
    G,rhs,x,N,delta=project(K,L)
    out={}
    for key,values in signatures(K).items():
        data=[]
        for z,f in values:
            err=(sum(a*b for a,b in zip(x,z))-N)**2
            if err<=delta:data.append((err,z,f))
        out[key]=sorted(data)
    return out,delta


@lru_cache(None)
def possible(w,b,v):
    vals={0:{0}}
    removed=False
    for d,u in w:
        if not removed and (d,u)==(b,v):
            removed=True
            continue
        if d:
            for i in reversed(range(b)):
                vals.setdefault(i+1,set()).update(x+u for x in vals.get(i,()))
    return vals.get(b,set())


def filtered(w,data,delta):
    options={}
    budget=delta
    for key,n in Counter(w).items():
        choices=[(e,z,f) for e,z,f in data[key] if f in possible(w,*key)]
        if not choices:return
        options[key]=choices
        budget-=n*choices[0][0]
        if budget<0:return
    return {key:[(e,z,f) for e,z,f in values if e<=budget+values[0][0]] for key,values in options.items()}


def audit():
    for i,r,K,vs,ms in cases():
        cnt=Counter(); hist=Counter()
        for L in ms:
            data,delta=compute(K,L)
            n=0
            for w in candidates(r,K,vs,L,cnt):
                opts=filtered(w,data,delta)
                if opts:
                    n+=1
                    hist[max(map(len,opts.values()))]+=1
            cnt['kept']+=n
            cnt['matrices']+=bool(n)
        print(i,cnt,hist,flush=True)


if __name__=='__main__':audit()
