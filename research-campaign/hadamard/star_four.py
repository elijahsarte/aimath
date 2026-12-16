"""OpenAI Codex. Propagate projected signs through dual neighbor tuples."""
from local_four import refinements,passed,images,moments,Counter,feasible,admissible
from functools import lru_cache


def prune(K,L,w,opt):
    U=sum(t*u for t,_,__,u,d in K)
    sizes=Counter(w)
    while True:
        @lru_cache(None)
        def candidates(b,v):
            return [(y,x) for (d,y),options in opt.items() if d>0 and sizes[d,y]>int((d,y)==(b,v)) for x in options]
        kept={}
        for (b,v),cols in opt.items():
            pool=candidates(b,v)
            choices=[]
            for z in cols:
                target=(sum(x*d for x,(_,__,___,u,d) in zip(z,K))-23*v+U+b)//4
                sums=tuple(K[i][3]-v+sum(x*y for x,y in zip(row[:-1],z)) for i,row in enumerate(L[:-1]))
                rem=tuple(row[-1] for row in L[:-1])
                @lru_cache(None)
                def visit(j,d,res,vec):
                    if any(abs(x)>k+d for x,k in zip(vec,rem)):return False
                    if d==0:return res==0
                    if d>3:return True
                    for l in range(j,len(pool)):
                        y,x=pool[l]
                        if visit(l,d-1,res-y,tuple(p-q for p,q in zip(vec,x))):return True
                    return False
                if visit(0,b,target,sums):choices.append(z)
            if not choices:return None
            kept[b,v]=choices
        if opt==kept:return opt
        opt=kept

def check_m(m,r,K,L,w):
    cores=list(refinements(K,L))
    assert len(cores)>0
    for a,d in cores:
        options=images(r,a,d,w)
        if not options:continue
        options=admissible(a,d,options)
        if not options:continue
        if m==29 and any(t==3 and u==-2 for t,u in r):
            options=prune(a,d,w,options)
            if not options:continue
        result=feasible(*moments(r,a,d,w,options))
        if result is not False:
            return result
    return False

if __name__=='__main__':
    C=Counter()
    for m,r,K,L,w in passed():
        if m not in (29,33):continue
        result=check_m(m,r,K,L,w)
        C[m,result]+=1
        print(m,result,flush=True)
    print(C)
    assert C=={(29,False):11,(33,False):42}
