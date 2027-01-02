"""OpenAI Codex. Exact realization of individual exceptional-to-ordinary incidence rows."""
from stub_joint import *
from itertools import combinations,product
from corner_transfer import bit

@lru_cache(1024)
def allocate(exc,code):
    groups=tuple(dict.fromkeys(exc))
    assert not any(digits(code)[len(groups):])
    choices=[tuple(combinations([i for i,r in enumerate(exc)if r==g],t))
             for g,t in zip(groups,digits(code))]
    return tuple(tuple(sorted(sum(parts,()))) for parts in product(*choices))

@lru_cache(8192)
def realize(exc,base,leaf,lo,hi,masks,target,central=None):
    from ordinary_row import extend
    rows=sorted([(len(allocate(exc,x)),-sum(digits(x)),d,x)
                 for d,values in enumerate((lo,hi)) for x in values if x])
    leaf=tuple(leaf)
    high=tuple(u-v for u,v in zip(base,leaf))
    @lru_cache(4096)
    def visit(i,free,budget,need,last):
        if i==len(rows):
            return (not any(any(z) for z in budget+need) and
                    (central is None or all(extend(exc,*central,m,()) for m in free)))
        _,_,d,x=rows[i]
        for group in allocate(exc,x):
            if any(budget[d][h]<=0 for h in group):continue
            r=list(budget[d])
            for h in group:r[h]-=1
            change=budget[:d]+(tuple(r),)+budget[d+1:]
            prev=-1
            for k,m in enumerate(free):
                if m==prev or m.bit_count()!=d+2 or m<last:continue
                prev=m
                if central and not extend(exc,*central,m,group):continue
                z=list(need)
                for h in group:
                    q=tuple(u-(m>>j&1)for j,u in enumerate(need[h]))
                    if min(q)<0 or max(q)>change[0][h]+change[1][h]:break
                    z[h]=q
                else:
                    limit=m if i+1<len(rows)and rows[i]==rows[i+1] else 0
                    if visit(i+1,free[:k]+free[k+1:],change,tuple(z),limit):return True
        return False
    ok=visit(0,masks,(leaf,high),target,0)
    visit.cache_clear()
    return ok

@lru_cache(32768)
def witnesses(exc,A,leaf,rows,C,S):
    base=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    R=tuple(mix(rows,31 if s==-1 else 0,d,t)for (s,_),d,t in zip(exc,base,leaf))
    def walk(cc,r):
        if not r:
            yield ()
            return
        u=min(r,key=lambda j:cc[j].bit_count())
        m=cc[u]
        while m:
            p=(m&-m).bit_length()-1
            m&=m-1
            q=tuple(p//powers[i]%5+S[i][u] for i in range(5))
            new=tuple(D&bit[u][x] for x,D in zip(q,cc[5:]))
            if not all(new):continue
            for z in walk(cc[:5]+new,r-{u}):yield ((u,q),)+z
    out=[]
    for z in walk(C+R,set(range(5))):
        Q=dict(z)
        out.append(tuple(tuple(Q[j][i] if s>0 else base[i]-Q[j][i]for j in range(5))
                         for i,(s,d)in enumerate(exc)))
    return tuple(out)

def accept(exc,o,w,A,leaf,h,lo,hi,extend_rows=False,opposite=False,extra=None,norms=None,early=False):
    from opposite_slots import slots
    c=w[0]
    for T,variants in patterns(exc,o,w,A,True).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        X=tuple(tuple(s*x for x in row)for (s,d),row in zip(exc,T))
        Y=transpose(exc,c,X)
        if any(t and Y[j][i]<0 for i,t in enumerate(leaf)for j,(_,d)in enumerate(c)if not d):continue
        for v,B in variants:
            S=shifts(exc,c,X,A,B)
            energy_target=None
            if opposite>=3:
                from slot_energy import norm
                energy_target=norm(exc,len(lo),A,leaf,h,c,B)
            edge_target=None
            if opposite>=5:
                from slot_product import residual
                edge_target=residual(extra,exc,len(lo),c,B)
                if opposite>=6:edge_target+=((extra,exc),)
                if opposite>=7:edge_target+=((c,B,norms),)
            for W in solutions(v,lo,hi):
                walk_target=None
                if opposite>=4:
                    from slot_walk import required
                    walk_target=required(extra,T,c,B,W)
                    if not all(walk_target):continue
                    if early:
                        from slot_balance import balance
                        if not balance(exc,c,w[1],X,A,B,W,walk_target,energy_target,min(2,max(0,early-1))):continue
                if not check(gram(lo,hi),W,intersections(T,c,B)):continue
                for table,cols in filters(exc,o,w,A,True)[X,B]:
                    C=tuple(z.get(col[2:],0)for z,col in zip(table,W))
                    if not all(C):continue
                    if early==4:
                        from slot_signed import signed
                        if not signed(exc,c,X,A,B,W,cols,energy_target,walk_target):continue
                    for rows in banks(exc,o,c,T,B,A):
                        if not match(lo,hi,W,rows) or not compatible(exc,A,leaf,rows,C,S):continue
                        base=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
                        context=(c,X,cols) if extend_rows else None
                        demand=edge_target+((X,rows,W),) if opposite>=8 else edge_target
                        if any(realize(exc,base,leaf,lo,hi,rows,t,context)
                               for t in witnesses(exc,A,leaf,rows,C,S)
                               if not opposite or slots(exc,c,X,A,B,cols,t,opposite==2,energy_target,walk_target,
                                                        demand+((base,leaf,t,context,(c,X),A,opposite-11),) if opposite in (12,13,14,15,16,17,18,19,20,21,22,23) else
                                                        demand+((base,leaf,t,context,(c,X),A),) if opposite==11 else
                                                        demand+((base,leaf,t,context,(c,X)),) if opposite==10 else
                                                        demand+((base,leaf,t,context),) if opposite==9 else demand)):
                            return True
    return False

def run(profile,extend_rows=False,opposite=False,early=False):
    hist=Counter()
    if opposite>=4:
        from slot_walk import extras
        data=zip(records(),extras(opposite>=7),strict=True)
    else:data=((r,None)for r in records())
    for (i,exc,o,dual,graphs,leaf,h,lo,hi),extra in data:
        if opposite>=7:extra,args=extra
        if extra is not None:
            assert (lo,hi)==tuple(tuple(x for x,y in vals)for vals in extra[-2:])
        if i!=profile or not dual:continue
        targets=None
        if opposite>=7:
            from slot_norm import norms
            targets=norms(*args)
        hist['before']+=1
        hist['after']+=int(any(accept(exc,o,w,A,leaf,h,lo,hi,extend_rows,opposite,extra,targets,early)for A in graphs for w in dual))
        if hist['before']%500==0:print(hist,realize.cache_info(),flush=True)
    print('PASS',profile,hist,realize.cache_info())

if __name__=='__main__':
    import sys
    assert __debug__
    run(int(sys.argv[1]),'--ordinary' in sys.argv,23 if '--mod4' in sys.argv else 22 if '--gram' in sys.argv else 21 if '--quadratic' in sys.argv else 20 if '--integer' in sys.argv else 19 if '--ternary' in sys.argv else 18 if '--arc-parity' in sys.argv else 17 if '--reciprocal' in sys.argv else 16 if '--arc-walk' in sys.argv else 15 if '--arc-pair' in sys.argv else 14 if '--arc' in sys.argv else 13 if '--rectangle' in sys.argv else 12 if '--bridge' in sys.argv else 11 if '--paired-norm' in sys.argv else 10 if '--paired' in sys.argv else 9 if '--joint' in sys.argv else 8 if '--cross' in sys.argv else 7 if '--norm' in sys.argv else 6 if '--local' in sys.argv else 5 if '--product' in sys.argv else 4 if '--walk' in sys.argv or '--balance' in sys.argv or '--overlap' in sys.argv or '--residual' in sys.argv or '--signed' in sys.argv else 3 if '--energy' in sys.argv else 2 if '--complete' in sys.argv else '--slots' in sys.argv,4 if '--signed' in sys.argv else 3 if '--residual' in sys.argv else 2 if '--overlap' in sys.argv else '--balance' in sys.argv)
