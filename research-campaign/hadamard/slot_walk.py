"""OpenAI Codex. Joint dual energy and second-walk checks on exceptional columns."""
from slot_energy import combinations,product,lru_cache,internal,across,signed
from corner_transfer import adjacent
from corner_leaves import groups,inputs

def extras(with_norm=False):
    data=list(inputs(30))
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        K=data[i][1]
        letters=tuple(sorted(set(labels[:5]),key=lambda j:(K[j][3],K[j][1])))
        assert tuple((K[j][3]-1,K[j][1])for j in letters)==tuple(dict.fromkeys(exc))
        totals=tuple(sum(K[k][1]for k in r)for r in row)
        dot=sum(K[j][1]*K[j][3] for j in labels)
        values=[(sum(9**letters.index(k)for k in r if k in letters),d)
                for r,d in zip(row[5:],totals[5:])]
        n=o.count(1)
        ids=sorted(range(5),key=lambda j:(K[labels[j]][3],K[labels[j]][1]))
        assert tuple((K[labels[j]][3]-1,K[labels[j]][1])for j in ids)==exc
        base=(tuple(totals[j] for j in ids),dot,
               tuple(sorted(values[:n])),tuple(sorted(values[n:])))
        if with_norm:
            yield base,(labels,tuple(tuple(r) for r in row),totals)
        else:yield base

@lru_cache(1024)
def subsets(values):
    bins=[{(0,0)}]+[set()for x in values]
    for i,(x,y) in enumerate(values):
        for k in range(i,-1,-1):
            bins[k+1].update((a+x,b+y)for a,b in bins[k])
    out=[]
    for bucket in bins:
        d={}
        for x,y in bucket:d.setdefault(x,set()).add(y)
        out.append(d)
    return out

@lru_cache(8192)
def select(lo,hi,col):
    a,b,*digits=col
    x=sum(v*9**k for k,v in enumerate(digits))
    L=subsets(lo)[a]
    H=subsets(hi)[b]
    return frozenset(y+z for k,r in L.items()for y in r for z in H.get(x-k,()))

@lru_cache(16384)
def required(extra,T,c,B,W):
    head,dot,lo,hi=extra
    total=sum(y for x,y in lo+hi)
    y=tuple(1+23*s+3*b+4*q for (s,b),q in zip(c,signed(c,B)))
    out=[]
    for j,((s,b),adj) in enumerate(zip(c,adjacent(B))):
        z=sum(r[j]*value for r,value in zip(T,head))
        z+=dot-60*(1+s)-sum(y[k]for k in adj)
        out.append(frozenset(z+s*(2*t-total)for t in select(lo,hi,W[j])))
    return tuple(out)

@lru_cache(8192)
def states(n,b,signs,t,x):
    initial=(b,0) if not any(signs)else ((b-1)//2,(b+1)//2)
    pools={((0,*initial),)*n}
    for j,(s,k) in enumerate(zip(signs,x)):
        if not k:continue
        new=set()
        for rows in pools:
            for pick in combinations(range(n),k):
                r=list(rows)
                for i in pick:
                    u,a,z=r[i]
                    a-=int(s<=0)
                    z-=int(s>0)
                    if min(a,z)<0:break
                    r[i]=(u|(1<<j),a,z)
                else:new.add(tuple(sorted(r)))
        pools=new
    out=[]
    for r in pools:
        y=[1+3*b+4*sum(s for j,s in enumerate(t)if m>>j&1)for m,a,z in r]
        walks=tuple(sum(v for v,(m,a,z) in zip(y,r)if m>>j&1)for j in range(5))
        out.append((sum(z*z for z in y),tuple(a for m,a,z in r),tuple(z for m,a,z in r),walks,tuple(y),tuple(m for m,a,z in r)))
    return tuple(out)

@lru_cache(16384)
def allows(cols,isolated,signs,t,x,target,req,edge_target=None):
    keys=sorted(set(cols))
    choices=[]
    for m,row in zip(keys,zip(*x)):
        opts=states(cols.count(m),2*m.bit_count()-3,signs,t,row)
        if not opts:return False
        choices.append(opts)
    for choice in product(*choices):
        if sum(z[0] for z in choice)!=target:continue
        if any(sum(z[3][j]for z in choice)not in allowed for j,allowed in enumerate(req)):continue
        if edge_target is not None:
            from slot_product import hit
            total,y,*context=edge_target
            residual=total-sum(v*w for item in choice for v,w in zip(y,item[3]))
            values=tuple((int(isolated is not None and (m>>isolated&1)),v,a,b)
                         for m,r in zip(keys,choice)for v,a,b in zip(r[4],r[1],r[2]))
            if not hit(values,isolated is not None,residual):continue
            if not context:return True
            from slot_local import ordinary,hit as local_hit
            labels=((m,q)for m,r in zip(keys,choice) for q in r[5])
            rows=tuple(item+(ordinary(*context[0],y,m,q,item[1]),)
                       for item,(m,q) in zip(values,labels,strict=True))
            if len(context)>1:
                from slot_norm import offsets
                c,B,targets=context[1]
                qwalk=tuple(sum(z[3][j] for z in choice)for j in range(5))
                fixed=offsets(context[0][0],c,B,y,qwalk)
                if len(context)>2:
                    from slot_cross import demands,assign
                    X,masks,W=context[2]
                    extra,exc=context[0]
                    demand=demands(extra,X,exc,c,W,fixed)
                    if not assign(*extra[-2:],masks,demand):continue
                    if len(context)>3:
                        from slot_joint import joint
                        base,leaf,D,central,*paired=context[3]
                        args=(exc,base,leaf,extra,masks,D,demand,central)
                        if len(paired)>=2:
                            from slot_paired_norm import goal
                            pair,A,*mode=paired
                            link=None
                            if mode:
                                pins=tuple((m,v,q)for m,r in zip(keys,choice)
                                           for v,q in zip(r[4],r[5],strict=True))
                                link=B,pins,y
                            targets=tuple(t for t in targets if (p:=goal(extra,A,t)) is not None
                                          and joint(*args,pair,p,link,bool(mode and mode[0]>=2),
                                                    max(0,mode[0]-2)if mode else 0,A))
                            if not targets:continue
                        elif not joint(*args,*paired):continue
                paid=sum(z*z for z in fixed)
                budget=tuple(z-paid for z in targets if z>=paid)
                if not budget:continue
                labels=(q for r in choice for q in r[5])
                dot=context[0][0][1]
                shifted=tuple(rec+(60-dot+sum(v for j,v in enumerate(y)if q>>j&1),)
                              for rec,q in zip(rows,labels,strict=True))
                if local_hit(shifted,residual,budget):return True
            elif local_hit(rows,residual):return True
            continue
        if isolated is None:
            if internal((0,)*5+sum((z[1] for z in choice),())):return True
            continue
        def seq(left,right):
            return (0,)*5+sum((z[1+right]for m,z in zip(keys,choice)if (m>>isolated&1)==left),())
        if internal(seq(0,0)) and internal(seq(1,1)) and across(seq(0,1),seq(1,0)):return True
    return False

def walk(cols,isolated,X,c,choices,target,req,edge_target=None):
    signs=tuple(X[isolated]) if isolated is not None else (0,)*5
    t=tuple(s for s,d in c)
    return any(allows(cols,isolated,signs,t,x,target,req,edge_target)for x in product(*choices))
