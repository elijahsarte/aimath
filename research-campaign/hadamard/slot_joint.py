"""OpenAI Codex. Single assignment for walks and exact exceptional incidences."""
from functools import lru_cache
from stub_exact import allocate,digits

@lru_cache(4096)
def joint(exc,base,leaf,extra,masks,D,demand,central=None,paired=None,price=None,link=None,rectangle=False,arc=False,A=None):
    from ordinary_row import extend
    if demand is None:return False
    if paired is not None:
        from slot_paired import columns,row,complete
        cols=columns(exc,*paired)
    if price is not None:
        from slot_paired_norm import weighted
        assert paired is not None
    if link is not None:
        if rectangle:
            from slot_rectangle import rectangle as bridge,solve
        else:
            from slot_bridge import bridge,solve
        assert price is not None
    lo,hi=extra[-2:]
    records=tuple(sorted(((d,a,h) for d,rows in enumerate((lo,hi)) for a,h in rows),
                         key=lambda r:(-sum(digits(r[1])),r[0],r[1],-r[2])))
    budget=(tuple(leaf),tuple(a-b for a,b in zip(base,leaf)))
    @lru_cache(4096)
    def visit(k,free,budget,need,walk,last,rows,cost):
        if k==len(records):
            if free or any(any(r)for r in budget+need+walk):return False
            if arc:
                if arc>=2:
                    from slot_arc_pair import reduce_pair as reduce
                else:
                    from slot_arc import reduce
                if arc>=3:
                    rows=reduce(exc,*paired,link[1],rows,(A,extra[0],extra[1],link[2]),arc>=4)
                else:rows=reduce(exc,*paired,link[1],rows)
                if rows is None:return False
            if link is not None:return solve(rows,cost)
            return paired is None or (complete(rows)if cost is None else weighted(rows,cost))
        d,a,h=records[k]
        for group in allocate(exc,a):
            r=list(budget[d])
            for i in group:r[i]-=1
            if min(r)<0:continue
            cap=budget[:d]+(tuple(r),)+budget[d+1:]
            previous=-1
            for pos,m in enumerate(free):
                if m<last or m==previous or m.bit_count()!=2+d:continue
                previous=m
                left=tuple((x-a,y-h) if m>>j&1 else (x,y)for j,(x,y)in enumerate(walk))
                if any(min(pair)<0 for pair in left):continue
                if central is not None and not extend(exc,*central,m,group):continue
                nxt=list(need)
                for i in group:
                    z=tuple(x-(m>>j&1)for j,x in enumerate(need[i]))
                    if min(z)<0 or max(z)>cap[0][i]+cap[1][i]:break
                    nxt[i]=z
                else:
                    lower=m if k+1<len(records) and records[k+1]==records[k] else 0
                    pending=rows
                    amount=cost
                    if paired is not None:
                        new=row(exc,cols,1+2*d,h,m,group)
                        if new is None:continue
                        if cost is not None:
                            amount-=h*sum(extra[0][i]for i in group)
                            if amount<0:continue
                            if link is not None:
                                opts=bridge(exc,*paired,*link,m,group,h)
                                if not opts:continue
                                variants=(tuple((z,(new[2][0],)+a)for z,a in opts)
                                          if rectangle else tuple((new[2][0],)+a for a in opts))
                                new=(new[0],(d,)+tuple(m>>j&1 for j in range(5)),variants)
                            new+=(h,)
                            if arc>=3:new+=(group,)
                        pending=tuple(sorted(rows+(new,)))
                    if visit(k+1,free[:pos]+free[pos+1:],cap,tuple(nxt),left,lower,pending,amount):return True
        return False
    ok=visit(0,tuple(sorted(masks)),budget,D,demand,0,(),price)
    visit.cache_clear()
    return ok
