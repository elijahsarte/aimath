"""OpenAI Codex. Simultaneous walk and group-sum targets on ordinary A masks."""
from functools import lru_cache

def demands(extra,X,exc,c,W,z):
    head,dot,lo,hi=extra
    base=sum(h for _,h in lo+hi)
    out=[]
    for j,((t,d),col) in enumerate(zip(c,W)):
        fixed=sum(h*s*row[j] for h,(s,_),row in zip(head,exc,X))
        r=base+t*(z[j]-fixed)
        if r<0 or r%2:return None
        code=sum(a*9**k for k,a in enumerate(col[2:]))
        out.append((code,r//2))
    return tuple(out)

@lru_cache(4096)
def assign(lo,hi,masks,target):
    if target is None:return False
    items=tuple(sorted(((a,h,b) for b,vals in enumerate((lo,hi),2)
                        for a,h in vals), reverse=True))
    if sum(a for a,h in target)!=sum(a*b for a,h,b in items):return False
    if sum(h for a,h in target)!=sum(h*b for a,h,b in items):return False
    @lru_cache(4096)
    def visit(i,free,need,last):
        if i==len(items):return not free and not any(a or h for a,h in need)
        a,h,b=items[i]
        previous=-1
        for k,m in enumerate(free):
            if m==previous or m<last or m.bit_count()!=b:continue
            previous=m
            new=list(need)
            for j,(x,v) in enumerate(need):
                if m>>j&1:
                    if x<a or v<h:break
                    new[j]=(x-a,v-h)
            else:
                lower=m if i+1<len(items) and items[i+1]==items[i] else 0
                if visit(i+1,free[:k]+free[k+1:],tuple(new),lower):return True
        return False
    ok=visit(0,tuple(sorted(masks)),target,0)
    visit.cache_clear()
    return ok
