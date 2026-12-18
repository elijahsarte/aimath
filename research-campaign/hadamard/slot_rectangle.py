"""OpenAI Codex. Central sign rows realizing ordinary adjacency via their Gram."""
from functools import lru_cache
from itertools import combinations
from slot_bridge import bank,margins

@lru_cache(8192)
def rectangle(exc,c,X,B,pins,y,m,group,h):
    cols=tuple(p for p,v,q in pins)
    corner=sum(1<<j for j,(s,d) in enumerate(c) if (s>0)==(m>>j&1))
    out=[]
    options=bank(exc,c,X,cols,m,group)
    for z,row in margins(exc,c,X,B,pins,y,m,group,h,options,True):
        mask=corner+(z<<5)
        assert mask.bit_count()==13
        out.append((mask,row))
    return tuple(sorted(out))

@lru_cache(16384)
def solve(rows,target):
    if not rows:return target==0
    if target<0 or sum(r[0]for r in rows)%2:return False
    k=min(range(len(rows)),key=lambda i:(len(rows[i][2]),rows[i][0]))
    n,traits,options,h=rows[k]
    rest=rows[:k]+rows[k+1:]
    for mask,wants in options:
        forced=[]
        flexible=[]
        available=[]
        for i,(d,b,opts,z) in enumerate(rest):
            miss=[]
            hit=[]
            for m,w in opts:
                amount=(m&mask).bit_count()
                if amount==7:miss.append((m,w))
                if amount==8 and d and all(0<=x-y<d for x,y in zip(w,traits)):
                    hit.append((m,tuple(x-y for x,y in zip(w,traits))))
            if not (miss or hit):break
            if not miss:forced.append(i)
            elif hit:flexible.append(i)
            available.append(((d,b,tuple(miss),z),(d-1,b,tuple(hit),z)))
        else:
            if len(forced)>n:continue
            for choice in combinations(flexible,n-len(forced)):
                use=forced+list(choice)
                if any(sum(rest[i][1][j] for i in use)!=x for j,x in enumerate(wants)):continue
                graph=tuple(sorted(pair[int(i in use)]for i,pair in enumerate(available)))
                if solve(graph,target-h*sum(rest[i][3]for i in use)):return True
    return False
