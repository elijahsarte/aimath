"""OpenAI Codex. Second walk norm from exact edge products in neighbor-type cells."""
from functools import lru_cache
from slot_product import simple,bip,groups

@lru_cache(16384)
def terms(left,right):
    return simple(left) if right is None else bip(left,right)

def norms(labels,row,h):
    kinds=tuple(sorted(set(labels)))
    cells={a:[i for i,t in enumerate(labels) if t==a]for a in kinds}
    def data(a,b):
        return groups((h[i],row[i].count(b))for i in cells[a])
    target={24*sum(v*v for v in h)-sum(h)**2}
    for i,a in enumerate(kinds):
        for b in kinds[i:]:
            products=terms(data(a,b),None if a==b else data(b,a))
            target={t+8*p for t in target for p in products}
    return tuple(sorted(target))

def offsets(extra,c,B,y,qwalk):
    from corner_transfer import adjacent
    dot=extra[1]
    return tuple(w-dot+60*(s+1)+sum(y[k]for k in adj)
                 for (s,b),adj,w in zip(c,adjacent(B),qwalk))
