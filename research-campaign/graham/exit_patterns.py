"""OpenAI Codex. Enumerate equality patterns for four chosen pairs of gateways."""
from itertools import product
from collections import Counter

def generate(t,rows=(),nexts=(0,8)):
    if not t:
        yield rows
        return
    def both(j,group,ns,part):
        if j==2:
            yield from generate(t[1:],rows+(part,),ns)
            return
        i=group[j]
        for g in range(8*i,min(ns[i]+1,8*i+8)):
            if g in part:
                continue
            yield from both(j+1,group,(max(ns[0],g+1),ns[1]) if not i else
                           (ns[0],max(ns[1],g+1)),part+(g,))
    yield from both(0,((0,0),(0,1),(1,1))[t[0]],nexts,())

def possible(rows,e,spent=None):
    for g in product(*rows):
        c=Counter(h for h in g if h//8==e)
        if sum((m+(h!=spent))//2 for h,m in c.items())>=2:
            return True
    return False

def audit(rows):
    for g in product(*rows):
        c=Counter(g)
        if sum(sum((m+1)//2 for h,m in c.items() if h//8==e)//2 for e in range(2))>=2:
            return 'direct'
    exits=[e for e in range(2) if possible(rows,e)]
    forced=set()
    for i,r in enumerate(rows):
        other=rows[:i]+rows[i+1:]
        for g in r:
            if possible(other,g//8,g):
                forced.add(g)
    if len(forced)+len(exits)>4:
        return 'vertical'
    A=set(sum(rows,()))
    left=[rows[:i]+rows[i+1:] for i in range(4)]
    if len(forced)==3:
        assert exits==[0] and all(g<8 for g in forced)
        assert any(forced<=set(sum(r,())) and possible(r,0) for r in left)
    elif len(forced)==2:
        assert forced=={0,1} and A=={0,1,8}
    else:
        assert not forced and A=={0,1,8,9} and all(set(r)=={0,1} for r in rows[:3])
    return len(exits),len(forced),len(set(sum(rows,())))

if __name__=='__main__':
    assert __debug__
    total=Counter()
    for a in range(1,4):
        for b in range(min(a,4-a)+1):
            t=(0,)*a+(1,)*(4-a-b)+(2,)*b
            c=Counter(audit(rows) for rows in generate(t))
            total.update(c)
            print(t,c)
    print(total,sum(total.values()))
    assert total==Counter({'direct':835,'vertical':98,(1,3,4):146,(1,3,5):32,
                           (1,2,3):16,(2,2,3):8,(1,0,4):4})
