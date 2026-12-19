"""OpenAI Codex. A single direct token at the vacant gateway."""
from itertools import combinations
from five_mixed import resolve

def check():
    profiles=((0,0,1,1,2,2),(0,0,1,1,2),(0,0,1,2,(1,2)))
    total=visits=0
    for profile in profiles:
        live=tuple((i,) if isinstance(i,int) else i for i in profile)
        # Last row has the vacant gateway as well. A possible extra
        # label for its occupied gateway is encoded in direct.
        for choice in (list(combinations(range(3),2)) if len(live)==5 else [()]):
            direct=live+(((),) if choice else ())
            routes=[tuple(x for x in range(3) if x not in d) if len(d)==1 else (-1,-1)
                    for d in live]
            if choice:routes.append(choice)
            else:routes[-1]=(-1,-1)
            rows=tuple(d[0] if d else 3 for d in direct)+sum(routes,())
            bad,n=resolve(direct,rows,True)
            assert bad is None,(profile,choice,bad)
            visits+=n
            total+=1
    assert total==7 and visits==19
    print(total,visits)

if __name__=='__main__':
    assert __debug__
    check()
