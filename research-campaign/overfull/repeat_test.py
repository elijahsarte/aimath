"""OpenAI Codex. Test a prescribed repeated color on a quintic seven-vertex shore."""
from seven_ports import graphs,combinations,product,Counter

def paint(g,ports,a,b,*extra):
    free=[31]*7
    colors=iter((2,4,8))
    for k,i in enumerate(ports):
        c=1 if k in (a,b,*extra) else next(colors)
        assert free[i]&c
        free[i]^=c
    initial=free.copy()
    word=[]
    def go(left):
        if not left:return True
        i,j=min(left,key=lambda e:(free[e[0]]&free[e[1]]).bit_count())
        choices=free[i]&free[j]
        while choices:
            c=choices&-choices
            choices-=c
            free[i]^=c
            free[j]^=c
            word.append((i,j,c))
            if go(left-{(i,j)}):return True
            word.pop()
            free[i]^=c
            free[j]^=c
        return False
    if not go(set(g)):return False
    assert len(word)==len(g) and {(i,j) for i,j,c in word}==set(g)
    for i,j,c in word:
        assert c.bit_count()==1 and initial[i]&initial[j]&c
        initial[i]^=c
        initial[j]^=c
    return True

def possible(g,deg,p,i,j):
    def cover(needed,blocked):
        if not needed:return True
        a=min(needed)
        for x,y in g:
            if a in (x,y) and not blocked.intersection((x,y)):
                if cover(needed-{x,y},blocked|{x,y}):return True
        return False
    full={x for x in range(7) if deg[x]+p[x]==5}
    return cover(full-{i,j},{i,j})

def obstruction():
    g=tuple(combinations(range(5),2))+((3,5),(4,5),(5,6))
    ports=(2,5,5,6,6)
    p=tuple(ports.count(i) for i in range(7))
    deg=[sum(v in e for e in g) for v in range(7)]
    assert max(a+b for a,b in zip(p,deg))==5
    assert possible(g,deg,p,2,6)
    for n in range(1,8):
        for s in combinations(range(7),n):
            e=sum(i in s and j in s for i,j in g)
            if n%2:
                assert e+int(2 in s and 6 in s)<=5*(n//2)
            else:
                assert e+sum(p[i] for i in s)<=5*(n//2)
    assert not paint(g,ports,0,3)
    assert paint(g,ports,0,1)

if __name__=='__main__':
    assert __debug__
    obstruction()
