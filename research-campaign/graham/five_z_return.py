"""OpenAI Codex. Check the return through occupied C with Z disabled."""
from five_mixed import resolve

def check():
    direct=((0,),(0,),(1,),(1,),(2,),())
    rows=(0,0,1,1,2,3)+(1,2)*2+(0,2)*2+(-1,-1,0,1)
    # Z has no incoming gateway edge. Its far donor retains horizontal edges.
    bad,states=resolve(direct,rows,True)
    assert bad is None and states==2
    print('return states',states)
    direct=((0,),(1,),(1,),(2,),(2,),())
    rows=(0,1,1,2,2,3)+(1,-1)+(0,-1)*2+(0,1)*3
    bad,states=resolve(direct,rows,True)
    assert bad is None and states==99
    print('deficient A states',states)
    forced=((1,-1),(0,-1),(0,1))
    for t,expected in [(1,20),(2,2)]:
        direct=((0,),(1,),(3-t,),(2,),(0,t),())
        rows=tuple(x[0] if x else 3 for x in direct)
        rows+=sum((forced[x[0]] for x in direct[:4]),())+(-1,-1,0,1)
        bad,states=resolve(direct,rows,True)
        assert bad is None and states==expected
        print('mixed',t,states)

if __name__=='__main__':
    assert __debug__
    check()
