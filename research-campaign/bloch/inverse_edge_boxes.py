"""OpenAI Codex. Compare one minimizing direction to every opposite weak arc."""
from inverse_edge_pair import (Q,prepare,interval_passes,combinations_with_replacement,
                               OFFSET,support,THRESHOLD,price,GRID)


def table(p,l,t,off,depth=12):
    assert __debug__ and all(c>t and 0<w<1 for c,w,_ in l)
    n=len(p)
    base=[price(p,j,t)+off*l[j][2] for j in range(n)]
    weak=[j for j in range(n) if not interval_passes(p,l,j,t,off)]
    def joint(j,k):
        a,m=support(*sorted((j,k)))
        return a-m*(t-THRESHOLD)+off*(l[j][2]+l[k][2])
    def test(i,j):
        c,w,_=l[i]
        def upper(d):
            return t+(c-t)*(d*d/2-d**4/24+d**6/720)
        a=(i+1)%n
        b=(j+1)%n
        prices=[(base[k],joint(i,k),joint(a,k)) for k in (j,b)]
        def cover(x,y,m):
            u,v=upper(y),upper(w-x)
            if u<=base[i] or v<=base[a]:
                return 1
            rows=[(None,[(max(h,r-u,s-v),Q(0))]) for h,r,s in prices]
            if interval_passes(rows,(l[j],l[b]),0,t,Q(0)):
                return 1
            if not m:
                return 0
            z=(x+y)/2
            r=cover(x,z,m-1)
            if not r:
                return 0
            s=cover(z,y,m-1)
            return r+s if s else 0
        return cover(Q(0),w,depth)
    return {(GRID[i],GRID[j]):test(i,j) for i,j in combinations_with_replacement(weak,2)}


LEVEL=Q('.452085')
CENTER=OFFSET+Q('.00002')


def check():
    p,l=prepare()
    panels=table(p,l,LEVEL,CENTER)
    assert len(panels)==10 and all(panels.values()) and sum(panels.values())==42
    print('paired arcs',LEVEL,CENTER,panels,flush=True)


if __name__=='__main__':
    check()
