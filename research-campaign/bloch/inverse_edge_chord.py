"""OpenAI Codex. Secant majorants of convex coupled supports."""
from inverse_edge_hot import (Q,HOT,original,KEYS,pack,CHAIN,json,price_grid,sharpen,refine,
                              SPECIAL,interval_passes,params,cost,THRESHOLD)
from inverse_edge_monotone import jet

LEVEL=Q('.4518063271')
OFFSET=Q('.0178169980292')


def gain(i,l,c):
    if i in (6,7):
        a,b,r,slope,old=map(Q,('.9966','1','.881831','3.502','3.48'))
    else:
        assert i in (14,23)
        a,b,r,slope,old=map(Q,('-.17','0','.834126','1.144','.86'))
    y,z=l[i][2],l[(i+1)%24][2]
    assert a<=min(y,z)<max(y,z)==b
    assert jet(a,b,r).dd.a>0
    assert jet(b,b,r).x.a==jet(b,b,r).x.b==c
    assert c-jet(a,a,r).x.b>slope*(b-a)
    return slope/old


def check():
    assert __debug__
    rows=json.loads(HOT.read_text())
    assert set(map(int,rows))==set(KEYS) and pack(rows,CHAIN)==rows
    p=price_grid(CHAIN,original()|rows)
    l=sharpen(refine(p))
    assert len(p)==len(l)==24 and all(c>LEVEL and 0<w<1 for c,w,_ in l)
    gaps=[]
    for i in range(24):
        if i not in SPECIAL:
            assert interval_passes(p,l,i,LEVEL,OFFSET)
            continue
        c,w,a,k,m,first_low=params(p,l,i)
        m*=gain(i,l,c)
        assert (c-LEVEL)*(1-w*w/6)>m*w**k
        lo,hi=(map(Q,('.04028715598','.04096891946')) if k==2 else
               map(Q,('.028519012061','.14056850789')))
        assert 0<min(lo,hi)<=max(lo,hi)<a and lo+hi>w
        for j,low in ((i,first_low),((i+1)%24,not first_low)):
            x=max(v-u*(LEVEL-THRESHOLD) for v,u in p[j][1])+OFFSET*l[j][2]
            gap=x-LEVEL-cost(lo if low else hi,c,w,a,k,m,low,LEVEL)
            assert gap>0
            gaps.append(gap)
    assert len(gaps)==8
    print('shifted',LEVEL,float(min(gaps)),flush=True)


if __name__=='__main__':
    check()
