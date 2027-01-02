"""OpenAI Codex. Integrate the convexity remainder on the low arcs."""
from inverse_edge_chord import (Q,HOT,KEYS,pack,CHAIN,json,original,price_grid,
                                 sharpen,refine,SPECIAL,interval_passes,params,
                                 gain,cost,THRESHOLD,jet)
from inverse_moment_cap import split

LEVEL=Q('.4518079942')
OFFSET=Q('.0178258828773')
B=Q('.586')
D=Q('.17')


def second(d,a,low):
    return a*a*d*d/2-2*a*d**3/3+d**4/4 if low else d**4/4


def check():
    assert __debug__ and Q('1.144')>D*B
    for u,v in split(-D,Q(0),16):
        assert jet(u,v,Q('.834126')).dd.a>2*B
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
        b=1-w*w/6
        if k==1:
            assert m==Q('1.144')*b*b and w<D
            m+=B*D*b*b
        assert (c-LEVEL)*b>m*w**k
        lo,hi=(map(Q,('.04028715101','.04096892441')) if k==2 else
               map(Q,('.02841107782','.14067644213')))
        assert 0<min(lo,hi)<=max(lo,hi)<a and lo+hi>w
        for j,low in ((i,first_low),((i+1)%24,not first_low)):
            x=max(v-u*(LEVEL-THRESHOLD) for v,u in p[j][1])+OFFSET*l[j][2]
            d=lo if low else hi
            margin=x-LEVEL-cost(d,c,w,a,k,m,low,LEVEL)
            if k==1:
                margin-=B*b**3*second(d,a,low)
            assert margin>0
            gaps.append(margin)
    assert len(gaps)==8
    print('shifted',LEVEL,float(min(gaps)),flush=True)


if __name__=='__main__':
    check()
