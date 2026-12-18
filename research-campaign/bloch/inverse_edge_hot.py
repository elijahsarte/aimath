"""OpenAI Codex. Refine the four endpoints controlling the integrated test."""
from inverse_edge_integral import Q,SPECIAL,sharpen,params,cost,THRESHOLD,interval_passes
from inverse_renew import CHAIN,price_grid,base,FILE,json,NEW,refine,price,pack
from pathlib import Path

HOT=Path(__file__).with_suffix('.json')
KEYS=(59,64,128,246)
LEVEL=Q('.4517912514')
OFFSET=Q('.0177366690894')


def original():
    return base()|json.loads(FILE.read_text())|json.loads(NEW.read_text())


def generate():
    data=price(original(),KEYS,target=Q('.452'),rounds=7)
    return {str(k):data[str(k)] for k in KEYS}


def check():
    assert __debug__
    rows=json.loads(HOT.read_text())
    assert set(map(int,rows))==set(KEYS) and pack(rows,CHAIN)==rows
    p=price_grid(CHAIN,original()|rows)
    l=sharpen(refine(p))
    assert len(p)==len(l)==24 and all(c>LEVEL and 0<w<1 for c,w,_ in l)
    for i in range(24):
        if i not in SPECIAL:
            assert interval_passes(p,l,i,LEVEL,OFFSET)
            continue
        c,w,a,k,m,first_low=params(p,l,i)
        assert (c-LEVEL)*(1-w*w/6)>m*w**k
        lo,hi=(map(Q,('.0402871424','.04096893315')) if k==2 else
               map(Q,('.02925650581','.13983101416')))
        assert 0<min(lo,hi)<=max(lo,hi)<a and lo+hi>w
        for j,low in ((i,first_low),((i+1)%24,not first_low)):
            x=max(v-u*(LEVEL-THRESHOLD) for v,u in p[j][1])+OFFSET*l[j][2]
            gap=x-LEVEL-cost(lo if low else hi,c,w,a,k,m,low,LEVEL)
            assert gap>0
            print(i,low,float(gap),flush=True)
    print('shifted',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
