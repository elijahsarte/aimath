"""OpenAI Codex. Transfer interior edge prices into the adjacent outer strips."""
from inverse_edge_velocity import (Q,J,I,P0,P1,XS,V,W,FILE,OUT,DATA,json,
                                   reprice,cap,interval_lower,split)
from inverse_edge_full32 import (SPLIT,shifted,rectangles,patch,NEW,extend,advance,interior)

def adjusted(a,b,d,e,beta):
    assert 0<a<b<=Q(".425") and Q('.9')<=d<e<=1
    t=J(I(a,b))
    v=J(I(d,e),1)
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    total=0
    for w,h in ((w1,J(-beta)),(w2,J(-beta)),(w3,2*t/(1+x*v*v)-beta)):
        total+=P0*w.dd.mag()+P1*(2*w.d*h.x+w.x*h.d).mag()
        total+=max(Q(0),w.x.b)*Q('1.769')*h.x.mag()**2
    return total

def panel(p,a,b,u,v,s,n=8):
    def line(x,y,z):
        if z==1:
            return s
        k=cap((a,b,z,z),0)
        def at(t):
            return (p[a,z]*(b-t)+p[b,z]*(t-a))/(b-a)-k*(t-a)*(b-t)/2
        return interval_lower(at(x),at(y),k,y-x)
    floors=[]
    for x,y in split(a,b,n):
        beta=(x+y)/2-Q('.12')
        k=max(adjusted(x,y,d,e,beta) for d,e in split(u,v,4))
        floors.append(interval_lower(line(x,y,u),line(x,y,v),k,v-u))
    return min(floors)


def joined(p,s):
    grid=[(Q(1,5),Q(1,4)),(Q(1,4),Q(11,40)),*zip(XS[-3:],XS[-2:])]
    bot=Q('.9')
    t={x for pair in grid for x in pair}
    prices={(x,bot):p[x,bot] for x in t}
    for file in (FILE.with_name('inverse_subarc.json'),DATA,OUT):
        rows=[r for r in json.loads(file.read_text()) if Q(r[0][0]) in t and Q(r[0][1]) in (bot,V)]
        for k,v in reprice(rows,s).items():
            prices[k]=max(prices.get(k,v),v)
    assert len(grid)==4 and len(prices)==12
    return {(a,b,bot,V):panel(prices,a,b,bot,V,s) for a,b in grid}


def outer(p):
    shifted()
    floors=rectangles(split_value=SPLIT)
    extra=patch(json.loads(NEW.read_text()),split_value=SPLIT)
    more=joined(p,SPLIT)
    assert len(extra)==3 and len(more)==4 and not (extra.keys()&more.keys())
    assert (extra.keys()|more.keys())<=floors.keys()
    for cell,v in (extra|more).items():
        floors[cell]=max(floors[cell],v)
    assert len(floors)==32
    for c,v in sorted(floors.items(),key=lambda z:z[1])[:6]:
        print('floor',tuple(map(str,c)),float(v),flush=True)
    return min(floors.values())


LEVEL=Q('.451922')


def check():
    assert __debug__ and LEVEL<SPLIT<Q('.452')
    p=interior()
    bound=outer(p)
    assert bound>LEVEL
    extend(advance(p))
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
