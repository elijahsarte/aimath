"""OpenAI Codex. Low-value comparison for the moving triple."""
from inverse_edge_band32 import Q,I,J,P1,interval_lower,split
from inverse_slope_cover import slope,THIRTEEN,bounds,bound,cap

P2=Q('1.769')
LOW=Q('.4256')
HIGH=Q('.67768')
CUT=Q('.453')

def validate():
    a,b=bounds()
    assert LOW<a<b<HIGH and slope(THIRTEEN)<P1 and bound()<P2

def charge(u,b):
    assert b>=0
    if u>=0:
        return u*(HIGH-LOW)+b*P1
    x=min(P1,-b*P2/u)
    return b*x+u*x*x/(2*P2)

def jets(cell,axis):
    a,b,d,e=cell
    assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1 and axis in (0,1)
    t=J(I(a,b),int(axis==0))
    v=J(I(d,e),int(axis==1))
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    g2=J(0) if axis else -4/(1+x)
    g3=2*t/(1+x*v*v) if axis else 2*(v-1)*(1-x*v)/((1+x*v*v)*(1+x))
    return ((w1,J(0)),(w2,g2),(w3,g3))

def conditioned(rows,base,rate):
    assert rate>=0
    total=rate*(CUT-LOW)
    for w,g in rows:
        h=g-base
        u=w.dd.b-rate*max(0,w.x.a)
        b=(2*w.d*h.x+w.x*h.d).mag()
        total+=charge(u,b)+P2*max(0,w.x.b)*h.x.mag()**2
    return total

def vertical(cell,velocity,rate):
    a,b,d,e=cell
    def piece(u,v):
        base=J(velocity)
        return conditioned(jets((a,b,u,v),1),base,rate)
    return max(piece(u,v) for u,v in split(d,e,4))

def panel(p,a,b,d,e,n=8):
    def line(x,y,z):
        row=(a,b,z,z)
        k=min(cap(row,0),conditioned(jets(row,0),J(-2*(1-z)),8*(1-z)))
        def at(t):
            return (min(CUT,p[a,z])*(b-t)+min(CUT,p[b,z])*(t-a))/(b-a)-k*(t-a)*(b-t)/2
        return min(CUT,interval_lower(at(x),at(y),k,y-x))
    floors=[]
    for x,y in split(a,b,n):
        k=vertical((x,y,d,e),(x+y)/2-Q('.15'),Q(1))
        floors.append(interval_lower(line(x,y,d),line(x,y,e),k,e-d))
    return min(floors)

LAST=Q(2,5),Q(17,40),Q(9,10),Q(19,20)

def final():
    from inverse_clip_east import FOCUS,json,point
    from inverse_clip_sharp import TARGET
    from inverse_clip_blend import NEW,FILE
    from inverse_slope_cover import corners
    validate()
    keys=set(corners(LAST))
    prices={}
    for h,row in (line for f in (FOCUS,NEW,FILE) for line in json.loads(f.read_text())):
        k=tuple(map(Q,row[0]))
        if k in keys:
            prices[k]=max(prices.get(k,Q(0)),point(row,TARGET,Q(h)))
    assert set(prices)==keys
    print("prices",list(map(float,prices.values())),flush=True)
    floor=panel(prices,*LAST)
    print("last floor",floor*10**12//1,flush=True)
    return floor

LEVEL=Q('.45259336')

def exterior():
    from inverse_clip_sharp import exterior as previous
    prices=previous()
    assert len(prices)==32 and min(prices,key=prices.get)==LAST
    assert prices[LAST]>Q('.45257412')
    prices[LAST]=max(prices[LAST],final())
    assert min(prices.values())>LEVEL
    return prices

if __name__=='__main__':
    assert __debug__
    exterior()
