"""Convex dual recombination at a common angular point. Search is untrusted;
all returned rows and weights are independently validated by point_lower50."""
from fractions import Fraction as Q
from collections import defaultdict
from replay_radius47 import sparse
from radius_dual47 import base
from ellipsoid50 import point_lower50
from radius_cover47 import R
NBASE=6*len(base())+12

def blend(a,b,theta):
    assert (Q(a['t']),Q(a['v']))==(Q(b['t']),Q(b['v'])) and 0<=theta<=1
    weights=defaultdict(Q)
    for r,s in ((a,1-theta),(b,theta)):
        for i,w in r['dual']:
            if i<NBASE:k=(0,i)
            else:k=(1,tuple(r['extra'][i-NBASE]))
            weights[k]+=s*Q(w)
    ext=[];dual=[]
    for (kind,k),w in sorted(weights.items()):
        if not w:continue
        if kind: i=NBASE+len(ext);ext.append(list(k))
        else:i=k
        dual.append([i,str(w)])
    return dict(t=a['t'],v=a['v'],extra=ext,dual=dual,witness='0',halfwidth='0')

def search(records):
    vals=sorted([(point_lower50(r,R),i,r) for i,r in enumerate(records)],key=lambda x:x[0],reverse=True)
    best=vals[0]
    for _,i,b in vals[1:3]:
        a=vals[0][2]
        for theta in (Q(1,4),Q(1,2),Q(3,4)):
            r=blend(a,b,theta);v=point_lower50(r,R)
            if v>best[0]:best=(v,-1,r)
    return best[2],best[0],best[1]==-1
