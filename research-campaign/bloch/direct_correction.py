"""OpenAI Codex. Combine signed tile bounds with regular and cross-edge tests."""
from direct_price import *
from radial_credit import radial
from edge_credit import key,edges,select,N
from disk_credit import credit

def correction(weights,C=Q("1.011")):
    pats=set()
    for a in labels().values():
        pats.update(product(*(u|{0} for u in a)))
    assert len(pats)==106
    # Derive a sharper uniform spectral bound for the chosen deformation.
    assert 1 < C <= Q("1.025")
    for p in pats:
        x,y,_=tensor(weights,p)
        assert (x+y).hi()<=C+1/C
    r=Q('.79')
    cap=r*(alpha.hi()+r**3)/(1+alpha.hi()*r**3)
    rho=Q('.433')
    assert cap<Q('.65') and rho**2+Q(1,4)<Q('.662')**2 and rho*rho<Q(3,16)
    mx=1/((1-r**2)*(Q('.65')-cap)*(1-cap))
    tail=mx*(Q('.662')/r)**N/(1-Q('.662')/r)
    rec={}
    labels(rec)
    center={k:credit(weights,v,16)/C for k,v in rec.items()}
    pairs={}
    for p,q,w,w2,l in edges():
        v=radial(weights,p,q,w,w2,l,tail)*Q('1.025')/C
        for j in range(3):
            for eps in (-1,1):
                def image(u):
                    return key(tuple((j+eps*t)%3 for t in u))[0]
                pair=tuple(sorted((image(w),image(w2))))
                pairs[pair]=max(pairs.get(pair,0),v)
    return select(center,pairs)

if __name__=='__main__':
    assert __debug__
    gain=Q(".00000999140777")  # direct_price.py prerequisite
    extra=correction(AMPLITUDES)
    print(float(extra),float(gain+extra),float(AG/(1+gain+extra)))
    assert AMPLITUDES==[0,5568,8011,6066,1213,3316,2930,0]
    assert extra>Q('.00000069913326')
    assert gain+extra>Q('.00001069054103')
    assert AG/(1+gain+extra)<Q('.471856609051')
