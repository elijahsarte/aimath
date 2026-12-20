"""OpenAI Codex. Extend joint integral support to a remote middle sample."""
from math import factorial
from functools import cache
from inverse_contact_mean import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous,
    V,FOURTH,U2,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper)
from inverse_contact_perp import parameters

END=Q('.232')
SAMPLE=Q('.35'),Q('.975')
DATA={
    Q(9,100): (Q(94665,10000),
        20317397056, 568733908, 4000000000, -338652070, -713702565, 32966346, -79080842, -245163773,
        806193871, -14015071, 40423821, -456703828, 483659713, 147946245, 54246746, -480819283,
        -627906974, 24435568, -15053940, 417098053, -301516269, 1132994413, 72551237, 632843834,
        429218287, 632838261, 205382921, 886990388, -5711481, -35204567, -83972064, 879487215,
        186409916, -50501772, 39132479, 852503367, 246360408, -28758853, 85620973, 797298670,
        -171403507, 254579315, -239983768, 892384809, 126491286, -61459356, 4105840, 895044449,
        63184241, -60519831, -37209323, 689599205, -263340031, 727315242, -206348994, 742624938,
        372067172, 190603638, 190859337, -216716499, -812314331, -22820701, -50302600, -367283647,
        698223990, 30728645, 53848249, 358500381, -632619350, 293720695, 191069730, 312711444,
        683829914, 294406172, -225410339, -446558004, -384926904, 318681940, -72501301, -697474434,
        326208284, 9175350, -2572276, 418187369, -301231463, 5448217495, 354884580, 425538500,
        459924146, 3147803477, -328932030, -863902329, 131859670, -2235, -31410, -285175226,
        55065874, 192060, -17316, -79798202, -251260, 13089389396, 1918768, 1392238,
        -1020815, 12026518716, -5856484, -16287729, 863410130, -47976976, -23746777, 244749893,
        -762823874, 61101106, 148929966, 16317558, -856989893, -58748938, 33208188, 92144771,
        843816580, -29114545, -77908336, 857366797, -83399971, 37380599, -161401469, 810467279,
        309344302, 34479969, 134309331, -70688366, 1610790, 12531326427, 1775128, -10985405,
        545002, 13314818215, 2839728, -127082773, 853244705, -39273783, 14936142, -97653643,
        -852483310, -52607549, -16314354, 129362621, -830358268, -28152299, 90680198, 202129098,
        790594814, 46975220, -141537051,
    ),
    Q(1,10): (Q(93628,10000),
        168441931000, 10889478005, 4000000000, -318721949, -744761244, 102419833, -389607635, -299132560,
        763138929, 29797363, 336658437, -468102725, 407043542, 2659156718, 575944509, -418428255,
        -607743776, 733082005, -582361003, 407018218, -324762518, 12224107326, 1067319678, 647103394,
        418446126, 908546490, 316539447, 891256213, -11732005, -32890884, -68006316, 882621958,
        171673260, -57901251, 43132569, 860267569, 231106786, -31314158, 83650217, 820849523,
        -161747323, 145312361, -181628799, 895617335, 111561148, -62830949, 2622257, 898697746,
        50922359, -53877936, -33021884, 722435699, -257046681, 565897270, -211722229, 758908144,
        355045988, 208127541, 234414073, -204633418, -821360647, -119632588, -213822654, -409034578,
        629396659, 567040960, 522655952, 361634809, -616749707, 1231977554, 742524678, 313051293,
        681474376, 971581250, -770345559, -465103790, -383000418, 3337958386, -666370797, -757144746,
        262167504, 45675347, -27339505, 793495623, -468109487, 1010034, 737304, 417571711,
        462656057, 7324935665, -973963710, -768913780, -233402134, 40684829, 25822891, -88520545,
        1120982, 31724815665, -4905850, -89150311, 1179333, 315428802210, 158486215, -89082361,
        1142367, 191668350760, -62664899, -51110342, 857493647, -213748753, -34942687, 254406075,
        -754986779, 248548128, 510452519, 23126346, -857484667, -190660115, 121742039, 71769656,
        844961655, -144209480, -249381181, 868785535, -80842784, 13103993, -116447918, 822192629,
        291220948, 27697659, 144674951, -89086006, 1136058, 342578489770, -147537317, -88670559,
        1139009, 18806819863, 313593, -175237737, 833116562, -159745426, 155375110, -90245952,
        -855736024, -197826159, -49120270, 138013455, -827329500, -73966056, 308482743, 194584173,
        792011926, 126141605, -485369725,
    ),
    Q(11,100): (Q(92376,10000),
        221625723150, 16912254979, 4000000000, -325653683, -739814934, 162818852, -532277949, -304766153,
        759380564, 62157983, 467249240, -467745899, 402656770, 4008795178, 842189048, -422331624,
        -602655925, 1053561730, -804088378, 406033679, -327105875, 14091143390, 1250981877, 648842434,
        418208765, 992291087, 350102532, 869303606, -76619840, 9270923, -120321853, 822663409,
        289106469, 27289110, 154297111, 883227721, 169965884, -56505312, 41116152, 823752112,
        -159468750, 132939935, -172472496, 895691977, 112713473, -60343017, 3666420, 898662997,
        53995462, -54199051, -30456895, 726754576, -255566847, 547231164, -211902671, 860237101,
        228201109, -35452641, 88832091, -212844186, -817626517, -147080739, -300395077, -411748093,
        625116849, 832167652, 736895773, 359733969, -615089709, 1571344607, 944611847, 310346721,
        683755133, 1167092365, -955510622, -467397914, -379831069, 4780008571, -913630064, -755952762,
        258239496, 68745381, -41456002, 797865160, -457735252, 1160639, 693888, 416344087,
        464667689, 8475347117, -1169220563, -769779597, -231283630, 57101770, 38140209, -85822979,
        1452055, 342056745080, -22093466, -85829642, 1454149, 625798146760, -20744022, -85792776,
        1452195, 501960410680, -55316392, -59176253, 857428620, -276463386, -24987276, 251276422,
        -755800790, 306281372, 646758707, 16768248, -857700780, -250031836, 146474291, 64378061,
        846764440, -197837191, -298096752, 893039718, -7161400, -33283244, -61130433, 760796311,
        353670088, 214992348, 247809874, -85813817, 1446778, 652934924990, -71044081, -85822686,
        1458192, 329138321580, -39210511, -182730096, 830905491, -200598769, 222209336, -97894389,
        -853926893, -260057658, -78825141, 133156675, -828709043, -102229987, 384124795, 189209544,
        794698726, 132407448, -602081309,
    ),
}

@cache
def moments(t):
    result=[]
    for j in range(110):
        value=2*((j+1)*t**(j+2)-(j+2)*END*t**(j+1)+END**(j+2))
        result.append(value/((t-END)**2*factorial(j+2)))
    return result

def moment(k,t):
    if k>72:return 0,0
    terms=moments(t)
    x=y=0
    for j in reversed(range(0,110,2)):
        x=terms[j]-k*k*x
        y=terms[j+1]-k*k*y
    return x,k*y


def support(t):
    bound,l,m,n,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,*data])
    lam,mu,nu=Q(l,D),Q(m,D),Q(n,D)
    assert len(data)==152 and 1<lam<230 and XI<mu<20 and nu==4
    rows=list(zip(*[iter(data)]*4,strict=True))
    rho=Q('.967')
    assert __debug__ and N==360 and D==10**9 and R==Q('.59')
    assert 0<t<END and (72*END)**110/factorial(110)<Q(1,10**40)
    cost=total=0
    for x,y,a,b in rows:
        norm=upper(Q(a*a+b*b,D*D))
        r2=Q(x*x+y*y,D*D)
        assert r2<rho*rho
        u=r2/rho**2
        total+=norm**2*u**N/(1-u)
        cost+=norm/(1-r2)-Q(a,D)
    powers=[(x,y) for x,y,a,b in rows]
    e=[]
    rounding=10**32
    for k in range(2,N):
        sx=sy=0
        for i,(x,y,a,b) in enumerate(rows):
            powers[i]=mul(powers[i],(x,y))
            u,v=mul(powers[i],(a,b))
            sx+=u
            sy+=v
        a=(1,0,-1,0)[k%4]
        b=(0,1,0,-1)[k%4]
        dx,dy=moment(k,t)
        x=(1-k)*(a-XI*k*b+nu*dx)-(lam*a+mu*(1-k*b))/(k+1)
        y=(1-k)*nu*dy
        den=D**(k+1)
        rx=abs(x*R**k-Q(sx,den))*rounding//1+1
        ry=abs(y*R**k-Q(sy,den))*rounding//1+1
        e.append(Q(rx*rx+ry*ry,rounding**2))
    u=R**2/rho**2
    ratio=u*(1+Q(1,N))**4
    assert ratio<1
    tail=39*(total+4*u**N*N**4/(1-ratio))
    ss=tail+sum(v/rho**(2*k) for k,v in enumerate(e[1:],3))
    C=(1-rho**2)**-2-1
    approx=Q(1,10**40)*sum(k*R**k/rho**k for k in range(2,73))
    z=R/rho
    approx+=z**73*(73/(1-z)+z/(1-z)**2)
    result=R*(1+nu+cost+upper(e[0])+upper(C*ss)+nu*upper(C)*approx)
    result+=lam*(S-R)+mu*(U2-R)
    print('tail support',t,'trillionths',result*10**12//1+1,flush=True)
    assert result<bound
    return result

def remote(c,level,middle):
    a,b,d,e=c
    if not (allowed(a,d) and allowed(b,e)):return None
    low=signed_angle(cot(b,e))[0]
    high=signed_angle(cot(a,d))[1]
    nodes=sorted(DATA)
    if not nodes[0]<=low<=high<=nodes[-1]:return None
    lo=signed_angle(gap(a,e))[0]
    G=gap(b,d)
    if G<=0:return None
    assert 0<=lo<=G and FLOOR<level<S
    A=2*(S-level)/G**2-FOURTH*G**2/4-V*max(abs(2*g/3-XI)for g in (lo,G))
    E=level+K*G**2/2
    slope=V*G**2/6-2*(S-level)/G
    extra=Q(68,8)*max(y-x for x,y in zip(nodes,nodes[1:]))**2
    beta=signed_angle(cot(*SAMPLE))
    extra+=Q(20,3)*max(abs(z-END) for z in beta)
    prices={}
    for node,(bound,l,m,n,*_) in DATA.items():
        lam,mu,nu=Q(l,D),Q(m,D),Q(n,D)
        assert lam>=1 and mu>XI and nu>0
        value=bound-A-S+(lam-1)*(E-S)+(mu-XI)*slope
        value+=mu*(level+middle-U2)+nu*(extra-FLOOR)
        prices[node]=value/nu
    estimate=max([0]+[((y-u)*prices[x]+(u-x)*prices[y])/(y-x)
                      for x,y in zip(nodes,nodes[1:])
                      for u in (max(x,low),min(y,high)) if low<=u<=high and x<=u<=y])
    assert high<beta[0] and beta[1]<Q('.24')
    r=angle(max(abs(delta(gap(*SAMPLE),gap(a,e))),abs(delta(gap(*SAMPLE),gap(b,d)))))
    x,y=SAMPLE
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    return w*(beta[1]-low)**2*estimate/2+(1-w)*K*r*r/2

def turn(c,k,middle,level):
    a,b,d,e=c
    x,y=k
    assert allowed(x,y) and cot(x,y)==0
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
    right=1-w-left
    l=Q(7,8)*w
    assert min(w,left,right)>=0 and l<1
    g=gap(x,y)
    ds=(signed_angle(delta(g,gap(b,d)))[0],signed_angle(delta(g,gap(a,e)))[1])
    ends=signed_angle(cot(b,e))[0],signed_angle(cot(a,d))[1]
    assert 0<ends[0]<=ends[1] and ds[0]<=ds[1]
    alpha=ends[1]
    shift=l*alpha
    h=shift+max(map(abs,ds))
    def squares(t,s):
        return left*(t+l*s)**2+right*(t-l*s)**2
    outer=max(squares(t,s)for t in ds for s in ends)
    lo=signed_angle(gap(a,e))[0]
    G=gap(b,d)
    assert G>0 and 0<=lo<=G
    slope=V*G**2/6-2*(S-level)/G
    bound=K
    for lam,mu,xi,limit,_ in parameters():
        value=limit-S+mu*(level+middle-U2)+(mu-xi)*slope
        value+=V*max(abs(lo-xi),abs(G-xi))+FOURTH*G**2/2
        bound=min(bound,value)
    p=max(0,ds[0]+l*ends[0],-ds[1]-shift)
    q=max(0,ds[0]-shift,-ds[1]+l*ends[0])
    gain=min(left*p*p,right*q*q)*max(0,K-bound-V*h/3)
    charge=(1-l)**2*(middle+V*l*alpha**3/6)
    return K*outer/2-gain+w*charge

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    centers=[k for k in prices if allowed(*k) and cot(*k)==0]
    count=extra=outer=special=far=0
    while stack:
        c,i=stack.pop()
        a,b,d,e=c
        if (3-a*a)*a*a*d>1-3*a*a:continue
        if (B-level)**2>=(1+gap(b,d)**2)*(B-S)**2 or any(distance(c,k)<=h for k,h in prices.items()):
            count+=1
            continue
        if midpoint(c,level):
            outer+=1
            continue
        if any(cross(c,k,level)<=p[k]-level for k in prices):
            extra+=1
            continue
        m=integrated(c,level)
        if m is not None and any(turn(c,k,m,level)<=p[k]-level for k in centers):
            special+=1
            continue
        if m is not None and SAMPLE in prices and remote(c,level,m)<=p[SAMPLE]-level:
            far+=1
            continue
        if i==depth:return count,outer,extra,special,far,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,special,far,None



TARGET=Q('.4527485')

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    assert XI==Q(1,400) and Q('.11')<END<Q('.24')
    assert allowed(*SAMPLE) and min(DATA)==Q('.09') and max(DATA)==Q('.11')
    for t in DATA:support(t)
    assert cover(joint(transfer(p)),TARGET,46)==(40,1,107,4,94,None)
    print('conditional eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    from inverse_contact_cancel import previous as rotated, east as cancelled
    from inverse_contact_perp import east as perpendicular
    from inverse_contact_signed import east as signed
    p=north(pair(exterior()))
    rotated(p)
    cancelled(p)
    perpendicular(p)
    signed(p)
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
