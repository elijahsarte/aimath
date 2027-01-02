"""OpenAI Codex. Interpolate the slope and price the antipodal derivative."""
from math import factorial
from inverse_contact_tail import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,
    V,FOURTH,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper,turn,remote,
    END,SAMPLE,moment,parameters)
from inverse_contact_mean import moment as first

from inverse_contact_mix import east as previous,mixed as earlier

U=Q(10)
T=Q(4)
DATA={
    Q(88941,10**6): (89,Q(281330,10000),
        58790837498, -2026470744, 2436744858, -1049678942, -57390653, -826120538, -220903921, 6845474,
        -311453129, 735454990, 41978751, 136149075, 1, -1, 1353594257, 0,
        172826527, 805434484, 26200477, -270249812, -3, -2, 12643749755, 19,
        646370967, 400994427, 2118020934, 707653454, 786780509, -220547871, 812004968, -708340479,
        853864062, 225869532, -43120200, 275348494, 899381661, 22717439, -161276175, -92913155,
        676441338, -297646178, 2751985174, -780230527, 754610804, 341341466, 604196131, 594669669,
        875264587, -86697594, -27322007, -317663520, 877796224, 173336700, -124359940, 167589715,
        -283772946, -720829148, 35517791, -259434416, 0, 0, 478681840, 0,
        -135851411, 838886462, -88253482, 55332246, 421808420, -337493295, 17993569634, 1379461795,
        431130266, 436066867, 8877282401, -792436168, -3, -1, 3331409891, -1,
        -415652505, -411689959, 907855054, -274142085, 0, 0, 220775826, 0,
        0, -1, 6640514668, 0, -443399258, 485024869, 361065001, 112540354,
        22, 1, 31691682831, -313, 1, 0, 315880224160, 15,
        0, 0, 192192948130, 909, 310561786, 689195798, 629323557, -528262916,
        24868708, 852266994, -108827751, -85694119, 139793087, -796540432, -54536629, 369378543,
        899216905, 73151323, -171279569, -6530045, 892109515, -30015621, -122171593, -192718694,
        892232524, 122863226, -160461672, 76940468, 1, 0, 343322399570, 313,
        11, 1, 18762942955, -471, 816073498, 281599667, 138010422, 413358575,
        310965321, -664230043, 743413750, 669708593, 843997265, -149363982, 198106844, -485757136,
        431130262, 436066866, 1479134543, -132035880,
    ),
    Q(94929,10**6): (95,Q(281129,10000),
        59139486742, -1944828590, 3153212827, -1110772747, -59220738, -825286654, -225982202, 3651476,
        -309305842, 738607474, 38873967, 132459153, 13, 0, 1353437084, 0,
        172580317, 806109208, 26081595, -266429441, -1, 0, 12643758294, 24,
        645341185, 404319687, 2078120685, 698785192, 787593520, -216369024, 825294067, -716620962,
        852926677, 230235679, -43719371, 271726611, 899241988, 27516722, -160635640, -93349471,
        677266283, -294067711, 2801148665, -788845268, 753497803, 345101563, 591619297, 586078060,
        875622272, -81980190, -26521690, -319186110, 877028788, 177889757, -123842383, 165406440,
        -286642200, -717339374, 42653364, -268761883, 0, 0, 478681843, 0,
        -134431898, 840060245, -86940675, 53231225, 421248862, -334001508, 18543101473, 1412208662,
        430854031, 439253095, 8526171729, -766059531, 0, -6, 3330523909, 0,
        -415291561, -405668323, 964541767, -284156006, 0, 0, 220980539, 0,
        -1, 1, 6640402218, 0, -443331181, 491418663, 342491638, 108898851,
        45, 1, 31691716762, -34, 0, 0, 315881771330, -314,
        -1, 0, 192194080470, 5, 309856743, 690417063, 622567294, -523452106,
        25347918, 852857905, -106546908, -84738470, 139205434, -796174162, -57573470, 375894502,
        898852795, 77915247, -170468507, -7189164, 892210137, -25227609, -121661246, -193349166,
        891658606, 127546274, -159619639, 75709256, 0, 0, 343322498960, -103,
        -4, 1, 18762896878, 1, 815008144, 285707741, 134333164, 407601936,
        311203779, -663293708, 755362005, 680826934, 844614696, -144821700, 201115140, -489623209,
        430854028, 439253097, 1594794748, -143289131,
    ),
    Q(100914,10**6): (101,Q(280893,10000),
        59523998020, -1853616576, 3872916980, -1172897356, -61063664, -824454786, -231150172, 289871,
        -307190967, 741684156, 35972762, 128930768, 13, 0, 1353420123, 0,
        172314865, 806786153, 25935244, -262738582, 0, 0, 12643728238, 136,
        644303954, 407641513, 2038556493, 689847888, 788398245, -212168028, 838513642, -724802724,
        851971311, 234597716, -44278950, 268005865, 899079649, 32329835, -159904730, -93716879,
        678085421, -290475018, 2850815640, -797430970, 752375969, 348854205, 579062972, 577397012,
        875962602, -77239840, -25724968, -320523610, 876240250, 182442972, -123254196, 163157942,
        -289482640, -713838864, 50229906, -278413649, 0, 0, 478681845, 0,
        -133056811, 841208247, -85652899, 51239147, 420644523, -330484945, 19117920362, 1446083214,
        430559363, 442438875, 8430999162, -762708213, -38, 3, 3330477500, 0,
        -414878183, -399750912, 1024491755, -294547053, 0, 0, 221000126, 0,
        24, 1, 6640346398, 0, -443192676, 497743001, 325194548, 105456041,
        0, 0, 31691709016, 2, -1, 0, 315881771380, 14,
        1, 0, 192194077870, -40, 309140599, 691640031, 616019253, -518861695,
        25796641, 853444731, -104360921, -83790802, 138609608, -795817705, -60708303, 382559821,
        898465368, 82688362, -169560903, -7830496, 892289995, -20421025, -121089217, -193851331,
        891061870, 132233965, -158688473, 74452015, 0, 0, 343322499290, 8,
        0, 0, 18762890935, -4, 813929354, 289808504, 130657671, 401730598,
        311434855, -662364962, 767684942, 692248243, 845219483, -140254408, 204026409, -493292003,
        430559363, 442438876, 1460477199, -132121704,
    ),
}

def support(t):
    degree,bound,l,m,n,j,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,j,*data])
    lam,mu,eta,chi=Q(l,D),Q(m,D),Q(n,D),Q(j,D)
    assert len(data)==152 and 1<lam<70 and -3<mu<0 and abs(eta)<4 and abs(chi)<2
    rows=list(zip(*[iter(data)]*4,strict=True))
    rho=Q('.967')
    assert __debug__ and N==360 and D==10**9 and R==Q('.59')
    assert 0<t<END and (72*END)**110/factorial(110)<Q(1,10**40)
    assert 0<t<=Q('.11') and (72*t)**80/factorial(80)<Q(1,10**40)
    r=Q(degree,2000)
    cs,sn=(1-r*r)/(1+r*r),2*r/(1+r*r)
    assert max(abs(t-2*v) for v in signed_angle(r))<Q(1,10**6)
    power=cs,sn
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
        power=mul(power,(cs,sn))
        p,q=power
        dx,dy=moment(k,t)
        hx,hy=first(k,t)
        x=(1-k)*(a-XI*k*b+U*hx+T*dx)
        y=(1-k)*(U*hy+T*dy)
        x-=(lam*a+mu*(p-k*b*cs)+eta*(k*b*sn-k*q))/(k+1)
        y-=(chi*k*a+mu*(q-b*sn)+eta*(k*p-b*cs))/(k+1)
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
    nu=(U+T)
    result=R*(1+nu+cost+upper(e[0])+upper(C*ss)+nu*upper(C)*approx)
    result+=lam*(S-R)+mu*(Q(".447")-R)+eta*Q(".00055")
    print('mix support',t,'trillionths',result*10**12//1+1,flush=True)
    assert result<bound
    return result

def mixed(c,level,prices,centers):
    a,b,d,e=c
    if SAMPLE not in prices or not (allowed(a,d) and allowed(b,e)):return False
    low=signed_angle(cot(b,e))[0]
    high=signed_angle(cot(a,d))[1]
    nodes=sorted(DATA)
    if not nodes[0]<=low<=high<=nodes[-1]:return False
    lo=signed_angle(gap(a,e))[0]
    G=gap(b,d)
    if G<=0:return False
    assert 0<=lo<=G and FLOOR<level<S
    A=2*(S-level)/G**2-FOURTH*G**2/4-V*max(abs(2*g/3-XI)for g in (lo,G))
    E=level+K*G**2/2
    slope=V*G**2/6-2*(S-level)/G
    extra=(U+T)*Q(68,8)*max(y-x for x,y in zip(nodes,nodes[1:]))**2
    z=cot(*SAMPLE)
    assert 0<z<1
    base=angle(z)-z**7/7
    beta=base,base+z**9/9
    assert high<beta[0] and beta[1]<Q('.24')
    extra+=T*Q(20,3)*max(abs(z-END) for z in beta)
    step=max(y-x for x,y in zip(nodes,nodes[1:]))
    ds=max(abs(Q(DATA[x][4]-DATA[y][4],D)) for x,y in zip(nodes,nodes[1:]))
    extra+=Q('3.714')*(ds*step/4+Q(4,10**6))+4*V*step**2/8
    values={}
    for node,(degree,bound,l,m,n,j,*_) in DATA.items():
        lam,mu,eta,chi=Q(l,D),Q(m,D),Q(n,D),Q(j,D)
        r=Q(degree,2000)
        cs,sn=(1-r*r)/(1+r*r),2*r/(1+r*r)
        coeff=mu*cs-eta*sn-XI
        assert coeff<0 and lam>1 and mu<0
        value=bound-A-S+(lam-1)*(E-S)-coeff*K*G
        value+=mu*(FLOOR-Q('.447'))-eta*Q('.00055')
        value+=abs(chi)*max(0,K*G+slope)+abs(mu*sn+eta*cs)*K*G**2/4
        values[node]=value+extra
    estimate=max(((y-u)*values[x]+(u-x)*values[y])/(y-x)
                 for x,y in zip(nodes,nodes[1:])
                 for u in (max(x,low),min(y,high)) if low<=u<=high and x<=u<=y)

    H=K
    for lam,mu,xi,limit,_ in parameters():
        value=limit-S+mu*(level+K*high**2/2-Q(".455"))+(mu-xi)*slope
        value+=V*max(abs(lo-xi),abs(G-xi))+FOURTH*G**2/2
        H=min(H,value)

    def lower(k,ends):
        x,y=k
        w=(1+x*x)*(1-y)/(4*(1-x*x*y))
        left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
        right=1-w-left
        l=Q(7,8)*w
        assert 0<w<1 and min(left,right)>=0
        g=gap(x,y)
        ds=(signed_angle(delta(g,gap(b,d)))[0],signed_angle(delta(g,gap(a,e)))[1])
        ss=ends[0]-high,ends[1]-low
        length=max(map(abs,ss))
        assert ss[0]<=ss[1] and ds[0]<=ds[1] and length>0
        h=l*length+max(map(abs,ds))
        outer=max(left*(r-l*s)**2+right*(r+l*s)**2 for r in ds for s in ss)
        p=max(0,ds[0]-l*ss[1],-ds[1]+l*ss[0])
        q=max(0,ds[0]+l*ss[0],-ds[1]-l*ss[1])
        gain=min(left*p*p,right*q*q)*max(0,K-H-V*h/3)
        cost=prices[k]-level-K*outer/2+gain
        return FLOOR+max(0,2*cost/(w*(1-l)**2*length**2)-V*l*length/3)
    return (T*lower(SAMPLE,beta)+
            U*max(lower(k,(0,0))for k in centers if Q(".415")<=k[0]<=Q(".416")))>estimate

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    centers=[k for k in prices if allowed(*k) and cot(*k)==0]
    relevant={k:p[k] for k in prices}
    count=extra=outer=special=far=both=0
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
        if mixed(c,level,relevant,centers) or earlier(c,level,relevant,centers):
            both+=1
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
        if i==depth:return count,outer,extra,special,far,both,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,special,far,both,None



