"""OpenAI Codex. Joint support for outer curvature and integrated middle curvature."""
from math import factorial
from inverse_contact_signed import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous,
    V,FOURTH,U2,FLOOR,K,signed_angle,cross,delta)
from inverse_contact_perp import D,R,N,mul,upper

XI=Q(1,400)
DATA={
    Q(9,100): (Q(48674,10000),
        7995613240, 971261908, 1500000000, -218474029, -821835842, -12944930, -28078488, -319460189,
        755448726, 7775142, 32535108, -468416705, 404622894, 103723258, 21526117, -463946705,
        -386169570, 124356686, -25010128, 352689564, -641702519, 173143296, 113783986, 337556773,
        662659922, 172981128, -121354469, 690334409, -299648822, 272370217, -96208503, 879710370,
        129311430, -28204043, 27456928, 783000052, 294204794, 64804085, 87395757, 861704858,
        -117909727, -213299, -59418529, 892537575, 49364235, -34710413, -638700, 887682184,
        -31969896, -27400130, -28813777, 922883554, -183198853, 5566, -32388, 669117798,
        371962566, 254390723, 97121632, -319823026, -750673518, 9206618, -36380333, -220396350,
        823783891, -11964277, 25467153, 252227525, -761982467, 44914733, 92320924, 238269007,
        772669571, 41601985, -91238748, -416176850, -617793821, 44974445, -37553341, -414346720,
        627904096, 39383842, 33998515, 428496831, -348092254, 2187557686, 165576829, 436303878,
        415997692, 1601979445, -142860495, -70074526, 40084, 3330427553, 640535, 1746980,
        -87165, 5392000298, -11561, 373031, 43966, 12021622604, 555786, -69309545,
        1206523, 11108950890, -1071024, -36753376, 868693557, -32164193, -6524622, -29752236,
        -866623041, -35312865, 7450056, 61177038, -857632223, -30298746, 34092046, 52089719,
        860398975, -29002172, -31782359, 803405304, -209571689, 72113627, -90183183, 846624370,
        210903976, -2479473, 57157416, 641445, 226971, 13408218282, -402986, -5724749,
        -136168, 15641617158, 410931, -126506248, 857778839, -25329104, 12435381, -121901116,
        -855928470, -28266604, -13864678, 154325242, -825779449, -7879392, 64348382, 143123365,
        831221611, -8470666, -61285891,
    ),
    Q(1,10): (Q(48622,10000),
        7973343470, 975515117, 1500000000, -219473533, -819785690, -13054814, -28781037, -320288153,
        752200857, 7954696, 33120674, -469752872, 404908890, 100120218, 21060517, -462494153,
        -385066107, 124135898, -24800512, 353571691, -642159835, 167359157, 110068291, 337352128,
        662813655, 174806628, -120978421, 688202239, -298267393, 277013642, -93136563, 880451288,
        128905647, -29192537, 24824025, 783208415, 295369263, 62996394, 89129187, 861337211,
        -116675922, 2357976, -59327500, 892943476, 49032536, -33451619, -3039463, 886892239,
        -31579132, -25731548, -30689841, 920696640, -193890615, 80362, -126491, 668779147,
        374060286, 254971587, 99421226, -320900503, -749340385, 9264357, -35906010, -222779251,
        823204766, -11554049, 24995384, 253816774, -760811990, 45071359, 90847790, 238644741,
        772564886, 41658081, -90272094, -417373494, -616530389, 44307854, -36673761, -415744595,
        625854710, 38819444, 32683158, 425372085, -345879867, 2237349676, 175509446, 437041270,
        418598528, 1585351008, -138924159, -79350970, -19402, 3336456560, -102899, -1290330,
        -317455, 5391995186, 2887, -2439366, 121779, 12021616236, -46584, -16958776,
        219285, 11108586664, 169240, -36775346, 868128679, -32884427, -6925171, -31324243,
        -866612106, -35477644, 6910504, 61083505, -856972105, -31528708, 35129723, 52598203,
        860489446, -28672785, -31949229, 801102784, -208675659, 77563974, -91105683, 847167722,
        211340727, -4553075, 56409164, -7205957, -208494, 13408212814, 48109, -49957082,
        100917, 15641136813, -153606, -127602059, 857179080, -25723380, 12743037, -123236016,
        -855225223, -28302489, -13846462, 155778198, -824133619, -7615687, 66025138, 143492493,
        830687900, -8492424, -62179268,
    ),
    Q(11,100): (Q(48508,10000),
        8160230212, 1005921287, 1500000000, -218885826, -820172658, -13313116, -29072308, -320900882,
        753271845, 8128597, 32941646, -467594949, 400023254, 106133226, 21475995, -462632539,
        -380061093, 129934335, -25524193, 355247641, -637305564, 172581692, 111084795, 335448649,
        664137330, 172250013, -121302576, 686404775, -297331165, 272574664, -87792234, 873349958,
        166578859, -19267705, 30987913, 771838776, 315035278, 69652570, 80780351, 885849183,
        -48811644, -18175663, -32910570, 891747425, 95586534, -28174896, 9441995, 895973504,
        24780485, -27873638, -11004728, 856965771, -127808935, 8898272, -57655749, 659391939,
        384946799, 254526880, 89726425, -321245964, -747919591, 9776812, -37281244, -221587301,
        822823353, -11915394, 25574760, 255652203, -757917822, 47726240, 93828993, 237295179,
        772612474, 42274647, -91834050, -417460166, -612801060, 46966115, -38374238, -415541313,
        623872584, 40520604, 34275646, 425050284, -341973737, 2262781658, 173668862, 433576011,
        425358704, 1541834321, -148470772, -64280661, 346669, 5573126369, -488680, 572022,
        -88370, 5398499009, -19611, -7158766, 123378, 12016285165, 133653, -73846151,
        366159, 10466531692, -92645, -37330175, 868246671, -32323115, -6735298, -28649919,
        -865749852, -36134156, 7965985, 63287797, -855878277, -31116307, 36028592, 51554439,
        860142545, -28927391, -32116701, 797990699, -212728692, 78078344, -83211637, 836625283,
        239885613, 5878749, 55368778, -1352060, 30937, 13409175102, 11672, -1315469,
        16253, 15648625376, 9453, -127302915, 857115590, -25501698, 12460342, -121571836,
        -855202453, -28825835, -13999803, 157518023, -823212495, -6831680, 66555071, 142466289,
        831028844, -8252324, -61816434,
    ),
}

def moment(k,t):
    # Taylor through degree 79 for 2 integral_0^1 v exp(i k t v) dv.
    if k>72:return 0,0
    term=Q(1)
    x=y=0
    for n in range(0,80,2):
        x+=2*term/(n+2)
        term*=k*t/(n+1)
        y+=2*term/(n+3)
        term*=-k*t/(n+2)
    return x,y

def support(t):
    bound,l,m,n,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,*data])
    lam,mu,nu=Q(l,D),Q(m,D),Q(n,D)
    assert len(data)==152 and 0<lam<10 and XI<mu<2 and nu==Q(3,2)
    rows=list(zip(*[iter(data)]*4,strict=True))
    rho=Q('.967')
    assert __debug__ and N==360 and D==10**9 and R==Q('.59')
    assert 0<t<=Q('.11') and (72*t)**80/factorial(80)<Q(1,10**40)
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
    print('mean support',t,'trillionths',result*10**12//1+1,flush=True)
    assert result<bound
    return result

def integrated(c,level):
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
    prices=[]
    for bound,l,m,n,*_ in DATA.values():
        lam,mu,nu=Q(l,D),Q(m,D),Q(n,D)
        assert lam>=1 and mu>XI and nu>0
        value=bound-A-S+(lam-1)*(E-S)+(mu-XI)*slope
        value+=mu*(level-U2)+nu*(extra-FLOOR)
        denom=nu-mu*high**2/2
        assert denom>0
        prices.append(value/denom)
    return high**2*max(0,max(prices))/2

def zero(c,k,middle):
    a,b,d,e=c
    x,y=k
    assert allowed(x,y) and cot(x,y)==0
    w=(1+x*x)*(1-y)/(4*(1-x*x*y))
    assert 0<=w<=1
    r=angle(max(abs(delta(gap(x,y),gap(a,e))),abs(delta(gap(x,y),gap(b,d)))))
    return (1-w)*K*r*r/2+w*middle

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    centers=[k for k in prices if allowed(*k) and cot(*k)==0]
    count=extra=outer=special=0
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
        if m is not None and any(zero(c,k,m)<=p[k]-level for k in centers):
            special+=1
            continue
        if i==depth:return count,outer,extra,special,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,special,None



TARGET=Q('.4527472')

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    for t in DATA:support(t)
    assert cover(joint(transfer(p)),TARGET,46)==(40,5,39,5,None)
    print('conditional eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    from inverse_contact_cancel import previous as rotated, east as cancelled
    from inverse_contact_perp import east as perpendicular
    p=north(pair(exterior()))
    rotated(p)
    cancelled(p)
    perpendicular(p)
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
