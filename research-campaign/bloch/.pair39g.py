"""OpenAI Codex. Interpolate the slope and price the antipodal derivative."""
from math import factorial
from inverse_contact_tail import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,
    V,FOURTH,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper,turn,remote,
    END,SAMPLE,moment,parameters)
from inverse_contact_mean import moment as first

from inverse_contact_mix import east as previous,mixed as earlier

U=Q(5)
T=Q(4)
DATA={
    Q(88941,10**6): (89,Q(186165,10000),
        150271769200, 7320442235, 289912070, -1523784603, -45485453, -855706227, -225271994, 28383460,
        -177769588, 833919248, -132587200, 149434087, 812090298, -184462292, 411143704, -520574202,
        322389651, 677857077, 995919018, -782303113, -61826414, 1319596, 63320658061, -34646221,
        -416733323, 611632080, 603873341, 472509354, -310763804, -749320268, 70834392, -372231415,
        662575158, 393789041, 1557768137, 600345835, 867416108, -90778123, -2428644, -331069832,
        -463732961, -352603828, 3170099519, -517600321, -305541864, 758387214, 53474526, 308031261,
        700230137, -279956390, 1640299316, -579775758, 778276182, 318302240, 357462220, 496482616,
        -178661490, -828714488, -158456224, -179242706, 890805824, -4085746, -148529949, -157277268,
        -50439534, 860402196, -189972118, -19618877, -70336395, 1354421, 142995965340, -8731456,
        -67878269, 1389007, 121094973500, -36291313, -90033453, 1620900, 11260626316, 925716,
        -422553929, -596320709, 740527595, -562082966, 218960623, -776119764, 161348001, 520273055,
        -68403755, 1292282, 134853729020, 1585570, -467320651, 374919991, 2491385057, 404308794,
        -68483512, 1331811, 129988207330, 33577764, -68877874, 1240829, 437422631150, -33303554,
        -68030287, 1300066, 319530177750, -32771732, 431542478, 439155294, 10200435420, -1066322133,
        75027263, 847988434, -137690753, -216806955, 343928184, -642413095, 1153969735, 789754273,
        893397783, 77166198, -185562232, -5448604, 878541166, 156456098, -152245773, 143726633,
        843391124, 236789253, -18755859, 310409103, -69875766, 1312058, 462616624260, -3044737,
        -70873323, 1354020, 149811394600, 18784997, 200558582, 793294065, 108933840, -455028920,
        415465379, -331359764, 17587742320, 1344484941, 86602171, -839998348, -150089738, 263014232,
        -67929291, 1194312, 72299784385, -6593992,
    ),
    Q(94929,10**6): (95,Q(186006,10000),
        175875467030, 9352445318, 1040731762, -1658799780, -45858641, -855359368, -260039057, 30772361,
        -182455094, 831953356, -148634759, 180697923, 813368060, -179927314, 416853051, -528545879,
        320850998, 679459941, 1096372950, -871378073, -54683520, 1186853, 100704849400, 33300138,
        -419310994, 607825177, 738746472, 558011965, -311728791, -748020428, 89333562, -442619021,
        662958296, 397419529, 1537936288, 607714872, 868124999, -86096614, -1708673, -334845648,
        -464755670, -350666076, 3808375441, -599192820, -309783184, 755090179, 75252087, 365022042,
        701769029, -276098010, 1688571644, -597065927, 778362257, 321737694, 345760211, 494353381,
        -179599054, -827927350, -183579598, -212856831, 891097923, 536165, -148657402, -159343001,
        -54701673, 859952692, -217420803, -15010740, -68278762, 1247426, 183924776290, 33933941,
        -69181413, 1304444, 162780570060, -10463496, -50009436, 486963, 26395033260, 3677357,
        -422400762, -593472569, 919449380, -688243200, 220419858, -774456668, 189166546, 596457490,
        -69359013, 1692299, 175482393660, 2229651, -469076325, 372400890, 2979160819, 454423610,
        -70421198, 1276529, 169233872520, 33364728, -72204551, 1306303, 479645866220, 8322373,
        -70216110, 1294037, 361594632460, -16442449, 430891450, 443825193, 10520057226, -1110493748,
        71581754, 848717357, -159625008, -238610642, 345289558, -639175918, 1333168683, 895889883,
        893387242, 81584057, -185943539, -7408496, 878350860, 160562348, -153751934, 141139560,
        843233511, 240525703, -23308140, 306865515, -72636549, 1222316, 502235230360, 31004456,
        -67845408, 1412355, 190570550280, 119532721, 198061336, 794651977, 114278179, -506970511,
        414695623, -330775523, 18845329060, 1473843800, 87160886, -839400942, -172105229, 301886492,
        -69072044, 1232733, 111128038880, 6608604,
    ),
    Q(100914,10**6): (101,Q(185763,10000),
        205825308190, 11771487164, 2061145076, -2078378438, -47993435, -854676816, -303552919, 31783944,
        -183923843, 831651912, -168514658, 208179418, 815613308, -174072648, 418694721, -533226100,
        319060216, 679873637, 1240183963, -996910542, -68280272, 1510227, 144887062610, -16503467,
        -419049196, 606118907, 885735837, 668075726, -313744791, -746133506, 111188450, -526802724,
        661577950, 401363640, 1565426703, 614534191, 869473126, -80007704, -2722872, -334157023,
        -462801057, -348991822, 4674247864, -754488854, -310438720, 754245081, 88599336, 426947923,
        705585080, -271735078, 1689994038, -597302537, 777561710, 326081745, 342766984, 491403576,
        -182024934, -826671331, -212584162, -253598739, 891744529, 6468543, -147964076, -158012528,
        -56597056, 859983250, -246176250, -14254958, -72292364, 1676679, 236223160220, -14280244,
        -70452185, 1492923, 218149261370, 8931612, -58830681, 1149931, 71359727476, -15324257,
        -423922034, -592235909, 1085853290, -806502505, 219695929, -774375673, 213038462, 681488326,
        -65543115, 1042100, 230033772260, 8004879, -469825092, 372344553, 3477381709, 542084635,
        -69073540, 1318154, 221102814090, 12334245, -71145960, 1416761, 524875338010, -29133,
        -69309141, 1364084, 409960746430, -14455417, 430189284, 449889271, 10846949204, -1232373705,
        69688063, 849040953, -182657998, -267019192, 345088292, -638351498, 1508754373, 1020038599,
        893509139, 87215017, -184253038, -7326982, 878077566, 165817658, -152289384, 139330855,
        842651995, 245326069, -23759443, 303575877, -70953778, 1306907, 550418924380, 5538690,
        -70170606, 1506132, 227538951360, -43501106, 196425716, 795391182, 123940847, -568738646,
        410032375, -325602426, 21515082146, 1706724551, 85673507, -839286869, -200532145, 344532884,
        -68291181, 1460669, 167428541360, -41644194,
    ),
}

def support(t):
    degree,bound,l,m,n,j,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,j,*data])
    lam,mu,eta,chi=Q(l,D),Q(m,D),Q(n,D),Q(j,D)
    assert len(data)==152 and 1<lam<210 and 0<mu<12 and abs(eta)<4 and abs(chi)<3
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
        assert coeff>0 and lam>1 and mu>0
        value=bound-A-S+(lam-1)*(E-S)+coeff*slope
        value+=mu*(level+K*(max(abs(low-node),abs(high-node))+Q(1,10**6))**2/2-Q('.447'))-eta*Q('.00055')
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
        if mixed(c,level,relevant,centers):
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



