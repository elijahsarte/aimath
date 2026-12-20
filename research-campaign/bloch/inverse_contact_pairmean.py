"""OpenAI Codex. Interpolate the slope and price the antipodal derivative."""
from math import factorial
from inverse_contact_tail import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,
    V,FOURTH,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper,turn,remote,
    END,SAMPLE,moment,parameters)
from inverse_contact_mean import moment as first

from inverse_contact_mix import east as previous

U=Q(5)
T=Q(7)
DATA={
    Q(88941,10**6): (89,Q(240577,10000),
        211677658870, 9829632719, -3278437263, -2166066228, -46242577, -855761790, -295476170, 35592377,
        -180847671, 832503725, -178998274, 211138992, 813936491, -181979411, 495893076, -647521610,
        322435047, 677068844, 1393043570, -1093891296, -65475615, 1555666, 141898167190, 40296290,
        -418736780, 608845616, 867791920, 664188769, -311495937, -749032007, 98627027, -506301847,
        661275086, 394565455, 2236146321, 850436639, 868648144, -87630138, -12901075, -412931174,
        -463381387, -353243690, 4442622278, -726124263, -308478051, 755827469, 84014670, 435425784,
        702439279, -278806598, 1996910289, -717779612, 776803954, 320224419, 512864951, 692878085,
        -179711496, -828530170, -209677414, -240876773, 891309731, -657319, -195957022, -195133275,
        -52872832, 859990464, -257778092, -21795670, -70067730, 1331443, 227431660920, 35879311,
        -66763982, 1436097, 194902339530, -26659857, -56541856, 1137527, 80299118981, 6672959,
        -422845075, -596548718, 1020090772, -772500453, 219575371, -775683614, 214182825, 682100546,
        -68790521, 1332488, 224308748370, -10465476, -465937714, 371725152, 3677469885, 592767973,
        -68133061, 1277206, 210538096080, -9970953, -73974864, 1492679, 513374762340, 13524537,
        -70773042, 1401849, 402398098960, -13651324, 432444635, 439771087, 14257264276, -1489528997,
        73676819, 847952963, -188401569, -290462561, 344667206, -641598138, 1530543347, 1039352357,
        893243136, 80607028, -243748248, 908953, 877768317, 159679055, -199615988, 200167026,
        842111329, 239520078, -16188983, 430108942, -71413024, 1484302, 531566882130, -116158731,
        -69849830, 1382840, 228242926440, -17027343, 200226217, 793170893, 146804192, -619170720,
        414063823, -331516683, 22829922538, 1771115953, 86542872, -840015527, -195537213, 342503397,
        -57679091, 738962, 148984165120, 10412935,
    ),
    Q(94929,10**6): (95,Q(240534,10000),
        224116562210, 10748944737, -2628344187, -2265775206, -46670624, -855246515, -316132445, 36737087,
        -182382904, 832033008, -185346860, 224782192, 814974742, -177390808, 502204009, -656910009,
        321836417, 679234671, 1408514408, -1111374584, -67817952, 1460423, 178314848280, 39918763,
        -419717725, 607789667, 926291266, 698498061, -312911365, -747207664, 111714826, -548053671,
        660712746, 398229338, 2196078973, 840445028, 869199384, -82742648, -13177449, -417174798,
        -468094574, -352487767, 4532387592, -725367859, -309758678, 754702869, 94884629, 462830581,
        703561039, -274795052, 2048864554, -739020947, 775967411, 324127332, 503355075, 687051959,
        -180798012, -827583549, -223519518, -260944643, 891438486, 4277670, -196829214, -196458022,
        -54300064, 859969675, -269752660, -19633287, -66481281, 1108044, 257232215770, 84248922,
        -67916523, 1492767, 225241195130, -93789276, -67367808, 1791370, 118006458320, -33855963,
        -423832315, -593309789, 1130072678, -845305509, 220517742, -774548577, 230676599, 724693265,
        -67146518, 1326064, 254162371040, 66064065, -466578712, 370882481, 3906854440, 598774110,
        -70593511, 1395701, 240756831240, -3580500, -67424948, 1056143, 537278141230, 82802477,
        -67415403, 1170159, 434466112360, 18137124, 431397048, 442863609, 14359476378, -1515899668,
        72445170, 848391295, -197797537, -299665896, 345248484, -638398665, 1668361160, 1123275901,
        892972072, 85439552, -244344282, 215226, 877182212, 164288087, -200150595, 198867113,
        841276301, 243807385, -18288220, 427626692, -69143036, 1239390, 562663347330, -56438446,
        -69425678, 1292382, 259893337580, -26623407, 199204192, 793993511, 149064730, -641291105,
        415214626, -330279870, 23374545051, 1804461331, 86873011, -839477038, -208031932, 364919730,
        -70681810, 1749673, 185611241000, -9163167,
    ),
    Q(100914,10**6): (101,Q(240342,10000),
        280003071490, 15140723722, -1138171146, -2750237779, -48531327, -854668974, -392581882, 39025160,
        -185281665, 831061307, -222000893, 281264993, 817152642, -171620873, 508250840, -668831118,
        319483861, 680581141, 1643918406, -1316535553, -69964910, 1372766, 264764513980, -52671468,
        -420113154, 607112475, 1168853108, 875465629, -314570386, -745397061, 152614971, -700388269,
        660473210, 402366759, 2207673015, 854820248, 870428782, -77001926, -13212553, -420487790,
        -462516039, -349218824, 6285128025, -1004930169, -311613316, 753419181, 125789352, 576305615,
        707285195, -270382919, 2082696715, -754366473, 775830175, 327989649, 493309409, 688201555,
        -182951391, -826315370, -276081317, -334861402, 892000559, 9731158, -196958986, -198451829,
        -57552225, 859795020, -325478263, -16104365, -68689153, 1463000, 343407985750, -125611045,
        -68117091, 1422108, 311860910180, -4232118, -68190187, 1278900, 202397903550, 47960922,
        -424624879, -592274581, 1437958572, -1064168546, 220583911, -773798399, 280105776, 883133286,
        -68204891, 1419480, 342133016430, 30675751, -464385523, 370596258, 5085001545, 805297691,
        -68982429, 1374416, 327514258590, -24381274, -70766366, 1638312, 624656115430, 121175793,
        -68158336, 1381260, 521992502800, -37544351, 429512881, 448638563, 15287630321, -1716610393,
        69383816, 849006530, -241184270, -350970225, 345666658, -636212786, 2025938496, 1358583053,
        893166587, 90498780, -244132431, -2158292, 877163165, 168896068, -201481424, 195010240,
        841168260, 247981832, -23866493, 423369311, -70193220, 1438213, 649026882300, -121844244,
        -69261132, 1694330, 346348455420, -17022714, 196612276, 795369704, 165247184, -752685956,
        411895098, -327836423, 26810863629, 2125241200, 85887734, -839168351, -258515540, 444654384,
        -66257166, 1234652, 273101011900, -23591379,
    ),
}

def support(t):
    degree,bound,l,m,n,j,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,j,*data])
    lam,mu,eta,chi=Q(l,D),Q(m,D),Q(n,D),Q(j,D)
    assert len(data)==152 and 1<lam<300 and 0<mu<16 and abs(eta)<4 and abs(chi)<3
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
        price=2*max(0,cost)/(w*(1-l)**2)
        penalty=V*l*length/3
        gain=max(0,price/6-length**2*(penalty/6+K/12))
        return price,penalty-gain

    t=(low+high)/2
    u=beta[1]-t
    a2,b2=lower(SAMPLE,beta)
    for k in centers:
        if not Q('.415')<=k[0]<=Q('.416'):continue
        a1,b1=lower(k,(0,0))
        start=(U+T)*FLOOR+U*(a1/t**2-b1)+T*(a2/u**2-b2)
        gradient=2*(T*a2/u**3-U*a1/t**3)
        def wins(v,x,y):
            bound=((y-v)*values[x]+(v-x)*values[y])/(y-x)
            return start+gradient*(v-t)>bound
        if all(wins(v,x,y) for x,y in zip(nodes,nodes[1:])
               for v in (max(x,low),min(y,high)) if low<=v<=high and x<=v<=y):
            return True
    return False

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



TARGET=Q('.4527495')

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    assert (XI,U,T)==(Q(1,400),5,7) and Q('.11')<END<Q('.24')
    for t in DATA:support(t)
    assert cover(joint(transfer(p)),TARGET,42)==(39,10,24,0,8,77,None)
    print('conditional eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    from inverse_contact_cancel import previous as rotated, east as cancelled
    from inverse_contact_perp import east as perpendicular
    from inverse_contact_signed import east as signed
    from inverse_contact_mean import east as mean
    from inverse_contact_tail import east as tail
    p=north(pair(exterior()))
    rotated(p)
    cancelled(p)
    perpendicular(p)
    signed(p)
    mean(p)
    tail(p)
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
