"""OpenAI Codex. Price both middle sample arcs in the same support."""
from math import factorial
from inverse_contact_tail import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous,
    V,FOURTH,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper,turn,remote,
    END,SAMPLE,moment,parameters)
from inverse_contact_mean import moment as first

DATA={
    Q(89939,10**6): (90,Q(85102,10000),
        15879441220, 490958631, -121493009, -351490844, -683497799, 45741739, -78356073, -347623531,
        703279727, 30476385, 61850898, -93876, -56492, 2829485042, 63194, -202091415,
        -809170758, -31279901, -55880288, -788131, 46371, 12395619134, 259424, 826172625,
        269269774, 23809805, 115127114, 795668144, -207661826, 186794725, -179385174, 897144300,
        13260617, -47310410, -35998736, 897785903, 76968652, -53339301, -1956679, 684710600,
        -290087335, 643511674, -193315094, 865267941, 203067286, -28001973, 69158485, 884225928,
        -54212210, -24701804, -75647854, 207996587, -782674834, 30746991, 146291254, 186954853,
        797295172, 27139532, -137682296, 227643, -60865, 695134021, 79, -202462571,
        817850722, -27898141, 42338499, 423330802, -332332921, 4873832948, 362470924, 428148515,
        438181671, 3036863597, -304957457, 34805, -27517, 3660886202, 15596, -440525776,
        -416411690, 220267496, -61009114, 215141, 104887, 1364460118, -531, -358775,
        26795, 6926287380, -3072, -448663712, 455390573, 148864195, 46183293, -4147121,
        49578, 31784694547, -1126485, -1421273, 23568, 316179626780, -1257776, 685883,
        -8711, 192069499130, 31964, -65809420, 855702790, -56016075, -2234576, 311013533,
        685613614, 253574601, -210168824, -59019812, -850265785, -67815448, -973894, 648664841,
        401479197, 576903955, 194357640, 854045537, -127613280, 33929085, -124385277, 887614419,
        139459621, -48180104, 31432710, 1740775, -22109, 342811752990, -8814933, 2375561,
        -84037, 18877451664, -220093, 61620421, 847860430, -46087373, -66030338, 75178122,
        -840799576, -54325819, 73929347, 337343539, -653526668, 257322695, 196454119, 760846638,
        337458229, 157900907, 168064229,
    ),
    Q(94929,10**6): (95,Q(85087,10000),
        15903610524, 501505207, 31906619, -352600725, -681343486, 47275594, -79527173, -346468475,
        705339326, 29389569, 60899671, 0, -6, 2831736487, 0, -202960195,
        -808299292, -31308399, -56903926, 0, 1, 12393280721, 0, 825081887,
        273067494, 23481921, 114159874, 796261791, -204153108, 189603564, -181316720, 897066214,
        17424289, -47354432, -36171788, 897438283, 81173015, -53326043, -2032085, 685397080,
        -287044290, 653056647, -195332547, 864397747, 207108498, -27914534, 68753952, 884408315,
        -50167011, -24668440, -76116037, 208428018, -782203679, 30947060, 147470209, 186528000,
        797726369, 27049269, -136685917, 0, 0, 700528787, 0, -201619484,
        818702317, -27811458, 41533452, 423311332, -329526758, 4973410086, 365676550, 427912299,
        440966226, 2975828872, -300335642, 0, -5, 3661581942, 0, -440072554,
        -412453566, 227813127, -62151575, 0, 0, 1368496739, 0, 0,
        0, 6924903013, 0, -448758572, 459419828, 143942246, 45343178, 0,
        0, 31734386030, 0, 2, 0, 315825884900, 20, 0,
        0, 192041557590, -4, -65454903, 856087088, -55362201, -2484055, 310305711,
        686459161, 252416233, -209398814, -59399379, -849889253, -68598050, -1318763, 647575758,
        404385364, 568455666, 192216425, 854459955, -123779546, 34538845, -125451399, 887003680,
        143628154, -48072113, 31288690, 3, 0, 342572849490, -13, 0,
        -1, 18848521103, 0, 61558419, 848143165, -45489349, -65537367, 75224434,
        -840524632, -55023006, 74500955, 337987112, -652355305, 260256535, 198296978, 759651921,
        340862582, 155733550, 166208628,
    ),
    Q(100914,10**6): (101,Q(85062,10000),
        15985601503, 521468371, 222223444, -354105430, -678506018, 49453427, -81191338, -345273316,
        707677379, 28205656, 59832945, 35, 0, 2829526742, 1, -204202613,
        -807149299, -31301518, -58303773, 0, 1, 12398674297, -22, 824005202,
        277285858, 22705139, 112886679, 796841885, -200053871, 193195288, -183451192, 896921819,
        22077777, -47253601, -36534081, 897036810, 85830444, -53234028, -2345131, 686070849,
        -283433936, 665194339, -197435664, 863519478, 211553464, -28029773, 68015577, 884524307,
        -45594906, -24412016, -76742237, 208851934, -781690383, 31132856, 149022692, 185906218,
        798293424, 26922589, -135600445, -16, 0, 694859003, 0, -200787049,
        819659152, -27691897, 40637033, 422828608, -325984910, 5118267164, 373138691, 427467786,
        444246279, 2910453099, -296231376, -7, 0, 3661265661, 4, -439494895,
        -407409834, 238765100, -63901391, -91, 1, 1363522817, 0, 1,
        4, 6926764168, 6, -449058557, 464177169, 138522603, 44368760, 0,
        0, 31785694655, 2, 0, 0, 316202738360, -4991, 0,
        0, 192069914980, -1048, -65175880, 856536063, -54618767, -2747135, 309371891,
        687614521, 250862076, -208459917, -60019969, -849416728, -69609826, -1832167, 646369129,
        407822226, 558543417, 189911548, 854828598, -119379867, 35502037, -126651952, 886355068,
        148216696, -48003680, 30853704, 0, 0, 342834407080, 9353, 0,
        -1, 18942152166, -1, 61364058, 848501629, -44826985, -64974907, 75150225,
        -840213110, -55984615, 75202649, 338750557, -651220932, 262889035, 199906003, 758441661,
        344752317, 152819881, 164151279,
    ),
}

def support(t):
    degree,bound,l,m,n,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,*data])
    lam,mu,eta=Q(l,D),Q(m,D),Q(n,D)
    assert len(data)==152 and 1<lam<17 and XI<mu<1 and abs(eta)<1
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
        x=(1-k)*(a-XI*k*b+2*hx+Q(3,2)*dx)
        y=(1-k)*(2*hy+Q(3,2)*dy)
        x-=(lam*a+mu*(p-k*b*cs)+eta*(k*b*sn-k*q))/(k+1)
        y-=(mu*(q-b*sn)+eta*(k*p-b*cs))/(k+1)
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
    nu=Q(7,2)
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
    extra=Q(7,2)*Q(68,8)*max(y-x for x,y in zip(nodes,nodes[1:]))**2
    beta=signed_angle(cot(*SAMPLE))
    assert high<beta[0] and beta[1]<Q('.24')
    extra+=10*max(abs(z-END) for z in beta)
    values={}
    for node,(degree,bound,l,m,n,*_) in DATA.items():
        lam,mu,eta=Q(l,D),Q(m,D),Q(n,D)
        r=Q(degree,2000)
        cs,sn=(1-r*r)/(1+r*r),2*r/(1+r*r)
        coeff=mu*cs-eta*sn-XI
        assert coeff>0 and lam>1 and mu>0
        dist=max(abs(node-low),abs(node-high))+Q(1,10**6)
        value=bound-A-S+(lam-1)*(E-S)+coeff*slope
        value+=mu*(level+K*dist**2/2-Q('.447'))-eta*Q('.00055')
        value+=abs(eta)*Q('3.714')*dist+abs(mu*sn+eta*cs)*K*G**2/4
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
    return (Q(3,2)*lower(SAMPLE,beta)+
            2*max(lower(k,(0,0))for k in centers))>estimate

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



