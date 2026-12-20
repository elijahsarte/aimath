"""OpenAI Codex. Price both middle sample arcs in the same support."""
from math import factorial
from inverse_contact_tail import (Q,gap,cot,allowed,angle,EAST,midpoint,B,S,distance,INTERIOR,
    north,pair,exterior,joint,transfer,region,finish,inside,base,east as previous,
    V,FOURTH,FLOOR,K,signed_angle,cross,delta,integrated,XI,D,R,N,mul,upper,turn,remote,
    END,SAMPLE,moment,parameters)
from inverse_contact_mean import moment as first

U=Q(10)
T=Q(6)
DATA={
    Q(89939,10**6): (90,Q(317780,10000),
        66519778910, -2778389553, -21168465, -45722152, -828443656, -231041760, 9202292, -329318739,
        720104926, 56980266, 155301601, 23, 3, 1445138410, 0, 165023139,
        804974682, 34465055, -312290169, 0, 0, 12230506602, -12, 642572370,
        403032332, 2561064599, 838147485, 787793690, -218683645, 881636064, -773554143, 852398114,
        229078045, -45909567, 324084425, 899374548, 25343186, -182425989, -102612579, 678306507,
        -295928688, 2981087629, -853357343, 751660139, 344297352, 734448893, 707018443, 875684621,
        -84517083, -32205398, -351623122, 876823298, 176443743, -141413797, 196479180, -268659357,
        -732175121, 24405201, -269141849, 0, 0, 478681828, 0, -150204880,
        833820827, -95977138, 62966109, 426913508, -338284768, 19125600435, 1474662958, 426394520,
        435223564, 5677358223, -500895151, 3, 0, 3146145736, -6, -411370016,
        -434202595, 866075632, -281826277, -77, 136, 30646795, 0, 0,
        0, 6600049607, -4, -450924074, 457789644, 466195951, 133744337, 2,
        0, 31678607854, -18, 5, 0, 315851012340, 658, -2,
        0, 192169317430, -645, 304136719, 689503889, 742103324, -614429584, 14853032,
        850668698, -121279380, -97489414, 150081548, -795649105, -54184212, 383272788, 898944385,
        75955973, -194459832, -5035803, 892331560, -27597218, -138007891, -213903514, 891645862,
        125828674, -182784683, 90739176, 3, 0, 342634900060, 911, 2,
        0, 18713043660, 2, 813960121, 284811658, 170843939, 489384331, 319109776,
        -661557845, 794075461, 709941109, 844622579, -147397645, 215667844, -534332598, 426394519,
        435223564, 6869388800, -606064214,
    ),
    Q(94929,10**6): (95,Q(317701,10000),
        66752482611, -2724340127, 640584166, -46883389, -827798257, -235589498, 6361574, -327976662,
        722698661, 53468255, 151225201, -6, -2, 1445082876, 0, 164503321,
        805550107, 34550491, -308465406, 30, -2, 12230808793, -2, 641586487,
        405821447, 2523943217, 830159672, 788472082, -215210056, 893779315, -781250097, 851573289,
        232744754, -46549947, 321236846, 899244459, 29338805, -182134336, -103174361, 679030590,
        -292940851, 3024983886, -861328117, 750641759, 347466981, 723181675, 699577639, 875970666,
        -80603692, -31509181, -353431900, 876152941, 180257358, -141182941, 194798143, -270609311,
        -729639652, 29826861, -277181330, 0, 0, 478681830, 0, -149327005,
        834794682, -94614701, 60643208, 426715438, -335519886, 19561257514, 1502380989, 425924213,
        437776463, 5661736390, -501394180, 24, 7, 3146178949, 24, -411043749,
        -429480913, 909352357, -290215370, -109, -6, 44217935, 0, 12,
        -1, 6599987876, -12, -451489087, 462735833, 444870633, 129688160, 6,
        0, 31678712555, 22, 5, 0, 315851291960, -662, 1,
        0, 192169314640, -232, 303252301, 690563669, 735535959, -609354821, 14949158,
        851151849, -118837310, -96612313, 149913413, -795304129, -56932632, 388542767, 898623891,
        79929442, -194048087, -5646932, 892403328, -23618398, -137741970, -214788947, 891145103,
        129742336, -182330235, 89764844, 4, -1, 342635320570, -4590, 10,
        2, 18713072390, 0, 813009175, 288270802, 167607794, 484655573, 319583407,
        -660681189, 803869861, 719404623, 845126188, -143631280, 218568013, -538255800, 425924226,
        437776454, 6667972076, -590504435,
    ),
    Q(100914,10**6): (101,Q(317571,10000),
        67064178884, -2650691810, 1437595192, -48292792, -827024218, -241138367, 2783155, -326377886,
        725767651, 49481967, 146496024, 32163, 615, 1444902698, 3613, 163861202,
        806242708, 34622374, -303989948, 13009, 723, 12230922209, -2450, 640397783,
        409162047, 2479703501, 820515701, 789275447, -211026842, 908269865, -790345172, 850577833,
        237119413, -47339691, 317704247, 899066150, 34113533, -181666281, -103836556, 679893371,
        -289344438, 3078068402, -870838486, 749416162, 351257400, 709639984, 690575453, 876291239,
        -75908156, -30619343, -355415529, 875339098, 184805602, -140880590, 192668814, -272941803,
        -726579721, 36718906, -287120037, 0, 0, 478681835, 0, -148305238,
        835946182, -92994902, 57970714, 426442077, -332182999, 20104127798, 1536685900, 425368173,
        440811232, 5651769289, -502493209, 65817, 2342, 3146118604, -1631, -410610277,
        -423873326, 964032319, -300624590, -1255, -755, 49290602, 13, -9521,
        -42, 6599875821, 2624, -452111327, 468657240, 420723754, 125026221, 1096,
        101, 31678857628, -18909, -8787, -10, 315852266590, -52448, 288,
        -118, 192169513380, 5291, 302178219, 691836559, 727850968, -603470693, 15038952,
        851729708, -115997353, -95557193, 149701038, -794898437, -60333750, 394996145, 898220886,
        84672281, -193453345, -6425313, 892465495, -18855525, -137309150, -215758261, 890530037,
        134410725, -181719749, 88510769, -13597, 99, 342637482060, -19011, -11301,
        -153, 18713161080, 5632, 811864546, 292402033, 163671208, 478874608, 320143196,
        -659634657, 815955748, 731058884, 845713009, -139101305, 221984936, -542730774, 425315895,
        440854690, 6423742118, -571988852,
    ),
}

def support(t):
    degree,bound,l,m,n,*data=DATA[t]
    assert all(type(j) is int for j in [l,m,n,*data])
    lam,mu,eta=Q(l,D),Q(m,D),Q(n,D)
    assert len(data)==152 and 1<lam<70 and -3<mu<0 and abs(eta)<2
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
    beta=signed_angle(cot(*SAMPLE))
    assert high<beta[0] and beta[1]<Q('.24')
    extra+=T*Q(20,3)*max(abs(z-END) for z in beta)
    values={}
    for node,(degree,bound,l,m,n,*_) in DATA.items():
        lam,mu,eta=Q(l,D),Q(m,D),Q(n,D)
        r=Q(degree,2000)
        cs,sn=(1-r*r)/(1+r*r),2*r/(1+r*r)
        coeff=mu*cs-eta*sn-XI
        assert coeff<0 and lam>1 and mu<0
        dist=max(abs(node-low),abs(node-high))+Q(1,10**6)
        value=bound-A-S+(lam-1)*(E-S)-coeff*K*G
        value+=mu*(FLOOR-Q('.447'))-eta*Q('.00055')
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
    return (T*lower(SAMPLE,beta)+
            U*max(lower(k,(0,0))for k in centers))>estimate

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



TARGET=Q('.452749')

def east(p):
    assert __debug__ and FLOOR<TARGET<INTERIOR<S<B
    assert (XI,U,T)==(Q(1,400),10,6) and Q('.11')<END<Q('.24')
    for t in DATA:support(t)
    assert cover(joint(transfer(p)),TARGET,42)==(38,4,19,0,35,94,None)
    print('conditional eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    from inverse_contact_cancel import previous as rotated, east as cancelled
    from inverse_contact_perp import east as perpendicular
    from inverse_contact_signed import east as signed
    from inverse_contact_mean import east as mean
    p=north(pair(exterior()))
    rotated(p)
    cancelled(p)
    perpendicular(p)
    signed(p)
    mean(p)
    previous(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
