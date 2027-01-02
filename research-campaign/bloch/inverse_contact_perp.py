"""OpenAI Codex. Price simultaneous curvatures on both outer contacts."""
from inverse_contact_cancel import (Q,D,R,N,B,K,mul,upper,S,EAST,distance,
    cross,joint,transfer,INTERIOR,region,finish,inside,base,north,pair,exterior,
    previous,gap,cot,allowed,angle)
from inverse_contact_cancel import east as prev
DATA=(
(-1206560838, -212611062, -823643534, -21075363, -46169676, -402730513, 632144606, 57072741, 51756979, 229502058, -783830458, 34238808, 107150598, 724989009, -290025353, 16173360, -10504041, -34083748, 2912895, 84695417, 5356858, 849674208, -114866575, -1652647, -4229594, 304934555, -713555920, 84538299, 94152539, -309627645, -756328743, 12356924, -55930314, 142977306, -832031424, -19401925, 92784067, -455699434, -414393792, 111132186, -26454658, 422754650, -395879080, 592422272, 68436213, 122817844, -1095759, 3218444, 167067, -103593077, 3454304, 3637518, -100541, -32875819, 867907315, -57386880, -8852241, 15696542, -930121564, -348398, 180438, 370260109, -610838182, 179230364, 95989276, 587753251, -498676161, 2653, 1065, -120624075, 856554074, -44380102, 24233443, 57272558, -860870536, -48039626, 49329450, 749110503),
(-1283487808, -214462331, -822644250, -21661442, -44977321, -405664098, 631110321, 55398849, 50381203, 215855650, -794536962, 24668843, 93937202, 722878678, -288881798, 17712944, -11163846, -27026101, 234377, 97386600, -279524, 848990496, -115035422, -1684121, -4403059, 289377010, -727388252, 84537182, 106691969, -311624122, -755569792, 11759857, -55473498, 131467944, -833259065, -23871028, 95021006, -457264189, -412940803, 110973136, -25632535, 419107954, -394883441, 643727854, 71636459, 99293039, 49023, 391360, 1948, -97254037, 245356, 14624631, 52794, -35962020, 866487381, -58044524, -9883926, 19508678, -930049416, -30944, 26121, 362592637, -618044046, 198629582, 110576911, 584357478, -493794923, 3030, 1543, -123099259, 855962218, -44550823, 22377801, 48842336, -862599000, -45042297, 44156367, 809997082)
)
V=Q(19)
W=Q(131)
U2=Q(".455")
TARGET=Q(".452747")
XI=Q(".003")

def fourth():
    rho=Q(".9")
    t=(R/rho)**2
    ratio=t*(1+Q(1,N))**6
    assert ratio<1 and N==360
    ss=sum(t**k*Q(k**4,k+1)**2 for k in range(2,N))
    ss+=t**N*N**6/(1-ratio)
    assert R*upper(ss*((1-rho**2)**-2-1))+Q(".253")<W

def parameters():
    for row,xi,u in zip(DATA,[0,XI],['2.041','2.047'],strict=True):
        assert all(type(j)is int for j in row)
        yield Q(row[-1],D),-Q(row[0],D),xi,Q(u),row[1:-1]

def perpendicular(lam,mu,xi,limit,DUAL):
    assert __debug__ and len(DUAL)==76 and all(type(i)is int for i in DUAL)
    rows=list(zip(*[iter(DUAL)]*4,strict=True))
    rho=Q(".967")
    assert 0<lam<1 and 0<=xi<mu<2
    assert N==360 and D==10**9
    radius=R**2
    cost=total=0
    for x,y,a,b in rows:
        norm=upper(Q(a*a+b*b,D*D))
        r2=Q(x*x+y*y,D*D)
        radius=max(radius,r2)
        t=r2/rho**2
        total+=norm**2*t**N/(1-t)
        cost+=norm/(1-r2)-Q(a,D)
    assert 0<R<rho<1 and radius<rho**2
    powers=[(x,y)for x,y,a,b in rows]
    e=[]
    for k in range(2,N):
        z=0
        for i,(x,y,a,b) in enumerate(rows):
            powers[i]=mul(powers[i],(x,y))
            z+=mul(powers[i],(a,b))[0]
        c=((1-k)-lam/(k+1))*(1,0,-1,0)[k%4]*R**k
        c-=mu*(1-k*(0,1,0,-1)[k%4])*R**k/(k+1)
        c-=xi*k*(1-k)*(0,1,0,-1)[k%4]*R**k
        e.append((c-Q(z,D**(k+1)))**2)
    t=R**2/rho**2
    ratio=t*(1+Q(1,N))**4
    assert ratio<1 and xi<1
    tail=20*(total+4*t**N*N**4/(1-ratio))
    ss=tail+sum(u/rho**(2*k)for k,u in enumerate(e[1:],3))
    result=R*(1+cost+upper(e[0])+upper(((1-rho**2)**-2-1)*ss))
    result+=lam*(S-R)+mu*(U2-R)
    print('perpendicular cap trillionths',result*10**12//1+1,flush=True)
    assert result<limit
    return result



def midpoint(c,level):
    a,b,d,e=c
    if not (allowed(a,d) and allowed(b,e)):return False
    h=gap(b,d)
    if 2*h>3*XI:return False
    alpha=angle(max(abs(cot(a,d)),abs(cot(b,e))))
    correction=V*h*h/6+W*h**3/6
    for lam,mu,xi,limit,_ in parameters():
        cap=limit-S+mu*(level+K*alpha**2/2-U2)+(mu-xi)*correction
        assert cap>0 and 0<lam<1 and mu>xi
        if cap*h*h/(2*(1+(mu-xi)*h))+W*h**4/8>S-level:
            return False
    return True

def cover(p,level,depth=32):
    stack=[(EAST,0)]
    prices={k:(1-((B-v)/(B-level))**2)/4 for k,v in p.items() if v>=level}
    count=extra=outer=0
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
        if i==depth:return count,outer,extra,c
        x,y=(a+b)/2,(d+e)/2
        parts=[(a,x,d,e),(x,b,d,e)] if i%2 else [(a,b,d,y),(a,b,y,e)]
        stack.extend((r,i+1) for r in parts)
    return count,outer,extra,None


def east(p):
    assert __debug__ and TARGET<INTERIOR<S<B
    fourth()
    for row in parameters():
        perpendicular(*row)
    p=joint(transfer(p))
    assert cover(p,TARGET)==(43,5,43,None)
    print('simultaneous eastern comparison',TARGET,flush=True)

if __name__=='__main__':
    p=north(pair(exterior()))
    previous(p)
    prev(p)
    east(p)
    region(finish(inside(base())))
    print('conditional comparison',TARGET)
