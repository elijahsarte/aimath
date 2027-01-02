from pathlib import Path
p=Path('inverse_contact_perp.py')
a=p.read_text()
ts=[list(map(float,l.split()[2:])) for l in Path('.der35.log').read_text().splitlines()]
data=[tuple(round(x*1000) for x in t) for t in ts]
s=a[:a.index('MU2=')]+'''DATA=(
'''+',\n'.join(str(row) for row in data)+'''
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
'''
s+=a[a.index('    assert __debug__'):a.index('    lam,mu=Q')].replace('.965','.967')
s+=a[a.index('    assert 0<lam'):a.index('    tail=')].replace('0<mu','0<=xi<mu').replace('        e.append','        c-=xi*k*(1-k)*(0,1,0,-1)[k%4]*R**k\n        e.append')
s+='''    ratio=t*(1+Q(1,N))**4
    assert ratio<1 and xi<1
    tail=20*(total+4*t**N*N**4/(1-ratio))
'''
s+=a[a.index('    ss=tail'):a.index('V=Q(19)')].replace("Q('.45276')","S").replace("Q('.463')","U2").replace('assert result<C2','assert result<limit')
s+='''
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

'''
s+=a[a.index('def cover'):]
p.write_text(s)
