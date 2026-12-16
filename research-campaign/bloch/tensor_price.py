"""Price both anisotropic tensor components against the same strip integral."""
from strip_width import costs,Q,mass,AG

W=[0,3910,3750,995,0,0,3400,0]
R=Q('.7501')
K=[Q('.500012')]*8; K[3]=Q('1.12377')
H=[Q('.2501')]*8; H[3]=0
floors={1:('12',318075,-14576537),2:('202',139144,-6260168),
        3:('0101',50654,-3961763),6:('1201',9030,-503198)}

def price():
    assert __debug__
    assert 3*(Q(max(W),10**6)+R*Q(max(W),10**6)**2)<Q('.012')
    costs(W,R,K,H,R)
    gain=0
    for i,(p,l,u) in floors.items():
        t=Q(W[i],10**6)
        gain+=6*((t+R*t**3)*Q(l,10**9)+t*t*(H[i]*Q(u,10**9)-K[i]*mass(p)))
    print(float(gain),float(AG/(1+gain)))
    return gain
if __name__=='__main__':
    gain=price()
    assert gain>Q(".0000055444004") and Q(".471861653452682")/(1+gain)<Q(".471859037278")
