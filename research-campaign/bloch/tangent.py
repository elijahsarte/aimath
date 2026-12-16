"""Conditional angular loss using a tangent to the constrained even Parseval budget."""
from hybrid import Q,R,upper_sqrt,THRESHOLD
from conditional_cover56 import parity_caps,moments
from functools import lru_cache
from moving import moving
A=Q('.44860164')


@lru_cache(maxsize=64)
def budget(rho, *, threshold=A):
    assert __debug__ and R==Q('.59') and THRESHOLD <= threshold < R and R<rho<1
    cap,M,odd,tail=parity_caps(rho)
    d=R-threshold
    u=R**3/3
    m=u*u/rho**4
    assert 0<m<M and d>u
    if d*m >= u*M:
        energy=rho**4+(d-u)**2/(M-m)
        slope=(d-u)/(M-m)
        assert slope>=u/m
    else:
        energy=d*d/M
        slope=d/M
    assert 0<energy<cap
    return cap-energy,slope,odd,tail


def bound(k,step=2, *, threshold=A):
    assert THRESHOLD <= threshold < R
    if k[0]==0 or k[1]==1:
        return threshold
    ms=moments(*k)
    out=[]
    for i in range(76,92,step):
        slack,slope,odd,tail=budget(Q(i,100), threshold=threshold)
        S=sum(odd[j]*m for j,m in ms.items())+tail
        if slope*slope*S<=slack:
            out.append(threshold-upper_sqrt(slack*S))
    return max(out,default=Q(-1))


if __name__=='__main__':
    from transfer_cells import price_points
    from curvature import constants
    constants()
    cells,prices=price_points()
    values={k:v+l*(A-THRESHOLD) for k,(v,l) in prices.items()}
    raised={k:max(v,bound(k,1)) for k,v in values.items()}
    old=[moving(c,values) for c in cells]
    new=[moving(c,raised) for c in cells]
    assert all(x>=y for x,y in zip(new,old))
    assert min(new)>Q(".4486006987") and sum(x>y for x,y in zip(new,old))>=3
    assert sum(raised[k]>v for k,v in values.items())>=5
    print(float(min(old)),float(min(new)),sum(x>y for x,y in zip(new,old)))
    print("nodes",sum(raised[k]>v for k,v in values.items()))
