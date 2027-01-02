"""Combine conditional antipodal multipliers and grouped disk support at R=.59."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'.build/projects/BlochsConstant'))
from conditional_cover56 import R, THRESHOLD, Q, key, read, lower, j
from circular52 import grouped_rows, norm_upper, upper_sqrt, penalty, D, triple_int, powers, add_product, primitive_tail, ceil, isqrt

def hybrid(r):
    assert __debug__
    t,v=key(r);u,p=j.triple(t,v);res=[[0,0] for _ in range(j.N-1)];cost=0;total=Q(1)
    # For the full even directional projection E_l >= THRESHOLD, the
    # truncated inequality -sum_even <= R-THRESHOLD+tail is valid.
    lam=list(map(Q,r['lambda']));assert len(lam)==3 and all(x>=0 for x in lam)
    for atom,w,l in zip(u,p,lam):
        a,b,d=triple_int((R*w,0));aa,bb,dd=triple_int((R*(w-l),0))
        for k,(x,y) in enumerate(powers(j.scale(atom,R)),2):
            if k%2==0:add_product(res,k-2,x,y,aa,bb,dd*(k+1))
            else:add_product(res,k-2,x,y,a,b,d*(k+1))
        total+=l;cost+=ceil(l*(R-THRESHOLD+primitive_tail(R))*D)
    rows,coeff=grouped_rows(r);cost+=ceil(norm_upper(coeff)*D);total+=norm_upper(coeff)
    a,b,d=triple_int(coeff);add_product(res,0,D,0,a,b,d)
    for z,eta in rows.items():
        m=norm_upper(eta)
        if not m:continue
        rsq=z[0]**2+z[1]**2;assert 0<rsq<=Q(81,100)
        rho=upper_sqrt(rsq);assert rho*rho>=rsq and rho<1
        cost+=ceil((m*(1/(1-rsq)+j.tail(rho))-eta[0])*D)
        total+=m
        a,b,d=triple_int(eta)
        for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d)
    W=ceil(total);count=len(rows)+6
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)

if __name__ == '__main__':
    rows=read('conditional59_data.json')
    assert len(rows)==len(set(map(key, rows)))==26
    from radius_cover47 import cell_lower, corners
    assert R==Q('.59') and THRESHOLD==Q('.4485705')
    before={key(r):lower(r) for r in rows}
    after={key(r):hybrid(r) for r in rows}
    gains=[after[k]-before[k] for k in before]
    assert min(gains)>0 and max(gains)>Q('1.81e-10')
    print(sum(x>0 for x in gains),float(min(gains)),float(max(gains)))
    cells=[tuple(map(Q,c)) for _,c in read('frontier59.json')]
    assert len(cells)==len(set(cells))==12
    missing={k for c in cells for k in corners(c)}-set(after)
    assert len(missing)==7
    from conditional_cover56 import analytic52
    for k in missing:
        before[k]=after[k]=max([analytic52(k)]+[lower(r) for r in read("conditional54_data.json") if key(r)==k])
    differences=[]
    for c in cells:
        old=cell_lower(c,before)
        new=cell_lower(c,after)
        assert new>=old>Q(".44856919")
        differences.append(new-old)
        print(float(old),float(new),float(new-old))
    assert sum(d>0 for d in differences)==8 and max(differences)>Q("1.8e-11")
