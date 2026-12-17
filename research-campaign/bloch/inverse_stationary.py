"""OpenAI Codex. The chosen minimum of the antipodal projection is stationary."""
from fractions import Fraction as Q
from subprocess import run

from mirrored_shift import s
from section_dual_residual_guided import row_feature
from ellipsoid50 import boxes
from inverse_center import TARGET


def objective(i):
    u,z=s.geometry(i)
    e=s.j.conj(u)
    const=s.j.mul(s.j.add(z,s.j.scale(s.C0,-1)),e)[0]
    res=[[0,0] for _ in range(s.j.N-1)]
    a,b,d=s.triple_int(s.j.mul(e,z))
    for k,(x,y) in enumerate(s.powers(z),2):
        s.add_product(res,k-2,x,y,a,b,d*(k+1))
    return res,const


def lower(i,dual,lam,beta,extra,threshold):
    assert __debug__ and lam>=0
    res,const=objective(i)
    R=s.R
    D=s.D
    cost=s.ceil((lam*(threshold-R+s.primitive_tail(R))+abs(beta)*R*s.j.tail(R))*D)
    for k in range(2,s.j.N+1,2):
        f=R**(k+1)/(k+1)
        a,b,d=s.triple_int((lam*f,beta*k*f))
        s.add_product(res,k-2,D,0,a,b,d)
    atoms,_=s.j.triple(Q(0),Q(0))
    total=1+lam+abs(beta)
    assert len(dict(dual))==len(dual)
    for idx,w in dual:
        assert type(idx) is int and w>0
        kind,z,eta,rhs=s.selected_row(idx,atoms,extra)
        cost+=s.ceil(w*rhs*D)
        total+=w
        if kind=='a2':
            a,b,d=s.triple_int(s.j.scale(z,w))
            s.add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=s.triple_int(s.j.scale(eta,w))
            for k,(x,y) in enumerate(s.powers(z),2):
                s.add_product(res,k-2,x,y,a,b,d)
    W=s.ceil(total)
    count=len(dual)+5
    err=s.penalty([s.isqrt(x*x+y*y)+1+2*(2*k*W+count)
                   for k,(x,y) in enumerate(res,2)])
    return const-Q(cost,D)-err-s.primitive_tail(s.Q0)


def hint(i,dual,lam,beta,extra,exe,rho,rounds,*,target=TARGET):
    atoms,_=s.j.triple(Q(0),Q(0))
    res,_=objective(i)
    keys=list(dict(dual))
    active=dict(dual)
    scale=100
    data=[f'{len(keys)+2} {len(res)} {rounds} {rho}']
    for (x,y),bound in zip(res,boxes(),strict=True):
        data.append(f'{x*scale/s.D} {y*scale/s.D} {float(bound)}')
    for idx in keys:
        feature,rhs=row_feature(idx,atoms,extra)
        data.append(f'0 {float(active[idx]*scale)} {float(rhs)}')
        data.extend(f'{x/s.D} {y/s.D}' for x,y in feature)
    R=s.R
    for signed,value,cost in ((False,lam,target-R+s.primitive_tail(R)),(True,beta,Q(0))):
        data.append(f'{1000 if signed else 0} {float(value*scale)} {float(cost)}')
        for k in range(2,s.j.N+1):
            h=float(R**(k+1)/(k+1)) if k%2==0 else 0
            data.append(f'0 {h*k}' if signed else f'{h} 0')
    result=run([exe],input='\n'.join(data),text=True,capture_output=True,check=True)
    weights=[Q(int(x),10**12*scale) for x in result.stdout.split()]
    assert len(weights)==len(keys)+2 and min(weights[:-1])>=0
    return list(zip(keys,weights[:-2],strict=True)),weights[-2],weights[-1]
