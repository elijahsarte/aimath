"""OpenAI Codex. Verify rational endpoint tilt in the shifted branch."""
from inverse_scatter import Q,s,CHAIN,LEVEL,OFFSET,UNIT,Path,read,json,rows_from_reflection,comparisons
from inverse_stationary import objective,lower


def coefficients(i,gamma):
    """Exact coefficients before rounding, indexed by derivative degree."""
    u,z=s.geometry(i)
    e=s.j.mul(s.j.conj(u),(1,-gamma))
    c=s.j.add(z,s.j.scale(s.C0,-1))
    const=s.j.mul(e,c)[0]
    zz=z
    ez=s.j.mul(e,z)
    terms=[]
    for k in range(2,s.j.N+1):
        zz=s.j.mul(z,zz)
        fac=s.j.add(s.j.scale(ez,Q(1,k+1)),(0,s.S*gamma))
        terms.append(s.j.mul(zz,fac))
    return const,terms


def price(i,gamma,dual,lam,beta,extra,threshold):
    assert __debug__ and lam>=0
    const,terms=coefficients(i,gamma)
    D=s.D
    res=[[int(a*D//1),int(b*D//1)] for a,b in terms]
    R=s.R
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
    loss=(1+abs(gamma))*s.primitive_tail(s.Q0)+abs(gamma)*s.S*s.j.tail(s.Q0)
    return const-Q(cost,D)-err-loss


def inputs(i,rows,data):
    a,b,pairs,ext=rows[str(i)]
    return [(k,Q(w,UNIT)) for k,w in pairs],Q(a,UNIT),Q(b,UNIT),data['extra']+ext


def controls():
    assert __debug__
    data=read('shifted_circle52.json')
    rows=json.loads(Path(__file__).with_name('inverse_scatter.json').read_text())
    assert len(rows)==13
    for i in map(int,rows):
        p=inputs(i,rows,data)
        u,z=s.geometry(i)
        zeroc,zero=coefficients(i,Q(0))
        assert zeroc==objective(i)[1]
        assert abs(price(i,Q(0),*p,LEVEL)-lower(i,*p,LEVEL))<Q(1,10**12)
        for gamma in (Q(-1,20),Q(1,20)):
            c,ts=coefficients(i,gamma)
            assert c-zeroc==gamma*(s.A0[1]-s.C0[1])*u[0]
            for k,(t,b) in enumerate(zip(ts,zero,strict=True),2):
                # z^{k+1} ubar differentiates to i(k+1) S z^k − i z^{k+1} ubar.
                zz=s.j.mul(b,s.j.scale(u,k+1))
                inv=s.j.scale(s.j.conj(z),1/(z[0]**2+z[1]**2))
                power=s.j.mul(zz,inv)
                deriv=s.j.mul((0,1),s.j.add(s.j.scale(power,s.S),s.j.scale(b,-1)))
                assert t==s.j.add(b,s.j.scale(deriv,gamma))
    print('tilt controls passed',len(rows),2*len(rows)*(s.j.N-1),flush=True)


if __name__=='__main__':
    controls()
