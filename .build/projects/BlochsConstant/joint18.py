"""Independent joint projection certificates at rational balanced triples.
Optimizer output is discovery only. Verification uses exact Fractions.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from radial17 import mul, upper_sqrt, tail, bound, R, N, GRID
ROOT=Path(__file__).resolve().parent
C=Q(32888,10000)

def add(a,b): return a[0]+b[0],a[1]+b[1]
def scale(a,s): return a[0]*s,a[1]*s
def conj(a): return a[0],-a[1]
def unit(t): return (1-t*t)/(1+t*t),2*t/(1+t*t)
def triple(t,v):
    assert 0<=t<=Q(3,5) and 0<=v<=1
    a=unit(t); b=unit(t*v); W=a[0]/(a[0]+b[0]); diff=W*v*(1+t*t)/(1+(t*v)**2)
    u=[a,conj(a),scale(b,-1)]; p=[(1-W+diff)/2,(1-W-diff)/2,W]
    assert all(x>=0 for x in p) and sum(p)==1
    assert all(x*x+y*y==1 for x,y in u)
    assert sum(w*x for w,(x,y) in zip(p,u))==sum(w*y for w,(x,y) in zip(p,u))==0
    return u,p

def coef_bound(k): return Q(1) if k==2 else C if k==3 else bound(k)
def powseq(z):
    x=mul(z,z)
    for _ in range(2,N+1):
        yield x
        x=mul(x,z)

def row_data(t,v,extra=()):
    u,p=triple(t,v); base=json.loads((ROOT/'radial_dual17.json').read_text())['rows']; result=[]
    for atom in u:
        for i,j,a,b,d,_ in base:
            assert d>0 and a*a+b*b==d*d
            z=(Q(i,GRID),Q(j,GRID)); eta=(Q(a,d),Q(b,d)); rsq=z[0]**2+z[1]**2
            assert 0<rsq<=Q(81,100)
            rho=upper_sqrt(rsq); assert 0<rho<1 and rho*rho>=rsq
            rhs=1/(1-rsq)+tail(rho)-eta[0]
            for zz,ee in [(z,eta),(conj(z),conj(eta))]:
                result.append(('sample',mul(zz,atom),ee,rhs))
    # Rotate coefficient disk constraints too. Bounds are valid for the true coefficients.
    for atom in u:
        for phase in [(1,0),(-1,0),(0,1),(0,-1)]:
            result.append(('a2',mul(phase,mul(atom,atom)),None,Q(1)))
    for i,j,a,b,d in extra:
        assert all(type(x) is int for x in (i,j,a,b,d)) and d>0 and a*a+b*b==d*d
        z=(Q(i,GRID),Q(j,GRID)); eta=(Q(a,d),Q(b,d)); rsq=z[0]**2+z[1]**2
        assert 0<rsq<=Q(81,100)
        rho=upper_sqrt(rsq); assert rho<1 and rho*rho>=rsq
        result.append(('sample',z,eta,1/(1-rsq)+tail(rho)-eta[0]))
    return result

def verify_one(record):
    t,v=Q(record['t']),Q(record['v']); u,p=triple(t,v)
    powers=[list(powseq(a)) for a in u]
    residual=[scale(add(add(scale(powers[0][j],p[0]),scale(powers[1][j],p[1])),scale(powers[2][j],p[2])),R**(k+1)/(k+1)) for j,k in enumerate(range(2,N+1))]
    rows=row_data(t,v,record.get('extra',[])); cost=Q(0); seen=set()
    for index,ws in record['dual']:
        assert type(index) is int and 0<=index<len(rows) and index not in seen
        seen.add(index); w=Q(ws); assert w>=0
        kind,z,eta,rhs=rows[index]; cost+=w*rhs
        if kind=='a2': residual[0]=add(residual[0],scale(z,w))
        else:
            for j,x in enumerate(powseq(z)): residual[j]=add(residual[j],scale(mul(eta,x),w))
    err=sum((abs(x)+abs(y))*coef_bound(k) for k,(x,y) in enumerate(residual,2))
    integ_tail=Q(34,25)*R**(N+2)*(1+Q(1,N+2))/(1-R)
    lower=R-cost-err-integ_tail
    target=Q(record['witness']); h=Q(record['halfwidth']); assert h>=0
    # Uniform Lipschitz bound in t,v is 20 per coordinate; see RESEARCH18.md.
    assert lower-40*h>=target, (float(lower),float(target),float(h))
    return {'t':str(t),'v':str(v),'rows':len(seen),'point_lower':float(lower),'box_halfwidth':str(h),'box_witness':str(target)}

def lipschitz_check():
    # For t in [0,3/5], v in [-1,1], c(t),c(tv)>=8/17.
    # |c'|<=12/5, |dc(tv)/dv|<=36/25.
    den=Q(16,17); Wt=Q(12,5)/den; Wv=Q(36,25)/den
    ratio=Q(34,25); ratio_t=Q(6,5)*(1+ratio); vr_v=ratio*(1+Q(18,25))
    dt=Wt*ratio+ratio_t; dv=Wv*ratio+vr_v
    m=R/(1-R*R); assert m<Q(9,10)
    Lt=m*(2*Wt+dt)+4*m; Lv=m*(2*Wv+dv)+Q(12,5)*m
    assert Lt<20 and Lv<20
    return {'t_lipschitz_upper':float(Lt),'v_lipschitz_upper':float(Lv)}

BOXES=[('1/10','0','35/100000'),('1/5','0','69/100000'),('1/5','1/4','64/100000'),
       ('1/5','1/2','50/100000'),('1/5','3/4','25/100000'),('2/5','1/2','8/100000'),
       ('1/2','1/2','1/100000'),('3/10','1/4','31/100000'),('577/1000','1/2','5/100000')]

def verify(data=None):
    assert __debug__
    lipschitz_check()
    if data is None: data=json.loads((ROOT/'joint_duals18.json').read_text())
    assert data['radius']==str(R) and data['degree']==N
    return [verify_one(r) for r in data['records']]

def certify():
    data=json.loads((ROOT/'joint_duals18.json').read_text())
    assert [(Q(r['t']),Q(r['v']),Q(r['halfwidth'])) for r in data['records']]==[tuple(map(Q,b)) for b in BOXES]
    assert all(Q(r['witness'])==Q(449,1000) for r in data['records'])
    text=(ROOT/'BlochFresh/JointMeasures18.lean').read_text()
    for t,v,h in BOXES:
        t=f'({t})' if '/' in t else t; v=f'({v})' if '/' in v else v
        assert f'box18 t v {t} {v} ({h})' in text
    assert 'coveredPositive18 t |v|' in text and '449/1000' in text
    # Antipodal average is the radial projection of the odd primitive
    # whose derivative is even; reuse the exact a3=0 certificate.
    from radial17 import certify as radial_certify
    anti=radial_certify();assert Q(anti['near_radius'])==Q(448507,1000000)
    return {'boxes':verify(data),'lipschitz':lipschitz_check(),'antipodal_witness':anti['near_radius']}

def discover(t,v,rounds=0):
    import numpy as np
    from scipy.optimize import linprog
    u,p=triple(t,v); ks=np.arange(2,N+1); z=np.array([complex(float(a),float(b)) for a,b in u]); pw=np.array([float(w) for w in p]); mom=pw@(z[:,None]**ks); obj=R.__float__()**(ks+1)/(ks+1)*mom
    A=[]; b=[]
    for kind,z,eta,rhs in row_data(t,v):
        zz=complex(*map(float,z))
        if kind=='sample': c=complex(*map(float,eta))*zz**ks
        else: c=np.zeros(N-1,complex);c[0]=zz
        A.append(np.r_[c.real,-c.imag]);b.append(float(rhs))
    bounds=[(-float(coef_bound(k)),float(coef_bound(k))) for k in ks]*2
    extra=[]
    if rounds:
        points=[(i,j) for i in range(-72,73) for j in range(-72,73) if 0<i*i+j*j<=72**2]
        zz=np.array([complex(i,j)/GRID for i,j in points]); rho=abs(zz); Z=zz[:,None]**ks
        caps=1/(1-rho*rho)+1.36*rho**(N+1)*((N+3)-(N+2)*rho)/(1-rho)**2
    for it in range(rounds+1):
        sol=linprog(np.r_[obj.real,-obj.imag],A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        if not sol.success: raise RuntimeError(sol.message)
        if it==rounds or float(R)+sol.fun>.46: break
        f=1+Z@(sol.x[:N-1]+1j*sol.x[N-1:]);viol=abs(f)-caps
        ids=np.argsort(viol)[-160:];ids=ids[viol[ids]>1e-9]
        if not len(ids): break
        for ix in ids:
            angle=-np.angle(f[ix]);sgn=1
            if abs(angle)>np.pi/2: angle-=np.sign(angle)*np.pi;sgn=-1
            n=int(round(np.tan(angle/2)*10000));m=10000;a=sgn*(m*m-n*n);bb=sgn*2*m*n;d=m*m+n*n
            extra.append([*points[ix],a,bb,d]);ph=complex(a,bb)/d;c=ph*Z[ix];A.append(np.r_[c.real,-c.imag]);b.append(float(caps[ix]-ph.real))
    dual=[[i,str(Q(round(-w*10**14),10**14))] for i,w in enumerate(sol.ineqlin.marginals) if w<0]
    return float(R)+sol.fun,dual,extra

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--discover',action='store_true');p.add_argument('--point',nargs=2);p.add_argument('--rounds',type=int,default=5);p.add_argument('--halfwidth',default='0');p.add_argument('--witness',default='448503/1000000');a=p.parse_args()
    if a.point:
        t,v=map(Q,a.point);val,dual,extra=discover(t,v,a.rounds)
        record={'t':str(t),'v':str(v),'dual':dual,'extra':extra,'witness':a.witness,'halfwidth':a.halfwidth}
        print('floating relaxation (discovery only):',val,flush=True)
        try: print(json.dumps(verify_one(record),indent=2))
        except AssertionError as e: print('NOT CERTIFIED:',e);raise SystemExit(1)
        out=ROOT/'joint_point18_discovered.json';out.write_text(json.dumps({'radius':str(R),'degree':N,'records':[record]},indent=2)+'\n');print('Exact local record:',out);raise SystemExit(0)
    if a.discover:
        records=[]; scan=[]
        for t,v in [(Q(1,10),Q(0)),(Q(1,5),Q(0)),(Q(1,5),Q(1,4)),(Q(1,5),Q(1,2)),(Q(1,5),Q(3,4)),(Q(2,5),Q(1,2)),(Q(1,2),Q(1,2))]:
            val,dual,extra=discover(t,v);print(t,v,val,flush=True);scan.append({'t':str(t),'v':str(v),'relaxed_lower':val})
            if val>.458:
                record={'t':str(t),'v':str(v),'dual':dual,'extra':extra,'witness':'449/1000','halfwidth':'1/10000'}
                try: print(verify_one(record),flush=True)
                except AssertionError as e: print('exact rejection',e,flush=True);continue
                records.append(record)
        (ROOT/'joint_duals18_discovered.json').write_text(json.dumps({'radius':str(R),'degree':N,'records':records,'numerical_scan':scan},indent=2)+'\n')
    else: print(json.dumps(verify(),indent=2))
