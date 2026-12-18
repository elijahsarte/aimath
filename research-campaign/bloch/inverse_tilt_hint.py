"""OpenAI Codex. Floating search for endpoint duals, exact verification via price."""
from inverse_tilt import Q,inputs,s,CHAIN,Path,read,json,price,coefficients,LEVEL,OFFSET,UNIT
from inverse_stationary import row_feature,boxes,run
from tempfile import TemporaryDirectory


def tilt_hint(i,rows,data,exe,gamma,target,rounds=120,rho=.95):
    dual,lam,beta,extra=inputs(i,rows,data)
    _,features=coefficients(i,gamma)
    atoms,_=s.j.triple(Q(0),Q(0))
    scale=100
    lines=[f'{len(dual)+2} {len(features)} {rounds} {rho}']
    for (a,b),bound in zip(features,boxes(),strict=True):
        lines.append(f'{float(a*scale)} {float(b*scale)} {float(bound)}')
    for idx,w in dual:
        feature,rhs=row_feature(idx,atoms,extra)
        lines.append(f'0 {float(w*scale)} {float(rhs)}')
        lines.extend(f'{x/s.D} {y/s.D}' for x,y in feature)
    R=s.R
    for signed,value,cost in ((False,lam,target-R+s.primitive_tail(R)),(True,beta,Q(0))):
        lines.append(f'{1000 if signed else 0} {float(value*scale)} {float(cost)}')
        for k in range(2,s.j.N+1):
            h=float(R**(k+1)/(k+1)) if k%2==0 else 0
            lines.append(f'0 {h*k}' if signed else f'{h} 0')
    result=run([exe],input='\n'.join(lines),text=True,capture_output=True,check=True)
    weights=[Q(int(x),UNIT) for x in result.stdout.split()]
    assert len(weights)==len(dual)+2 and min(weights[:-1])>=0
    dual=[(j,w) for (j,_),w in zip(dual,weights[:-2],strict=True) if w]
    return dual,weights[-2],weights[-1],extra


def explore():
    data=read('shifted_circle52.json')
    rows=json.loads(Path(__file__).with_name('inverse_scatter.json').read_text())
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'joint')
        run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for i in map(int,rows):
            x,y=s.geometry(i)[0]
            margins=[]
            for a in (0,-1,1,-5,5):
                gamma=Q(a,100)
                p=tilt_hint(i,rows,data,exe,gamma,LEVEL)
                v=price(i,gamma,*p,LEVEL)
                margins.append(round(float(v+OFFSET*(y+gamma*x)-LEVEL),7))
            print(i,*margins,flush=True)


if __name__=='__main__':
    explore()
