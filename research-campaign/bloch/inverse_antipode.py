"""OpenAI Codex. Optimize the minimum antipodal projection directly."""
from inverse_exchange import *
from inverse_stationary import objective as _shift
from inverse_stationary_gate import source
from ellipsoid50 import penalty
from math import isqrt
from types import FunctionType


def objective(index):
    R=s.R
    res=[[0,0] for _ in range(s.j.N-1)]
    for k in range(2,s.j.N+1,2):
        a,b,d=s.triple_int((R**(k+1)/(k+1),Q(0)))
        s.add_product(res,k-2,s.D,0,a,b,d)
    return res,R


def substitute(fn):
    return FunctionType(fn.__code__,dict(fn.__globals__,objective=objective),fn.__name__,fn.__defaults__)


def score(dual,extra):
    res,_=objective(0)
    total=Q(1)
    cost=0
    atoms,_=s.j.triple(Q(0),Q(0))
    assert len(dict(dual))==len(dual)
    for idx,w in dual:
        assert type(idx) is int and w>0
        kind,z,eta,rhs=s.selected_row(idx,atoms,extra)
        cost+=s.ceil(w*rhs*s.D)
        total+=w
        if kind=='a2':
            a,b,d=s.triple_int(s.j.scale(z,w))
            s.add_product(res,0,s.D,0,a,b,d)
        else:
            a,b,d=s.triple_int(s.j.scale(eta,w))
            for k,(x,y) in enumerate(s.powers(z),2):
                s.add_product(res,k-2,x,y,a,b,d)
    W=s.ceil(total)
    count=len(dual)+5
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count)
                   for k,(x,y) in enumerate(res,2)])
    return s.R-Q(cost,s.D)-err-s.primitive_tail(s.R)


def discover(count):
    data=read('shifted_circle52.json')
    a,b,rows=json.loads(FILE.with_name('inverse_support.json').read_text())['54']
    extra=list(data['extra'])
    dual=[(i,Q(w,a)) for i,w in rows]
    with TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'curve')
        run(['g++','-O3','-std=c++17',str(FILE.with_name('section_dual_curved_hint.cpp')),
             '-o',exe],check=True)
        for n in range(count):
            old=len(extra)
            extra.extend(substitute(violated)(0,dual,Q(0),Q(0),extra,.95))
            keys=dict(dual)
            for k in range(old+426,426+len(extra)):
                keys[k]=Q(0)
            dual,lam,beta=substitute(hint)(0,list(keys.items()),Q(0),Q(0),extra,exe,.95,130,target=Q(1))
            dual=[p for p in dual if p[1]]
            print(n,len(dual),float(lam),float(beta),float(score(dual,extra)),flush=True)
    return dual,extra
