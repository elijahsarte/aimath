from pathlib import Path
from ast import literal_eval
from math import log,exp,floor
from separated_492 import W,beta,rows,cuts,knots
alpha=.493
rate=.9995
def bound(k,t):
    z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in (tuple(x/1000 for x in cuts[:-1])+(2*alpha,))[k:k+2])
    return floor(1e6*exp((log(rate)-z)/alpha))/1e6
notes={k:v for k,v in knots.items() if k<118}
for logname in ['.oddLow493.log','.odd493.log','.alt39.log']:
    for line in Path(logname).read_text().splitlines():
        a,err,it,p=line.split(maxsplit=3)
        a=round(float(a)*100)
        notes[a]=literal_eval(p)
s0=Path('separated_492.py').read_text()
s=s0[:s0.index('    \'0.9999')].replace('Sharpen the strip and adapt one of eighteen contours.','Use the fifth negative coefficient of both odd maps.').replace('984)','986)')
for k,(t,R,L,m) in enumerate(rows):
    s+=f"    '{float(t):g} {float(R):.5f} {bound(k,float(t)):.6f} {float(m)}',\n"
s+=''')]
alternate = tuple(map(Q, ".72 2.12065 '''+str(bound(3,.72))+''' .28".split()))
knots = {
'''
for key,v in sorted(notes.items()):
    s+=f"    {key}: {tuple(v)},\n"
s+='}\n\n\n'
price=s0[s0.index('def price'):s0.index('def check')]
price=price.replace('2*492','2*493').replace('**492','**493').replace('(2,alternate)','(3,alternate)')
s+=price
s+='''def upper_sqrt(rad):
    den = 10**8
    up = Q(isqrt(int(rad*den**2))+1,den)
    assert rad >= 0 and up > 0 and up**2 >= rad
    return up


def check(B, M, a, delta, t, R, L):
    x0 = (a-delta)**2
    b = Q(".35")*t
    d = Q("1.5") if t < Q(".75") else 1
    assert 0 <= x0 <= 4 and 0 < b < 1 and d >= 1
    c = upper_sqrt((4-x0)/3*(1+b*b*(x0/4+Q(3,5))))
    h = (2/(d*t*t)+(1-1/Q(d))*R**2/2-x0/2+2*c
         +2*d*(1+b*b*(R**2/4+Q(3,5)/t**2))/(3*t**2))
    v = d*b/(3*t**2)
    assert h > 0
    H = (upper_sqrt(h+v*v)-v)**2
    R += delta
'''
s+=s0[s0.index('    assert H > 0'):].replace('idx == 2 and a >= Q("1.57")','idx == 3 and a >= Q("1.68")').replace('    assert len(checks) == 154 and sum(map(sum,checks)) == 4919\n','')
Path('separated_493.py').write_text(s)
