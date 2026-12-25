from pathlib import Path
from ast import literal_eval
from math import log,exp,floor
from separated_491 import W,beta
import sys
sys.argv=['','0.492','0.9995']
exec(Path('.cut39.py').read_text())
def bound(k,t):
    z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in (cuts+(2*alpha,))[k:k+2])
    return floor(1e6*exp((log(rate)-z)/alpha))/1e6
notes={}
for logname in ['.49239.log','.cut39.log','.last39.log']:
    for line in Path(logname).read_text().splitlines():
        a,err,it,p=line.split(maxsplit=3)
        a=round(float(a)*100)
        if logname=='.last39.log' and (a<158 or a>=184):continue
        notes[a]=literal_eval(p)
s='''"""OpenAI Codex. Sharpen the strip and adapt one of eighteen contours."""
from math import isqrt
from separated_strip import (Q, factorial, positive, plus, scale, mul,
                             norm_square, norm_param, beta, W)

r = 1/W
cuts = (0, 35, 90, 133, 197, 240, 322, 430, 535, 630, 720, 790,
        818, 845, 870, 890, 910, 935, 984)
rows = [tuple(map(Q, row.split())) for row in (
'''
prices=[0,.5,.38,.22,.12,.07,.04,.02,.01]+[0]*9
for k,(t,R,_) in enumerate(rows):
    s+=f"    '{float(t):g} {float(R):.5f} {bound(k,float(t)):.6f} {prices[k]}',\n"
s+=''')]
alternate = tuple(map(Q, ".83 2.06026 '''+str(bound(2,.83))+''' .42".split()))
knots = {
'''
for key,v in sorted(notes.items()):
    s+=f"    {key}: {tuple(v)},\n"
s+='}\n\n\n'
s0=Path('separated_491.py').read_text()
price=s0[s0.index('def price'):s0.index('def cell')]
price=price.replace('for t,R,L in rows','for t,R,L,m in rows+[alternate]').replace('2*491','2*492').replace('**491','**492').replace('for k,(t,R,L) in enumerate(rows):','for k,(t,R,L,m) in [*enumerate(rows),(2,alternate)]:').replace('            m = prices[k-1]\n','')
s+=price
s1=Path('separated_strip.py').read_text()
check=s1[s1.index('def check'):s1.index('def cell')]
check=check.replace('    H = Q(8,3)*(1+t**(-2))-(a-delta)**2','''    x0 = (a-delta)**2
    rad = (4-x0)/3
    den = 10**8
    up = Q(isqrt(int(rad*den**2))+1,den)
    assert 0 <= x0 <= 4 and up > 0 and up**2 >= rad
    H = Q(8,3)/t**2-x0/2+2*up''')
s+=check
s+=s0[s0.index('def cell'):].replace('    for row in rows:\n        k = check(B,M,a,Q(1,n),*row)','''    for idx,row in enumerate(rows):
        if idx == 2 and a >= Q("1.57"):
            row = alternate
        k = check(B,M,a,Q(1,n),*row[:3])''')
Path('separated_492.py').write_text(s)
