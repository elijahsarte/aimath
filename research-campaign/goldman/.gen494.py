from pathlib import Path
from ast import literal_eval
from math import log,exp,floor
from separated_493 import W,beta,rows,cuts
alpha=.494
rate=.9995
cuts=cuts[:-1]+(988,)
newcuts=(0,26,93,129,*cuts[4:12],821,*cuts[13:])
def bound(k,t,cs=cuts):
    z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in [x/1000 for x in cs[k:k+2]])
    return floor(1e6*exp((log(rate)-z)/alpha))/1e6
notes={}
for logname in ['.g494.log','.res39.log']:
    for line in Path(logname).read_text().splitlines():
        if line.startswith('['):continue
        a,err,it,p=line.split(maxsplit=3)
        a=round(float(a)*100)
        notes[a]=literal_eval(p)
s0=Path('separated_493.py').read_text()
s=s0[:s0.index('    \'0.9999')].replace('Use the fifth negative coefficient of both odd maps.','Use a two-dimensional compression to control exterior coefficients.').replace('986)','988)')
pw=[(.88,2.04252,.68),(.8,2.06155,.59),(.67,2.16599,.44)]
alt=[0,1,2,3,11,12]
for k,(t,R,L,m) in enumerate(rows):
    if k in (1,2,3):t,R,m=pw[k-1]
    s+=f"    '{float(t):g} {float(R):.5f} {bound(k,float(t)):.6f} {float(m)}',\n"
s+=''')]
alternate = tuple(map(Q, ".72 2.11413 '''+str(bound(3,.72))+''' .50".split()))
dual = {Q(t): tuple(map(Q, data.split())) for t,data in (
    (".88", "3.982592 .25 .995648"),
    (".80", "3.624896 .24 .9151049952"),
    (".67", "3.028736 .215 .7818303392"),
    (".72", "3.2672 .225 .836199"),
)}
middle_cuts = (0,26,93,129,*cuts[4:12],821,*cuts[13:])
middle_prices = {
'''
for k in alt:
    t=pw[k-1][0] if k in (1,2,3) else float(rows[k][0])
    s+=f'    {k}: Q("{bound(k,t,newcuts):.6f}"),\n'
s+='''}
middle = [(t,R,middle_prices.get(k,L),m) for k,(t,R,L,m) in enumerate(rows)]
upper = [*rows[:3],alternate,*rows[4:]]
knots = {
'''
for key,v in sorted(notes.items()):
    s+=f"    {key}: {tuple(v)},\n"
s+='}\n\n\n'
price=s0[s0.index('def price'):s0.index('def upper_sqrt')]
price=price.replace('2*493','2*494').replace('**493','**494').replace("Q('5.3')","Q('5.5')").replace('rows+[alternate]','rows+middle+upper')
price=price[:price.index('    assert cuts[0]')]+'''    for points,table in [(cuts,rows),(middle_cuts,middle),(cuts,upper)]:
        check_table(points,table,rate)


def check_table(cuts,rows,rate):
'''+price[price.index('    assert cuts[0]'):]
price=price.replace('in [*enumerate(rows),(3,alternate)]:','in enumerate(rows):')
price=price[:price.index('            v = (2+3*m*R)')]+'''            A, B = 2+3*m*R,3*m
            if t in dual:
                k,l,p = dual[t]
                assert k >= 0 and 2*p > k*l*l
                b = (k*(1+l*l/2)+p+(A-k)**2/(4*p+2*k*l*l)
                     +(B-2*k*l)**2/(8*p)+k*k*l**4/(12*p))
            else:
                b = upper_sqrt(A*A+B*B/2)
'''+price[price.index('            e = R**2'):]
s+=price
s+=s0[s0.index('def upper_sqrt'):].replace('if t < Q(".75") else 1','if t < Q(".75") else Q("1.25") if t < Q(".85") else 1')
s=s.replace('''    for idx,row in enumerate(rows):
        if idx == 3 and a >= Q("1.68"):
            row = alternate''','''    table = upper if a >= Q("1.68") else middle if Q("1.43") <= a < Q("1.55") else rows
    for row in table:''')
Path('separated_494.py').write_text(s)
