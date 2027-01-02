import ast
f=open('.test38log')
knots=ast.literal_eval(next(f))
bounds=ast.literal_eval(next(f))
for line in open('.ell38clog'):
    a,score,it=line.split()[:3]
    if float(score)<1:knots[round(float(a)*100)]=tuple(ast.literal_eval(line[line.index('['):]))
src=open('separated_fortynine.py').read().replace('49/100','491/1000').replace('check, r,','check,')
src=src[:src.index('cuts =')]+'''r = 1/W
cuts = (0,40,128,*prior[3:-1],982)
bounds = list(map(Q,"'''+ ' '.join(str(x) for x in bounds) +'''".split()))
rows = [(t,R,H) for (t,R,_),H in zip(contours,bounds,strict=True)]
knots = {
'''+''.join(f'    {i}: {v},\n' for i,v in sorted(knots.items()))+'''}


def price():
    rate, p = Q('.9995'), 32600
    assert 0 < r < 1 and r*W == 1
    a = 1/beta
    assert 0 < a < 1 and W**2/(W**2-1) < 4
    assert Q(22,7)/(8*a*(1-a)) < Q('1.14')**4
    assert all((R+2)**3 < Q('5.2')*L**3 for t,R,L in rows)
    assert Q(2*p+1,2*(p+1))*Q(p,p+1) > Q('.99')
    assert 2*(1+beta/(2*p))*Q('1.14')*2*Q('5.2') < 24*Q('.99')
    assert 24**4*p**5*rate**(4*p) < 1
    assert Q(p+1,p)**5 * rate**4 < 1
'''+src[src.index('    assert cuts[0]'):]
src=src.replace('490','491') if False else src.replace('2*490','2*491').replace('**490','**491')
src=src.replace('    assert 8064**2*p**3*rate**(2*p)<1\n    assert Q(p+1,p)**3*rate**2<1\n','').replace('assert n < 3200','assert n < 12800')
src=src.replace('    checks = [v for i in range(100) for v in cell(i,100)]','''    checks = []
    for i in [*range(95,100),*range(70,95),*range(70)]:
        checks.extend(cell(i,100))
        print(i,len(checks),flush=True)''')
open('separated_491.py','w').write(src)
