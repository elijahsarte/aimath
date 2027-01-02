src=open('.verify38.py').read().replace('rows=[]','''for line in open('.ell38log'):
    a,score,it=line.split()[:3]
    if float(score)<1: knots[round(float(a)*100)]=tuple(ast.literal_eval(line[line.index('['):]))
print(knots)
rows=[]''').replace('range(100)','range(60,100)')
exec(src)
