import ast
exec(open('.opt33.py').read().split('TT=')[0])
exec(open('.simple35.py').read().split('if __name__==')[0])
P={}
for f in ('.simple35out','.more35out'):
 for x in open(f):
    P[round(float(x.split()[0])*10)]=tuple(ast.literal_eval(x[x.index('['):x.index(']')+1])[1:])
assert len(P)==21
alpha=.489;u=.69;W=u*(1+u);beta=(1+u)/u
cuts=(*cuts,2*alpha)
data=[]
for idx,t in enumerate(T):
    v=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in cuts[idx:idx+2])
    data.append(f'        "{t} {ceil(bound(t)*1e5)/1e5} {floor(exp((log(.999)-v)/alpha)*1e5)/1e5}",')
old=open('separated_strip.py').read()
head='''"""OpenAI Codex. Sixteen contours with joint area and strip tests."""
from separated_strip import Q, factorial, positive, plus, norm_square, check, r, beta, W

cuts = '''+repr(tuple(round(1000*s) for s in cuts))+'''
rows = [
    tuple(map(Q, row.split()))
    for row in (
'''+ '\n'.join(data)+'''
    )
]
proposals = [
'''+''.join('    '+repr(P[i])+',\n' for i in range(21))+''']


'''
main=old[old.index('def price'):old.index('def check')].replace('485','489')+old[old.index('def cell'):]
open('separated_sixteen.py','w').write(head+main)
