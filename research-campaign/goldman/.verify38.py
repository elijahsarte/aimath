from separated_fortynine import *
from math import log,exp,floor
import ast,sys
from separated_fortynine import knots
alpha=Q(sys.argv[1])
rate=Q(sys.argv[2])
r=1/W
exec(open('.try38.py').read().split('if __name__==')[0])
cuts=tuple(map(lambda c:round(c*1000),cuts))+(round(2*alpha*1000),)
for line in open('.try38log'):
    if float(line.split()[1][1:-1])>0: continue
    knots[round(100*float(line.split()[0]))]=tuple(ast.literal_eval(line[line.index('['):line.index(']')+1])[1:])
rows=[]
for k,t in enumerate(T):
    m=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(1-s)*log(1-s) for s in [x/1000 for x in cuts[k:k+2]])
    L=Q(floor(exp((log(rate)-m)/alpha)*1e6),10**6)
    rows.append((Q(str(t)),Q(str(rr[t])),L))
print([float(L) for t,R,L in rows],flush=True)
exec(open('separated_fortynine.py').read().split('def cell')[1].split('if __name__')[0].replace('(i,n):','def cell(i,n):',1).replace('3200','6400'))
for i in sorted(range(100), key=lambda i:abs(i-80)):
    try:
        v=cell(i,100)
        print(i,len(v),flush=True)
    except AssertionError as e:
        print('FAIL',i,e,flush=True)
