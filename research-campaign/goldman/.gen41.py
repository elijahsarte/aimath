from ast import literal_eval
from math import log,exp,floor
from separated_491 import beta,W,rows
cuts=(0,35,90,133,197,270,322,430,535,630,720,790,818,845,870,890,910,935,1000)
rate=.9995
knot={}
for file in ('.dualAll39.log','.dual39.log'):
 for line in open(file):
    j,x,l,k=line.split(maxsplit=3)
    knot[round(float(j)*100)]=tuple(literal_eval(k.strip()))
tlist=[.965,.925,.8,.67,.56,.48,.4,.32,.25,.195,.15,.11,.09,.08,.05,.025,.01,.005]
def price(t,k):
 z=max(log(beta/4)+.5*log(W)+s*log(t)+(1+s)*log(1+s)+((1-s)*log(1-s) if s<1 else 0) for s in [x/1000 for x in cuts[k:k+2]])
 return floor(exp((log(rate)-z)/.5)*10**8)
print('''"""OpenAI Codex. Joint angle and radius certificate for the half-degree estimate."""
from math import comb, factorial, isqrt
from separated_494 import Q, beta, W, upper_sqrt

S = 10**8
rate = Q(".9995")
cuts =''',cuts)
print('rows = [')
for k,t in enumerate(tlist):
 print(f'    (Q("{t}"),Q({price(t,k)},S)),')
print(']')
print(f'alternate = (Q(".72"),Q({price(.72,3)},S))')
print('knots = {')
for k,v in sorted(knot.items()):print('   ',k,':',v,',',sep='')
print('}')
