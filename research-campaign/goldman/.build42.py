from ast import literal_eval
from math import log,exp,floor
from separated_half import rows,cuts
S=10**14
u=.66
W,beta=u*(1+u),(1+u)/u
alpha=.502
rate=.9995
knot={}
for file in ('.scan42.log',):
 for line in open(file):
    j,x,l,k,r,b=line.split(maxsplit=5)
    knot[round(float(j)*100)]=tuple(literal_eval(b.strip()))
def price(t,k):
 z=max(log(beta/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+((1-s)*log(1-s) if s<1 else 0) for s in [x/1000 for x in cuts[k:k+2]])
 return floor(min(exp((log(rate)-z)/alpha),exp((log(rate)-z-(2*alpha-1)*log(t+1/t+2))/(1-alpha)))*10**10)-2
print('''"""OpenAI Codex. Integer certificate for the 502/1000 degree filter."""
from math import comb, isqrt
from separated_half import Q, rate, cuts, add, mul, positive, ceil, strip, bands
from separated_strip import norm_square, positive as oldpositive, plus

S = 10**14
U = 10**8
u = Q(".66")
W, beta = u*(1+u), (1+u)/u''')
print('rows = [')
for k,(t,_) in enumerate(rows):
 print(f'    (Q("{float(t)}"),Q({price(float(t),k)},10**10)),')
print(']')
print(f'alternate = (Q(".72"),Q({price(.72,3)},10**10))')
print('knots = {')
for k,v in sorted(knot.items()):print('   ',k,':',v,',',sep='')
print('}')
