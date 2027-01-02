from bloch31lim import p
from inverse_contact_turn import *
p=joint(transfer(p))
c=(Q(64944293, 167772160), Q(129888591, 335544320), Q(10366977, 10485760), Q(82935817, 83886080))
u=Q('.4527473')
print('midpoint',midpoint(c,u),list(map(float,c)),float(gap(c[1],c[2])),float(cot(c[0],c[2])))
m=integrated(c,u)
for v,k in sorted((cross(c,k,u)+u-p[k],k) for k in p)[:5]:print(float(v),list(map(float,k)),float(p[k]),float(gap(*k)),float(cot(*k)),float(turn(c,k,m,u)+u-p[k])if cot(*k)==0 else None)
