from bloch31lim import p
import inverse_contact_perp as m
from inverse_contact_perp import *
p=joint(transfer(p))
for v in [19,8,1]:
 m.V=Q(v)
 for i in range(4527470,4527479):
    a,b,c,z=cover(p,Q(i,10**7))
    print(v,i,a,b,c,tuple(map(float,z)) if z else '',flush=True)
    if z:break
