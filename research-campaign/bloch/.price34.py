from bloch31lim import p
import inverse_contact_slope as ic
from inverse_contact_slope import *
p=joint(transfer(p))
for u in ['2.1311','2.1','2.05']:
 ic.B=Q(u);ic.K=ic.B-FLOOR
 for l in range(4527468,4527487,1):
    a,b,c=ic.cover(p,Q(l,10**7))
    print(u,l,a,b,tuple(map(float,c)) if c else '',flush=True)
    if c:break
