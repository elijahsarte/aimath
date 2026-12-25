from bloch31lim import p
from inverse_contact_signed import *
p=joint(transfer(p))
c=tuple(map(Q,('.387125','.387125','.988811','.988811')))
q=Q('.4527472')
for k,v in p.items():
 if not allowed(*k) or v<q:continue
 x,y=k
 w=(1+x*x)*(1-y)/(4*(1-x*x*y))
 left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
 right=1-w-left
 g=gap(x,y)
 z=cot(x,y)
 r=delta(g,gap(c[0],c[2]))
 s=delta(z,cot(c[0],c[2]))
 d=cross(c,k,q)
 if v-q-d > -Q('.0001'):print([round(float(y),11) for y in (x,y,w,left,right,g,z,r,s,d,v-q-d)])
