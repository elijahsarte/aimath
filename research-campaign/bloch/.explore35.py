from bloch31lim import p
from inverse_contact_cancel import *
p=joint(transfer(p))
c=tuple(map(Q,(".386975",".386975",".988986",".988986")))
q=Q(".452747")
for k,v in p.items():
 if v<q:continue
 x,y=k
 w=(1+x*x)*(1-y)/(4*(1-x*x*y))
 left=Q(1,2)-(1-y)*(1-x*x)/(4*(1+x*x*y))
 right=1-w-left
 g=gap(x,y)
 z=cot(x,y)
 r=angle(delta(g,gap(c[0],c[2])))
 s=angle(delta(z,cot(c[0],c[2])))
 d=cross(c,k,q)
 m=(B-q)**2-(1+gap(c[0],c[2])**2)*(B-S)**2
 j=(1-((B-v)/(B-q))**2)/4-distance(c,k)
 if max(v-q-d,j)>-Q('.0001'):print([round(float(z),10) for z in (x,y,w,left,right,g,z,r,s,d,v-q-d,j,m)])
