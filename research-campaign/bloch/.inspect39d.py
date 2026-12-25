from bloch31lim import p
from inverse_contact_tail import *
p=joint(transfer(p))
c=(Q(7949, 20480), Q(32559109, 83886080), Q(20761137, 20971520), Q(10380569, 10485760))
u=Q('.4527495')
print('midpoint',midpoint(c,u),list(map(float,c)),float(gap(c[1],c[2])),float(cot(c[0],c[2])))
m=integrated(c,u)
print("m",float(m),"remote",float(remote(c,u,m)+u-p[SAMPLE]))
for v,k in sorted((cross(c,k,u)+u-p[k],k) for k in p)[:5]:print(float(v),list(map(float,k)),float(p[k]),float(gap(*k)),float(cot(*k)),float(turn(c,k,m,u)+u-p[k])if cot(*k)==0 else None)
a,b,d,e=c
g=gap(b,d)
h=angle(cot(a,d))
for k in p:
 if not allowed(*k)or not(k==SAMPLE or cot(*k)==0): continue
 x,y=k
 w=(1+x*x)*(1-y)/(4*(1-x*x*y))
 r=gap(x,y)-g
 beta=angle(cot(x,y))
 print(k[0],float(FLOOR+2*(p[k]-u-K*(1-w)*r**2/2)/(w*(beta-h)**2)))
