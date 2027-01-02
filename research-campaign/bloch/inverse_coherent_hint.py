"""OpenAI Codex. Numerical support suggestions for the coherent second derivative."""
from math import sqrt
import cmath
from inverse_moment_cap import Q,I,J,V,U,B
def center(t0,v0):
 t,v=J(Q(t0)),J(Q(v0),1);x=t*t
 w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
 w2=(1+x)*(1-v)/(4*(1-x*v))
 w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
 u=U+B*(v-V)
 h=2*t/(1+x*v*v)
 u1=cmath.exp(-4j*cmath.atan(float(t0)))
 u2=-cmath.exp(2j*(cmath.atan(float(t0)*float(v0))-cmath.atan(float(t0))))
 coeff=[]
 for k in range(2,60):
  c=0
  for w,g,z in ((w1,-u,1.),(w2,-u,u1),(w3,h-u,u2)):
   c+=z**k*(float(w.dd.a)+1j*k*float((2*w.d*g.x+w.x*g.d).a)-k*k*float((w.x*g.x*g.x).a))
  coeff.append(c*.59**k/(k+1))
 return coeff
def step(p,rho,coeff,N=200):
 cap=1/(1-rho*rho)**2-1
 zz=list(p.keys())
 arr=[[(z/rho)**k for k in range(2,60)] for z in zz]
 def dot(a,b):return sum(x*y.conjugate() for x,y in zip(a,b))
 b=[x/rho**k for k,x in enumerate(coeff,2)]
 M=[[dot(xx,x) for xx in arr] for x in arr]
 D=[dot(b,x) for x in arr]
 b2=dot(b,b).real
 L=max(sum(abs(x) for x in row) for row in M)
 y=list(p.values());w=y.copy()
 for i in range(N):
  g=[d-sum(z*v for z,v in zip(row,y)) for d,row in zip(D,M)]
  ss=b2-sum((a.conjugate()*(d+e)).real for a,d,e in zip(y,D,g))
  scale=sqrt(ss/cap)
  r=1/L
  a=[z+(v+scale)*r for z,v in zip(y,g)]
  x=[u*max(0,1-scale*r/(1-abs(z)**2)/max(abs(u),1e-40)) for z,u in zip(zz,a)]
  y=[a+(a-b)*i/(i+3) for a,b in zip(x,w)]
  w=x
 return {z:v for z,v in zip(zz,w) if abs(v)>1e-7}
def run(t,v,rho=.9):
 p={}
 coeff=center(t,v)
 candidates=[r*cmath.exp(.05j*i) for i in range(126) for r in (.35,.5,.6,.65,.7,.74,.78,.80)]
 for i in range(20):
  ss=[(a-sum(w*z**k for z,w in p.items()))/rho**k for k,a in enumerate(coeff,2)]
  cap=1/(1-rho*rho)**2-1
  scale=sqrt(sum(abs(x)**2 for x in ss)/cap)
  def gap(z):
   x=z/rho
   m=0j
   for a in reversed(ss):m=m*x+a.conjugate()
   return abs(1+m*x*x/scale)*(1-abs(z)**2)
  cost=.59*(sum(abs(w)/(1-abs(z)**2)-w.real for z,w in p.items())+cap*scale)
  if i==19:print(t,v,cost,flush=True)
  z=max(candidates,key=gap)
  p[z]=0
  p=step(p,rho,coeff)
 return [round(x*10**7) for z,w in p.items() for x in (z.real,z.imag,w.real,w.imag)]
if __name__=='__main__':
 print(run('.4125','.9875'))
