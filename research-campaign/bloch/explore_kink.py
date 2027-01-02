"""OpenAI Codex. Numerical search only, including linearized kink correction."""
from direct_price import *
from direct_correction import edges,key
from spectral_modes import coefficients, terms, basis as modes
from kink_basis import panel
from functools import lru_cache

@lru_cache(None)
def gradients(word,l):
    o,g=coefficients(word,l)
    return o,[(None,sum(x*y for x,y in zip(g,terms(m,e,j,1)))) for m,e,j in modes]
from collections import defaultdict

def point(b):
 return complex(b.x/S,3**.5*b.y/S)

def quadratic():
    matrix=defaultdict(float)
    seen=set()
    for p,q,w,u,l in edges():
        size=0
        for j in range(3):
            for eps in (-1,1):
                def image(v):
                    return key(tuple((j+eps*t)%3 for t in v))[0]
                pair=tuple(sorted((image(w),image(u))))
                if pair not in seen:
                    size+=1
                    seen.add(pair)
        if not size:continue
        coeff=[defaultdict(float) for _ in modes]
        jump={(e,i):defaultdict(float) for e in range(2) for i in range(8)}
        for a,v in ((p,w),(q,u)):
            if not any(a):continue
            o,terms=gradients(v,l)
            for j,t in enumerate(a):
                if not t:continue
                c,d=dirs[j]
                z=complex(-2*c*d,(-1)**o*(c*c-d*d))*(1 if t>0 else -1)
                for i,((m,e,b),(_,h)) in enumerate(zip(modes,terms)):
                    coeff[i][abs(t)]+=(z*point(h)).real*(1 if v==w else (-1)**(m+e))
                    if m==e+1 and b<8:
                        jump[e,b][abs(t)]+=(z*point(h)).real
        for e in (0,1):
            vectors,shifts=panel(e,8)
            rhs=[jump[e,i] for i in range(8)]
            for i,row in enumerate(vectors):
                for k,v in row.items():
                    for a,x in coeff[modes.index(k)].items():
                        rhs[i][a]-=x*v.x/S
            for i,(d,transform) in enumerate(shifts):
                for j,t in transform:
                    for a,x in rhs[i].items():
                        rhs[j][a]-=x*t.x/S
                for a,x in rhs[i].items():
                    for b,y in rhs[i].items():
                        matrix[a,b]+=size*x*y/float(d)
        for (m,e,j),c in zip(modes,coeff):
            energy=.433**(2*m+4)*(1 if m else 2)/(m+2+2*j)
            for r,x in c.items():
                for s,y in c.items():
                    matrix[r,s]+=size*x*y/energy
    return matrix

def synth(w):
 g=sum(6*(u*L[i]+u*u*(.2501*U[i]-.5*M[i]))/1e9 for i,u in enumerate(w))
 e=0
 for p,m,a,b in samples:
  def ten(p):
   x,y,z,t=1,0,0,1
   for j,(c,d) in zip(p,dirs):
    v=(1 if j>0 else -1)*w[abs(j)]
    x-=v*c*d;y+=v*c*c;z-=v*d*d;t+=v*c*d
   det=x*t-y*z
   return (t*t+y*y)/det-1,(x*x+z*z)/det-1,-(t*z+x*y)/det
  i,j,k=ten(p)
  i,j,k=-i,-j,-k
  for q in range(3):
   u,v,r=ten([p[l] if l==q else 0 for l in range(3)])
   i+=u;j+=v;k+=r
  e+=((i+j)*m+(i-j)*a+2*k*b)/2
 return g+e+sum(v*w[i]*w[j] for (i,j),v in mat.items())
dirs=[(c.approx(),d.approx()) for c,d in ROT]
samples=[(p,m.x/S,y.x/S,y.y*3**.5/S) for p,m,y in moments()[1]]
mat=quadratic()
w=[0]+[u/10**6 for u in SCALED[1:]]
print(synth(w))
for _ in range(12):
 for i in range(1,8):
  w[i]=0
  f=synth(w)
  w[i]=1e-5;v=synth(w)-f
  w[i]=-1e-5;u=synth(w)-f
  w[i]=(u-v)/(u+v)*.5e-5
 print([round(x*1e6) for x in w],synth(w),flush=True)
