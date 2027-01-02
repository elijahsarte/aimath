from direct_price import *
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
 return g+e
dirs=[(c.approx(),d.approx()) for c,d in ROT]
samples=[(p,m.x/S,y.x/S,y.y*3**.5/S) for p,m,y in moments()[1]]
w=[0]+[u/10**6 for u in SCALED[1:]]
print(synth(w))
for _ in range(8):
 for i in range(1,8):
  w[i]=0
  f=synth(w)
  w[i]=1e-5;v=synth(w)-f
  w[i]=-1e-5;u=synth(w)-f
  w[i]=max(0,(u-v)/(u+v)*.5e-5)
 print([round(x*1e6) for x in w],synth(w),flush=True)
direct([round(x*1e6) for x in w])
