"""Optional floating-point AG-series and escape-path search: requires numpy, mpmath. No certified upper bound."""
import mpmath as m
import numpy as np
m.mp.dps=85
N=32
k=m.gamma(m.mpf(2)/3)*m.gamma(m.mpf(11)/12)/(m.sqrt(1+m.sqrt(3))*m.gamma(m.mpf(4)/3)*m.gamma(m.mpf(1)/4))
def hyper(a,b,c):
 p=[m.mpf(1)]
 for j in range(N):p.append(p[-1]*(a+j)*(b+j)/((c+j)*(j+1)))
 return p
A=hyper(m.mpf(3)/4,m.mpf(5)/12,m.mpf(4)/3);B=hyper(m.mpf(5)/12,m.mpf(1)/12,m.mpf(2)/3); W=hyper(m.mpf(2)/3,m.mpf(1),m.mpf(1))
def conv(a,b,n):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(n+1)]
Q=[m.mpf(1)];
for i in range(1,N+1): Q.append(B[i]-sum(A[j]*Q[i-j] for j in range(1,i+1)))
# power recurrence for q^M: p_n = sum(((M+1)j-n)q_j p_{n-j})/n
out=[]
for n in range(N+1):
 M=3*n+1; p=[m.mpf(1)]
 for i in range(1,n+1): p.append(sum(((M+1)*j-i)*Q[j]*p[i-j] for j in range(1,i+1))/i)
 c=sum(W[j]*p[n-j] for j in range(n+1))/M/k**(3*n);out.append(c)
print('k',k,'coeffs',[(3*i+1,float(c)) for i,c in enumerate(out[:12])]);
p0=np.zeros(3*N+2);p0[1::3]=[float(v) for v in out]

# Straight segments to sampled boundary points or numerical derivative roots.
# The finite maxima are exploratory statistics, not rigorous radius caps.
from numpy.polynomial.polynomial import polyval,polyroots,polyder
for grid in [25,45]:
 z=(np.linspace(0,1,grid)[:,None]*np.exp(1j*np.linspace(0,np.pi/3,grid))).ravel()
 t=np.linspace(0,1,grid)
 for n,rho in [(31,.95),(61,.95),(97,.95),(97,.96),(97,.965),(97,.97),(97,.975),(97,.98)]:
  p=p0[:n+1]*rho**np.arange(-1,n)
  roots=polyroots(polyder(p)); roots=roots[np.abs(roots)<1]
  q=np.r_[np.exp(2j*np.pi*np.arange(96)/96),roots]; vals=[]
  for x in np.array_split(z,32):
   path=x[:,None,None]+(q[None,:,None]-x[:,None,None])*t[None,None,:]
   caps=np.max(abs(polyval(path,p)-polyval(x,p)[:,None,None]),axis=2)
   vals.extend(caps.min(axis=1))
  print('grid',grid,'degree',n,'dilation',rho,'critical candidates',len(roots),'sample max',max(vals),'source',z[np.argmax(vals)],flush=True)
print('EXPLORATORY ONLY: no continuous cover, no certified critical roots, no global cap.')
