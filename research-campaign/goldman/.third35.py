from math import *
def cap(t):
  z=1/t;T=-log(1-t*t)
  def residual(q):
    return max(((q-z)**2+max(0,q*q-z*z+m*(q**3-z**3)-sqrt((2+3*q*m)**2+4.5*m*m))**2/(2+3*m*m),m) for m in [i/100 for i in range(151)])
  left=z+t;right=2*z
  for _ in range(36):
    q=(left+right)/2
    if residual(q)[0]<T:left=q
    else:right=q
  return right,residual(right)
for t in (.9999,.91,.85,.8,.67,.56,.48,.4,.32,.25,.195,.15,.11,.08,.05,.025,.01,.005):print(t,cap(t))
