"""Exact regressions for supported weighted energies and actual pairings."""
from itertools import product
from fractions import Fraction as Q
from three_shear15 import S,SS,I,det
from upper29 import T
from tensor32 import entries
from tensor36 import mix

def check():
 assert __debug__
 M=4*T*T/(1-T*T);support=trace=pairs=zero=0
 for signs in product((-1,0,1),repeat=3):
  A=[[I[i][j]+T*sum(t*B[i][j] for t,B in zip(signs,SS)) for j in range(2)] for i in range(2)]
  a,b,c=entries(A);tr=a+c-2;assert tr.sign()>=0 and (M-tr).sign()>=0;trace+=1
  for x,y in product(range(-1,2),repeat=2):
   N=x*x+y*y
   for L in (N,0,100):
    if tr.sign()==0 or L==N:
     assert (tr*N).sign()>=0 and (M*L-tr*N).sign()>=0;support+=1
     if tr.sign()==0:zero+=1
   for u,v in product(range(-1,2),repeat=2):
    E=mix(a,b,c,u,v,u,v);F=mix(a-1,b,c-1,x,y,u,v);B=mix(a,b,c,x,y,u,v)
    assert all((tr*N+E+d*2*F).sign()>=0 and (mix(a,b,c,x,y,x,y)+E+d*2*B).sign()>=0 for d in (-1,1));pairs+=1
 return {'face_cases':27,'trace_checks':trace,'support_checks':support,'zero_support_checks':zero,'pair_checks':pairs,'trace_excess_upper':str(M)}
if __name__=='__main__':print(check())
