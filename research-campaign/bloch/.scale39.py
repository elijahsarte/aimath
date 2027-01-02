from fractions import Fraction as Q
s=open('.mix39.py').read()
lines=open('.mix39d.log').readlines()
with open('inverse_contact_mix.py','w') as o:
 o.write(s[:s.index('DATA={')])
 print('U=Q(10)\nT=Q(6)\nDATA={',file=o)
 for i,a in [(6,90),(7,95),(10,101)]:
  theta,obj,*x=map(Q,lines[i].split())
  print(f'    Q({round(theta*10**6)},10**6): ({a},Q({int(obj*10000)+3},10000),',file=o)
  xx=list(map(round,x))
  for j in range(0,len(xx),8):print('        '+', '.join(map(str,xx[j:j+8]))+',',file=o)
  print('    ),',file=o)
 print('}',file=o)
 s=s[s.index('def support'):]
 s=s.replace('1<lam<17 and XI<mu<1 and abs(eta)<1','1<lam<70 and -3<mu<0 and abs(eta)<2')
 s=s.replace('2*hx+Q(3,2)*dx','U*hx+T*dx').replace('2*hy+Q(3,2)*dy','U*hy+T*dy')
 s=s.replace('Q(7,2)','(U+T)').replace('extra+=10*','extra+=T*Q(20,3)*')
 s=s.replace('assert coeff>0 and lam>1 and mu>0','assert coeff<0 and lam>1 and mu<0')
 s=s.replace('+(lam-1)*(E-S)+coeff*slope','+(lam-1)*(E-S)-coeff*K*G').replace('mu*(level+K*dist**2/2-','mu*(FLOOR-')
 s=s.replace('Q(3,2)*lower(SAMPLE,beta)','T*lower(SAMPLE,beta)').replace('2*max(lower(k,(0,0))','U*max(lower(k,(0,0))')
 o.write('\n'+s)
