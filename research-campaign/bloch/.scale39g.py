from fractions import Fraction as Q
s=open('.pair39.py').read()
lines=open('.mix39g-5-4.log').readlines()
with open('inverse_contact_pairmean.py','w') as o:
 o.write(s[:s.index('U=Q(10)')])
 print('U=Q(5)\nT=Q(4)\nDATA={',file=o)
 for i,a in [(3,89),(6,95),(9,101)]:
  theta,obj,*x=map(Q,lines[i].split())
  print(f'    Q({round(theta*10**6)},10**6): ({a},Q({int(obj*10000)+10},10000),',file=o)
  xx=list(map(round,x))
  for j in range(0,len(xx),8):print('        '+', '.join(map(str,xx[j:j+8]))+',',file=o)
  print('    ),',file=o)
 print('}',file=o)
 s=s[s.index('def support'):]
 s=s.replace('1<lam<70 and -3<mu<0 and abs(eta)<4 and abs(chi)<2','1<lam<210 and 0<mu<12 and abs(eta)<4 and abs(chi)<3')
 s=s.replace('assert coeff<0 and lam>1 and mu<0','assert coeff>0 and lam>1 and mu>0')
 s=s.replace('+(lam-1)*(E-S)-coeff*K*G','+(lam-1)*(E-S)+coeff*slope').replace('mu*(FLOOR-', 'mu*(level+K*(max(abs(low-node),abs(high-node))+Q(1,10**6))**2/2-')
 s=s.replace(' or earlier(c,level,relevant,centers)','').replace(',mixed as earlier','')
 o.write('\n'+s)
