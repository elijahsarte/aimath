from fractions import Fraction as Q
from sys import argv
s=open('inverse_contact_profile.py').read()
lines=open('.mix41'+argv[1]+'.log').readlines()
with open('.coupled41'+argv[1]+'.py','w') as o:
 o.write(s[:s.index('U=Q(5)')])
 print('U=Q(5)\nT=Q(7)\nDATA={',file=o)
 for i in map(int,argv[2:]):
  theta,obj,*x=map(Q,lines[i].split())
  a=round(theta*1000)
  print(f'    Q({round(theta*10**6)},10**6): ({a},Q({int(obj*10000)+50},10000),',file=o)
  xx=list(map(round,x))
  for j in range(0,len(xx),8):print('        '+', '.join(map(str,xx[j:j+8]))+',',file=o)
  print('    ),',file=o)
 print('}',file=o)
 s=s[s.index('def support'):]
 s=s.replace('len(data)==168 and 1<lam<3500 and 0<mu<300 and abs(eta)<25 and abs(chi)<25','len(data)==168 and 1<lam<50000 and 0<mu<5000 and abs(eta)<500 and abs(chi)<500')
 s=s.replace('Q(25,10**6))+25*V','eta_max/10**6)+eta_max*V').replace('    extra+=Q(\'3.714\')', '    eta_max=max(abs(Q(DATA[x][4],D)) for x in nodes)\n    extra+=Q(\'3.714\')')
 s=s.replace('Q(".447")','Q(".44735")').replace("Q('.447')","Q('.44735')")
 s=s.replace("value=bound-A-S+(lam-1)*(E-S)+coeff*slope","if (lam-1)*G**2>2:return False\n        value=bound-A-S+coeff*slope")
 s=s.replace("TARGET=Q('.4527505')","TARGET=Q('.452751')")
 o.write('\n'+s[:s.index('def east(p)')])
 print("""from bloch31lim import p
p=joint(transfer(p))
for level in map(Q,['.452751','.4527515','.452752','.4527525','.452753','.4527535','.452754']):
 a=cover(p,level,42)
 print(float(level),a[:6],flush=True)
 if a[-1]:
  print('problem',list(map(float,a[-1])),float(cot(a[-1][0],a[-1][2])),flush=True)
  break
""",file=o)
