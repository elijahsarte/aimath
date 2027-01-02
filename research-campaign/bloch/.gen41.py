from fractions import Fraction as Q
s=open('inverse_contact_pairmean.py').read()
lines=open('.mix39m.log').readlines()
with open('.near41.py','w') as o:
 o.write(s[:s.index('U=Q(5)')])
 print('U=Q(5)\nT=Q(7)\nDATA={',file=o)
 for i in range(3,11):
  theta,obj,*x=map(Q,lines[i].split())
  a=89+2*(i-3)
  print(f'    Q({round(theta*10**6)},10**6): ({a},Q({int(obj*10000)+50},10000),',file=o)
  xx=list(map(round,x))
  for j in range(0,len(xx),8):print('        '+', '.join(map(str,xx[j:j+8]))+',',file=o)
  print('    ),',file=o)
 print('}',file=o)
 s=s[s.index('def support'):]
 s=s.replace('len(data)==152 and 1<lam<300 and 0<mu<16 and abs(eta)<4 and abs(chi)<3','len(data)==168 and 1<lam<3500 and 0<mu<300 and abs(eta)<25 and abs(chi)<25')
 s=s.replace('tail=39','tail=43').replace('Q(4,10**6))+4*V','Q(25,10**6))+25*V')
 s=s.replace("TARGET=Q('.4527495')","TARGET=Q('.45275')")
 o.write('\n'+s[:s.index('def east(p)')])
 print("""from bloch31lim import p
for t in DATA:support(t)
p=joint(transfer(p))
for level in map(Q,['.45275','.4527505','.452751']):
 a=cover(p,level,42)
 print(float(level),a,flush=True)
 if a[-1]:print('problem',list(map(float,a[-1])),float(cot(a[-1][0],a[-1][2])),flush=True)
""",file=o)
