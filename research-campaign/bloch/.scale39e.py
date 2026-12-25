from fractions import Fraction as Q
s=open('inverse_contact_mix.py').read()
lines=open('.mix39e-4.log').readlines()
with open('inverse_contact_pairmean.py','w') as o:
 o.write(s[:s.index('U=Q(10)')].replace('Price both middle sample arcs in the same support','Interpolate the slope and price the antipodal derivative').replace('east as previous,','')+'from inverse_contact_mix import east as previous\n\n')
 print('U=Q(10)\nT=Q(4)\nDATA={',file=o)
 for i,a in [(3,89),(6,95),(9,101)]:
  theta,obj,*x=map(Q,lines[i].split())
  print(f'    Q({round(theta*10**6)},10**6): ({a},Q({int(obj*10000)+3},10000),',file=o)
  xx=list(map(round,x))
  for j in range(0,len(xx),8):print('        '+', '.join(map(str,xx[j:j+8]))+',',file=o)
  print('    ),',file=o)
 print('}',file=o)
 s=s[s.index('def support'):s.index('TARGET=Q')]
 s=s.replace('bound,l,m,n,*','bound,l,m,n,j,*').replace('[l,m,n,*','[l,m,n,j,*').replace('lam,mu,eta=Q(l,D),Q(m,D),Q(n,D)','lam,mu,eta,chi=Q(l,D),Q(m,D),Q(n,D),Q(j,D)').replace('abs(eta)<2','abs(eta)<4 and abs(chi)<2')
 s=s.replace('y-=(mu*','y-=(chi*k*a+mu*')
 s=s.replace('    values={}', '''    step=max(y-x for x,y in zip(nodes,nodes[1:]))
    ds=max(abs(Q(DATA[x][4]-DATA[y][4],D)) for x,y in zip(nodes,nodes[1:]))
    extra+=Q('3.714')*(ds*step/4+Q(4,10**6))+4*V*step**2/8
    values={}''').replace('        dist=max(abs(node-low),abs(node-high))+Q(1,10**6)\n','')
 s=s.replace('abs(eta)*Q(\'3.714\')*dist+', 'abs(chi)*max(0,K*G+slope)+')
 s=s.replace('U*max(lower(k,(0,0))for k in centers)', 'U*max(lower(k,(0,0))for k in centers if Q(".415")<=k[0]<=Q(".416"))')
 o.write('\n'+s)
