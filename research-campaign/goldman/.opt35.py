exec(open('.polar35.py').read().split('exec(s)')[0])
exec(s.replace('range(35)','range(48)'))
s=open('.opt33.py').read().split('if __name__==')[0]
s=s[s.index('def bound'):]
s=s.replace('curve.append((t, max(cost(-a+R*cmath.exp(1j*pi*i/n)) for i in range(n+1))))','''C=[]
        for i in range(n+1):
            ph=cmath.exp(1j*pi*i/n)
            high=R-.001;low=0
            for _ in range(28):
                m=(high+low)/2
                if abs((m*ph)**2-a*a)**2 <= (16/3)*(sqrt(4-a*a)+sqrt(max(4-(t*m)**2,0))/t**2)**2:low=m
                else:high=m
            C.append(cost(-a+(high+.003)*ph))
        curve.append((t,max(C)))''')
exec(s)
if __name__=='__main__':
 for a in (1.6,1.7,1.8):
    optimize(a,4,.49,.49,u=.69,n=36,it=5)
