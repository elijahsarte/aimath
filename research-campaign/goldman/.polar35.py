s=open('.search33a.py').read().split("if __name__")[0]
s=s.replace("        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)", """        ph=cmath.exp(1j*pi*i/n)
        high=R;low=0
        for _ in range(28):
            m=(high+low)/2
            if abs((m*ph)**2-a*a)**2 <= (16/3)*(sqrt(4-a*a)+sqrt(4-(t*m)**2)/t**2)**2:low=m
            else:high=m
        w=-a+(high+.003)*ph""")
exec(s)
if __name__=='__main__':
 for a in (1.2,1.4,1.5,1.6,1.7,1.8,1.9,2):
    for u in (.69,.73):
        print(a,u,LP(a,4,.49,.49,u=u,n=48),flush=True)
