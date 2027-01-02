s=open('.search33a.py').read().split("if __name__")[0]
s=s.replace("        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)", """        ph=cmath.exp(1j*pi*i/n)
        high=R;low=0
        for _ in range(24):
            m=(high+low)/2
            if abs((m*ph)**2-a*a)**2 <= (16/3)*(2-.25*(a*a+t*t*m*m))*(4+4/t**4):low=m
            else:high=m
        w=-a+(high+.002)*ph""")
exec(s)
if __name__=='__main__':
 for a in (.6,.9,1.2,1.4,1.6,1.8,2.):
    for delta in (.49,.45):
        print(a,delta,LP(a,4,.49,delta,n=34))
