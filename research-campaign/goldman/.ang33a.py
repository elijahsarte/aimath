s=open('.search33a.py').read().split("if __name__")[0]
s=s.replace("        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)", """        ph=cmath.exp(1j*pi*i/n)
        high=R;low=0
        for _ in range(24):
            m=(high+low)/2
            if abs((m*ph)**2-a*a)**2 <= (64/3)*(1+t**-2)*(1+t**-2-.25*(a*a+m*m)):low=m
            else:high=m
        w=-a+(high+.002)*ph""")
exec(s)
if __name__=='__main__':
 for a in [i/10 for i in range(21)]:
    for delta in (.485,):
        print(a,delta,LP(a,4,.485,delta,n=80))
