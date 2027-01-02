s=open('.search33a.py').read().split("if __name__")[0]
s=s.replace("    for i in range(n+1):\n        w=-a+(R+.001)*cmath.exp(1j*pi*i/n)", """    R+=.001
    h=min(R,sqrt(8*(1+t**-2)/3-a*a)+.002)
    edge=sqrt(R**2-h**2)
    ang=asin(h/R)
    sites=[-a+sig*R*cmath.exp(1j*ang*i/n) for sig in (1,-1) for i in range(n+1)]
    if edge>0:sites.extend(-a+1j*h+edge*i/n for i in range(-n,n+1))
    for w in sites:""")
exec(s)
if __name__=='__main__':
 for a in (1.4,1.5,1.6,1.7,1.8,1.9,2):
    for u in (.73,.69,.66):
        print(a,u,LP(a,4,.487,.487,u=u,n=28),flush=True)
