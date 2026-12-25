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
 for a in [i/10 for i in range(21)]:
    for u in (.69,):
        print(a,u,LP(a,4,.485,.485,u=u,n=48),flush=True)
