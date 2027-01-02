from math import *
def radius(t,m):
    z=1/t
    lo,hi=z,z+2
    for _ in range(40):
        r=(lo+hi)/2
        e = r*r-z*z+m*(r**3-z**3)-sqrt((2+3*m*r)**2+9*m*m/2)
        if (r-z)**2+max(e,0)**2/(2+3*m*m)>-log(1-t*t):
            hi=r
        else: lo=r
    return hi
for i in range(75,100):
    t=i/100
    print(t,min((radius(t,k/100),k/100) for k in range(100)))
