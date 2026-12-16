"""Exploratory sign overlaps of finitely many horizontal strips."""
from strip_line import exp,pi,n,C,sqrt,step,ctr
def move(T,i):
 z,s,o,b,a,d=T
 return (*step(T[:3],i),b+(-1)**o*n**(s+(-1)**o*i),a*n**(2*i*(-1)**o),d)
def center(path):
 z=0j
 for j in reversed(path):
    m=n**j
    z=(C*m*z.conjugate()-1)/(z.conjugate()-C*m.conjugate())
 return z
D={}
def label(path0,r):
 for path,sg in [(tuple(map(int,path0)),1),(tuple((-int(i))%3 for i in path0),-1)]:
    V=(0,0,0,0,1,0)
    for i in path:
        V=move(V,i)
    for side in range(2):
        U=V;P=path
        for x in range(13):
            for j in range(3):
                z=center(P)*n**j
                b=U[3]*n**j
                if abs(b)<8:
                    L=D.setdefault((round(z.real,9),round(z.imag,9)),[0]*3+[b])
                    L[j]=sg*r
            i=ctr(U[:3])[side];U=move(U,i);P=P+(i,)
for r,p in enumerate(('12','202','0101','021','1020','1201','2120'),1):
 label(p,r)
from collections import Counter
print(Counter(tuple(sorted(abs(j) for j in A[:3])) for A in D.values() if all(A[:3])))
for A in D.values():
 if all(A[:3]) and A[0]>0: print(A)
