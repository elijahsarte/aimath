"""OpenAI Codex. Check common-star propagation at simultaneous exact budgets."""
from price_frontier import Path,TemporaryDirectory,ctypes,subprocess
from itertools import combinations
from random import Random

def audit(test):
    rng=Random(3014)
    vec=ctypes.c_longlong*23
    feasible=rejected=0
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        z=[rng.randint(-100,100)for _ in range(n)]+[0]*(23-n)
        q=[rng.randint(-100,100)for _ in range(n)]+[0]*(23-n)
        Z,Q=vec(*z),vec(*q)
        for mask in range(1,1<<len(pairs)):
            if n==6 and mask%17:continue
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            d=[sum(i in e for e in edges)for i in range(23)]
            if max(d)>3:continue
            m=len(edges)
            e=[m*(24*x-sum(z))for x in z]
            dot=sum(x*y for x,y in zip(q,d))
            contrast=loss=0
            row=[0]*23
            for i,j in edges:
                e[i]+=4*m*z[j]
                e[j]+=4*m*z[i]
                contrast+=4*(m*(z[i]-z[j]))**2
                v=m*(q[i]+q[j])-dot
                loss+=v*v
                row[i]+=v
                row[j]+=v
            upper=40*contrast+sum(x*x for x in e)
            top=(upper+40*m-1)//(40*m)
            bottom=max((3069*(8*a*b-4*a*a)*loss-4096*a*a*sum(x*x for x in row)+3069*b*b-1)
                       //(3069*b*b) for a,b in ((1,3),(1,2)))
            D=(ctypes.c_int*23)(*d)
            assert not test(D,Z,Q,top,bottom)
            feasible+=1
            rejected+=test(D,Z,Q,top-1,bottom)
    print('PASS',feasible,rejected)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'audit.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
#include "price_joint.hpp"
extern "C" int check(int*d,I*z,I*q,I top,I bottom){
    int r[n]={},m=0;
    I U[n][n],dot=0;
    for(int i=0;i<n;i++){m+=d[i];dot+=d[i]*q[i];}
    m/=2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        U[i][j]=m*((24+4*d[i])*(i==j)-1);
    return joint::excludes(U,r,d,m,z,top,q,dot,bottom);
}
''')
        dest=Path(tmp)/'check.so'
        subprocess.run(['g++','-O2','-Wall','-Wextra','-Werror','-std=c++17',
                        '-Wno-unused-function','-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).check
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]+[ctypes.POINTER(ctypes.c_longlong)]*2+[ctypes.c_longlong]*2
        audit(test)
