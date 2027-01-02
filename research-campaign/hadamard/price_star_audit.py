"""OpenAI Codex. Check star consistency against small exact subcubic completions."""
from itertools import combinations
from random import Random
from price_frontier import TemporaryDirectory,ctypes,Path,subprocess

def audit(test):
    rng=Random(24)
    accepted=rejected=0
    for h in range(2,7):
        pairs=list(combinations(range(h),2))
        z=[rng.randrange(-200,201) for _ in range(h)]+[0]*(23-h)
        v=(ctypes.c_longlong*23)(*z)
        best={}
        for mask in range(1,1<<len(pairs)):
            d=[0]*23
            e=[24*x-sum(z) for x in z]
            loss=0
            for j,(a,b) in enumerate(pairs):
                if not mask>>j&1:continue
                d[a]+=1
                d[b]+=1
                if max(d[a],d[b])>3:break
                e[a]+=4*z[b]
                e[b]+=4*z[a]
                loss+=4*(z[a]-z[b])**2
            else:
                k=tuple(d)
                m=sum(d)//2
                lam=24+4*max(d)
                price=m*(lam*loss+sum(x*x for x in e))
                best[k]=min(best.get(k,price),price)
        for d,c in best.items():
            lam=24+4*max(d)
            threshold=(c+lam-1)//lam
            w=(ctypes.c_int*23)(*d)
            assert not test(v,w,threshold)
            accepted+=1
            rejected+=test(v,w,threshold-1)
    print('PASS',accepted,rejected)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory()as tmp:
        src=Path(tmp)/'audit.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
extern "C" int direct(I*z,int*d,I score){
    I A[n][n];
    int r[n]={},m=0;
    for(int i=0;i<n;i++)m+=d[i];
    m/=2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        A[i][j]=m*((24+4*d[i])*(i==j)-1);
    // Force option generation instead of shortcutting on an empty witness.
    return star::excludes(A,r,d,m,z,score,nullptr);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O2','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).direct
        test.argtypes=[ctypes.POINTER(ctypes.c_longlong),ctypes.POINTER(ctypes.c_int),ctypes.c_longlong]
        test.restype=ctypes.c_int
        audit(test)
