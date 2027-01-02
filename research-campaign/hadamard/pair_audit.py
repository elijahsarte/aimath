"""OpenAI Codex. Audit simple-edge dual bounds through six vertices."""
from itertools import combinations
from sorted30 import TemporaryDirectory,Path,subprocess,ctypes


def audit(bound):
    count=0
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            edges=[(u,v)for i,(u,v) in enumerate(pairs) if mask>>i&1]
            d=[sum(i in e for e in edges)for i in range(n)]
            if max(d)>3:continue
            m=len(edges)
            for q in ([i*i-3 for i in range(n)],[d[i]-i%2 for i in range(n)]):
                dot=sum(x*t for x,t in zip(q,d))
                for s in (1,-1):
                    exact=2*sum((m*(q[i]+s*q[j])-(dot if s==1 else 0))**2 for i,j in edges)
                    args=(ctypes.c_longlong*23)(*q),(ctypes.c_int*23)(*d),m,s,dot
                    assert bound(*args)<=exact
                    count+=1
    return count


if __name__=='__main__':
    with TemporaryDirectory()as t:
        src=Path(t)/'check.cpp'
        src.write_text('#include "pair_price.cpp"\nextern "C" I test(I*q,int*d,int m,int side,I dot){return pair_price(q,d,m,side,dot);}\n')
        dest=Path(t)/'test.so'
        subprocess.run(['g++','-O3','-I',str(Path(__file__).parent),'-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        f=ctypes.CDLL(str(dest)).test
        f.argtypes=[ctypes.POINTER(ctypes.c_longlong),ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_int,ctypes.c_longlong]
        f.restype=ctypes.c_longlong
        print(audit(f))
