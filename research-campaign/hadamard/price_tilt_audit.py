"""OpenAI Codex. Check upper prices at all tilted coordinates against true edge losses."""
from price_plane import TemporaryDirectory, Path, subprocess, ctypes
from itertools import combinations

def verify(bound):
    count=0
    for n in range(2,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            edges=[(i,j) for k,(i,j) in enumerate(pairs) if mask>>k&1]
            d=[sum(i in e for e in edges) for i in range(n)]
            if max(d)>3:continue
            m=len(edges)
            q=[(mask*(i+7)+3*i*i)%4097-2048 for i in range(n)]
            v=[0]*n
            for i in range(n):
                for _,j in sorted((abs(q[i]-q[j]),j) for j in range(n) if i!=j and d[j])[:d[i]]:
                    v[i]+=q[i]-q[j]
                    v[j]+=q[j]-q[i]
            assert not sum(v)
            for t in (8,16,32,64):
                z=[a+(1 if b>=0 else -1)*(abs(b)//t) for a,b in zip(q,v)]
                loss=sum(sum(sorted((m*(z[i]-z[j]))**2 for j in range(n) if i!=j and d[j])[:d[i]]) for i in range(n))
                est=bound((ctypes.c_longlong*23)(*z),(ctypes.c_int*23)(*d),m)
                actual=2*sum((m*(z[i]-z[j]))**2 for i,j in edges)
                assert max(est,loss)<=actual
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory()as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('#include "pair_price.cpp"\nextern "C" I test(I*q,int*d,int m){return max(nested(q,d,m,-1,0),pair_price(q,d,m,-1,0));}\n')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-I',str(Path(__file__).resolve().parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        fn=ctypes.CDLL(str(dest)).test
        fn.argtypes=[ctypes.POINTER(ctypes.c_longlong),ctypes.POINTER(ctypes.c_int),ctypes.c_int]
        fn.restype=ctypes.c_longlong
        print('PASS',verify(fn))
