"""OpenAI Codex. Reparameterized local prices vs exhaustive subcubic search."""
from itertools import combinations
from random import Random
from price_frontier import Path,TemporaryDirectory,subprocess,ctypes

def audit(test):
    rng=Random(314)
    count=early=extra=0
    for h in range(2,7):
        pairs=list(combinations(range(h),2))
        size=h*(1<<h)
        cost=[rng.randint(10,500)for _ in range(size)]
        best={}
        for bits in range(1,1<<len(pairs)):
            adj=[0]*h
            for k,(i,j) in enumerate(pairs):
                if bits>>k&1:
                    adj[i]|=1<<j
                    adj[j]|=1<<i
            key=tuple(m.bit_count()for m in adj)
            if max(key)>3:continue
            value=sum(cost[(i<<h)+m]for i,m in enumerate(adj))
            best[key]=min(value,best.get(key,value))
        costs=(ctypes.c_int*size)(*cost)
        for key,target in best.items():
            d=(ctypes.c_int*h)(*key)
            assert test(h,d,costs,target)==0
            count+=1
            code=test(h,d,costs,target-1)
            early+=code==1
            extra+=code==2
    print('PASS',count,early,extra)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
#include "price_diffuse.hpp"
extern "C" int test(int h,int*d,int*cost,I budget){
    star::Search s;
    for(int i=0;i<h;i++)for(unsigned mask=0;mask<(1u<<h);mask++){
        if((mask>>i)&1 || __builtin_popcount(mask)!=d[i])continue;
        s.options[i].push_back({mask,cost[(i<<h)+mask]});
    }
    for(int i=h;i<n;i++)s.options[i].push_back({0,0});
    if(s.impossible(budget))return 1;
    return diffuse::improves(s,budget)?2:0;
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-Wno-unused-function','-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_int),
                       ctypes.POINTER(ctypes.c_int),ctypes.c_longlong]
        audit(test)
