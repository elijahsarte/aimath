"""OpenAI Codex. Independent oracle for edge conditioning with colored twins."""
from itertools import combinations
from price_frontier import Path,TemporaryDirectory,ctypes,subprocess

def audit(test):
    count=extra=0
    for h in range(2,7):
        pairs=list(combinations(range(h),2))
        cost=[(i%3-j%3)**2 for i,j in pairs]
        best={}
        for bits in range(1,1<<len(pairs)):
            d=[0]*23
            total=0
            for k,(i,j) in enumerate(pairs):
                if bits>>k&1:
                    d[i]+=1
                    d[j]+=1
                    total+=cost[k]
            if max(d)>3:continue
            key=tuple(d)
            best[key]=min(best.get(key,total),total)
        for key,budget in best.items():
            degrees=(ctypes.c_int*23)(*key)
            assert not test(degrees,budget)
            count+=1
            if budget>0:extra+=test(degrees,budget-1)
    print('PASS',count,extra)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include <algorithm>
#include <cassert>
using namespace std;
constexpr int n=23;
static int budget;
static int deep(int*B,int*r,int*d){
    int total=0;
    for(int i=0;i<n;i++){
        assert(d[i]>=0);
        for(int j=0;j<i;j++)if(B[n*i+j]==3)
            total+=(r[i]-r[j])*(r[i]-r[j]);
    }
    return total>budget;
}
#include "price_condition.hpp"
extern "C" int test(int*d,int bound){
    int B[n*n],r[n];
    budget=bound;
    for(int i=0;i<n;i++){
        r[i]=i%3;
        for(int j=0;j<n;j++)B[n*i+j]=24*(i==j)-1;
    }
    return condition::excludes(B,r,d);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.c_int]
        audit(test)
