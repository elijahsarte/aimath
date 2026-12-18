"""OpenAI Codex. Exhaustive support and subcubic degree comparisons."""
from price_frontier import Path,TemporaryDirectory,ctypes,subprocess
from itertools import combinations,product

def audit(test):
    yes=no=0
    for h in range(2,6):
        pairs=list(combinations(range(h),2))
        for mask in range(1<<len(pairs)):
            support=[e for k,e in enumerate(pairs)if mask>>k&1]
            rows=[0]*23
            for i,j in support:
                rows[i]|=1<<j
                rows[j]|=1<<i
            A=(ctypes.c_uint*23)(*rows)
            possible=set()
            for edges in range(1<<len(support)):
                d=[0]*h
                for k,(i,j) in enumerate(support):
                    if edges>>k&1:
                        d[i]+=1
                        d[j]+=1
                if max(d)<=3:possible.add(tuple(d))
            for d in product(*(range(min(3,m.bit_count())+1)for m in rows[:h])):
                if sum(d)%2:continue
                D=(ctypes.c_int*23)(*d)
                ok=test(A,D)
                assert tuple(D[:h])==d and ok==(d in possible)
                yes+=ok
                no+=not ok
    print('PASS',yes,no)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include <cassert>
using namespace std;
constexpr int n=23;
#include "price_factor.hpp"
extern "C" int test(unsigned*a,int*d){
    bool allow[n][n];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)allow[i][j]=(a[i]>>j)&1;
    return support::possible(allow,d);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_int)]
        audit(test)
