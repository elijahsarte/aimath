"""OpenAI Codex. Exhaustive small supports with singular and regular targets."""
from price_factor_audit import audit,TemporaryDirectory,Path,subprocess,ctypes

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include <algorithm>
#include <cassert>
#include <cmath>
using namespace std;
constexpr int n=23;
#include "price_factor.hpp"
#include "price_branch.hpp"
#include "price_recursive.hpp"
extern "C" int test(unsigned*a,int*d){
    bool allow[n][n];
    int B[n*n],r[n]={},m=0;
    auto noTest=[](int*,int*,int*,int,bool[n][n]){return false;};
    for(int i=0;i<n;i++){
        m+=d[i];
        for(int j=0;j<n;j++){
            allow[i][j]=(a[i]>>j)&1;
            B[i*n+j]=i==j?23:((i<5 && j<5)?-1:0);
        }
    }
    int credit=10000;
    assert(recursive_price::excludes(B,r,d,m/2,allow,credit,noTest));
    assert(credit>0);
    for(int i=0;i<5;i++)B[i*n+i]=4-4*d[i];
    credit=10000;
    bool rejected=recursive_price::excludes(B,r,d,m/2,allow,credit,noTest);
    assert(credit>0);
    return !rejected;
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_int)]
        audit(test)
