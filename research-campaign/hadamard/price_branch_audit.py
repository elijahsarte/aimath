"""OpenAI Codex. Direct check of one-star branching against subgraph enumeration."""
from price_factor_audit import audit,TemporaryDirectory,Path,subprocess,ctypes

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include <algorithm>
#include <cassert>
using namespace std;
constexpr int n=23;
#include "price_factor.hpp"
#include "price_branch.hpp"
extern "C" int test(unsigned*a,int*d){
    bool allow[n][n];
    int B[n*n],r[n]={},m=0;
    for(int i=0;i<n;i++){
        m+=d[i];
        for(int j=0;j<n;j++){
            allow[i][j]=(a[i]>>j)&1;
            B[i*n+j]=24*(i==j)-1;
        }
    }
    auto reject=[&](int*F,int*,int*u,int left,bool graph[n][n]){
        int count=0;
        for(int i=0;i<n;i++){
            int fixed=0;
            for(int j=0;j<n;j++)if(F[i*n+j]==3){
                assert(graph[i][j] && F[j*n+i]==3);
                fixed++;
            }
            assert(fixed+u[i]==d[i]);
            count+=u[i];
        }
        assert(count==2*left);
        return !support::possible(graph,u);
    };
    return !branching::excludes(B,r,d,m/2,allow,reject);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),
                        '-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_int)]
        audit(test)
