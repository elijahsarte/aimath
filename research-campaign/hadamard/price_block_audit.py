"""OpenAI Codex. Exact minima check for block transfers after pair diffusion."""
from price_diffuse_audit import Path,TemporaryDirectory,ctypes,subprocess,audit

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
#include "price_diffuse.hpp"
#include "price_block.hpp"
extern "C" int test(int h,int*d,int*cost,I budget){
    star::Search s;
    for(int i=0;i<h;i++)for(unsigned mask=0;mask<(1u<<h);mask++){
        if((mask>>i)&1 || __builtin_popcount(mask)!=d[i])continue;
        s.options[i].push_back({mask,cost[(i<<h)+mask]});
    }
    for(int i=h;i<n;i++)s.options[i].push_back({0,0});
    if(s.impossible(budget) || diffuse::improves(s,budget))return 1;
    return block::excludes(s,budget)?2:0;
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
