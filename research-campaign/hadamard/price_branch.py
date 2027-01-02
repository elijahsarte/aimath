"""OpenAI Codex. Reprice all branches of a low-width incident star."""
from price_domains import write_domains,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_branch(tmp):
    write_domains(tmp)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    old='return domain::excludes(B,r,d,m,allow)?26:0;'
    assert s.count(old)==s.count('#include "price_factor.hpp"')==1
    s=s.replace('#include "price_factor.hpp"','#include "price_factor.hpp"\n#include "price_branch.hpp"')
    src.write_text(s.replace(old,'''if(domain::excludes(B,r,d,m,allow))return 26;
            auto reject=[](int*F,int*c,int*u,int left,bool supportMask[n][n]){
                if(!support::possible(supportMask,u))return true;
                if(!left)return false;
                return deep(F,c,u) || domain::excludes(F,c,u,left,supportMask);
            };
            return branching::excludes(B,r,d,m,allow,reject)?27:0;'''))
    return src

def compile_branch(tmp):
    src=write_branch(tmp)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'branch.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_branch(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(27,))
        assert len(before)==2199
        print('extra',sorted(before-after))
