"""OpenAI Codex. Complete-star descent with exact nonsingularity leaves."""
from price_branch import write_branch,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_recursive(tmp,credit):
    assert type(credit)==int and 0<credit<=1000000
    src=write_branch(tmp)
    s=src.read_text()
    intro='#include "price_branch.hpp"'
    old='return branching::excludes(B,r,d,m,allow,reject)?27:0;'
    assert s.count(old)==s.count(intro)==1
    s=s.replace(intro,intro+'\n#include "price_recursive.hpp"')
    s=s.replace(old,'''if(branching::excludes(B,r,d,m,allow,reject))return 27;
            int credit='''+str(credit)+''';
            auto price=[](int*F,int*c,int*u,int left,bool supportMask[n][n]){
                return deep(F,c,u) || domain::excludes(F,c,u,left,supportMask);
            };
            return recursive_price::excludes(B,r,d,m,allow,credit,price)?28:0;''')
    src.write_text(s)
    return src

def compile_recursive(tmp,credit):
    src=write_recursive(tmp,credit)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'recursive.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_recursive(tmp,96).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(28,))
        assert len(before)==2167
        print('extra',sorted(before-after))
