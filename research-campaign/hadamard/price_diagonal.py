"""OpenAI Codex. Strengthen lower prices using active-inactive stars."""
from price_frontier import Path,TemporaryDirectory,ctypes,replay,subprocess

def write_diagonal(tmp,diffusion=False):
    parent=Path(__file__).resolve().parent
    def read(name):
        return (parent/name).read_text()
    old=read('price_lower.hpp')
    assert old.count('4096*a*a*sq(sum)')==1
    new=old.replace('namespace lower_star','namespace diagonal')
    new=new.replace('    I A[n][n],q[n];','    int weight[n]; correction(B,d,weight);\n    I A[n][n],q[n];')
    new=new.replace('4096*a*a*sq(sum)','weight[i]*a*a*sq(sum)')
    ex=read('price_exchange.hpp')
    assert ex.count('if(round==8)break;')==1
    ex=ex.replace('if(round==8)break;', '''if(star::excludes(A,r,d,m,z,score,solver.adj))return 17;
        if(round==8)break;''')
    s=read('price_shift.cpp')
    assert s.count('    return 0;')==s.count('#include "price_plane.hpp"')==1
    s=s.replace('#include "price_plane.hpp"','''#include "price_plane.hpp"
#include "price_tilt.hpp"
#include "price_frontier.hpp"
#include "price_star.hpp"
#include "price_lower.hpp"
#include "price_diagonal.hpp"
'''+new+'\n'+ex)
    s=s[:s.rindex('    return 0;')]+s[s.rindex('    return 0;'):].replace('    return 0;\n}\n','''    if(tilt(A,r,d,q,m))return 14;
    if(int code=exchange(A,r,d,m,q,score))return code;
    if(lower_star::excludes(B,r,d,m))return 18;
    return diagonal::excludes(B,r,d,m)?20:0;
}
''',1)
    s+='extern "C" int cut_check(I*q,int*d,int m,I score){return cut_excludes(q,d,m,score);}\n'
    if diffusion:
        branch=new.replace('namespace diagonal','namespace transport')
        branch=branch.replace('if(test.impossible(budget))','if(test.impossible(budget) || diffuse::improves(test,budget))')
        s=s.replace('#include "price_diagonal.hpp"','#include "price_diagonal.hpp"\n#include "price_diffuse.hpp"\n'+branch)
        s=s.replace('return diagonal::excludes(B,r,d,m)?20:0;', '''if(diagonal::excludes(B,r,d,m))return 20;
    return transport::excludes(B,r,d,m)?21:0;''')
    src=Path(tmp)/'test.cpp'
    src.write_text(s)
    return src

def build_diagonal(tmp,diffusion=False):
    src=write_diagonal(tmp,diffusion)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'diagonal.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=build_diagonal(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(20,))
        assert len(before)==2432
        print('extra',sorted(before-after))
