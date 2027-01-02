"""OpenAI Codex. Intersect the upper and lower neighbor-set domains."""
from price_lower import Path,TemporaryDirectory,ctypes,replay,subprocess,compile_lower

def compile_joint(tmp):
    compile_lower(tmp)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    lower=(parent/'price_lower.hpp').read_text()
    assert lower.count('    return false;')==1
    lower=lower.replace('static bool excludes(int* B,int*r,int*d,int m)',
                        'static int screen_joint(int* B,int*r,int*d,int m,I U[n][n],I*z,X top)')
    lower=lower.replace('return true;','return 18;').replace('    return false;',
        '    return joint::excludes(U,r,d,m,z,top,q,dot,256*error-m*score)?19:0;')
    s=s.replace('#include "price_lower.hpp"','#include "price_joint.hpp"\n'+lower)
    assert s.count('lower_star::excludes(B,r,d,m)?18:0')==1
    src.write_text(s.replace('lower_star::excludes(B,r,d,m)?18:0',
                             'lower_star::screen_joint(B,r,d,m,A,q,score)'))
    dest=Path(tmp)/'joint.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_joint(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(19,))
        assert len(before)==2432
        print('extra',sorted(before-after))
