"""OpenAI Codex. Price lower Gram residual incidence with a dual star test."""
from price_frontier import Path,TemporaryDirectory,ctypes,replay,subprocess

def compile_lower(tmp):
    parent=Path(__file__).resolve().parent
    from price_frontier import build
    build(tmp,True)
    src=Path(tmp)/'test.cpp'
    exchange=(parent/'price_exchange.hpp').read_text()
    assert exchange.count('if(round==8)break;')==1
    exchange=exchange.replace('if(round==8)break;', '''if(star::excludes(A,r,d,m,z,score,solver.adj))return 17;
        if(round==8)break;''')
    text=src.read_text()
    assert text.count('return exchange(A,r,d,m,q,score);')==1
    text=text.replace('#include "price_exchange.hpp"',
                      '#include "price_star.hpp"\n#include "price_lower.hpp"\n'+exchange)
    src.write_text(text.replace('return exchange(A,r,d,m,q,score);',
                    '''if(int code=exchange(A,r,d,m,q,score))return code;
    return lower_star::excludes(B,r,d,m)?18:0;'''))
    dest=Path(tmp)/'lower.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_lower(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(18,))
        assert len(before)==2454
        print('extra',sorted(before-after))
