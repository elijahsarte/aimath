"""OpenAI Codex. Condition all reciprocal prices on a whole star."""
from price_diagonal import write_diagonal,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_block(tmp):
    write_diagonal(tmp,True)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    start=s.index('namespace transport')
    stop=s.index('#include "price_diagonal.hpp"',start) if '#include "price_diagonal.hpp"' in s[start:] else s.index('namespace diagonal',start)
    part=s[start:stop].replace('namespace transport','namespace simultaneous')
    assert part.count('diffuse::improves(test,budget)')==1
    part=part.replace('diffuse::improves(test,budget)','diffuse::improves(test,budget) || block::excludes(test,budget)')
    s=s[:start]+'#include "price_block.hpp"\n'+part+s[start:]
    old='return transport::excludes(B,r,d,m)?21:0;'
    assert s.count(old)==1
    src.write_text(s.replace(old,'''if(transport::excludes(B,r,d,m))return 21;
    return simultaneous::excludes(B,r,d,m)?22:0;'''))
    return src

def compile_block(tmp):
    src=write_block(tmp)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'block.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_block(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(22,))
        assert len(before)==2335
        print('extra',sorted(before-after))
