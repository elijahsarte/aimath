"""OpenAI Codex. Vary each coordinate of the lower dual tangent separately."""
from price_block import write_block,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_vector(tmp):
    write_block(tmp)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    start=s.index('namespace simultaneous')
    stop=s.index('namespace transport',start)
    part=s[start:stop]
    assert part.count('return false;')==part.count('static bool excludes(')==1
    part=part.replace('static bool excludes(','static int excludes(')
    part=part.replace('return true;','return 22;').replace('return false;',
        'return vector_price::excludes(d,m,q,dot,weight,256*error-m*score)?23:0;')
    s=s[:start]+'#include "price_vector.hpp"\n'+part+s[stop:]
    old='return simultaneous::excludes(B,r,d,m)?22:0;'
    assert s.count(old)==1
    src.write_text(s.replace(old,'return simultaneous::excludes(B,r,d,m);'))
    return src

def compile_vector(tmp):
    src=write_vector(tmp)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'vector.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_vector(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(23,))
        assert len(before)==2323
        print('extra',sorted(before-after))
