"""OpenAI Codex. Transfer an edge to the conditioned part of the Gram matrix."""
from price_vector import write_vector,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_condition(tmp):
    write_vector(tmp)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    old='extern "C" int amplify('
    assert s.count(old)==1
    s=s.replace(old,'static int prior(')
    src.write_text(s+'''
#include "price_condition.hpp"
extern "C" int amplify(int*B,int*r,int*d){
    if(int code=prior(B,r,d))return code;
    return condition::excludes(B,r,d)?24:0;
}
''')
    return src

def compile_condition(tmp):
    src=write_condition(tmp)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'condition.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_condition(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(24,))
        assert len(before)==2322
        print('extra',sorted(before-after))
