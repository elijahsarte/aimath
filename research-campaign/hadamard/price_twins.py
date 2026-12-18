"""OpenAI Codex. Apply the star recursion after quotient by twin colors."""
from price_recursive import write_recursive,Path,TemporaryDirectory,ctypes,replay,subprocess

def header():
    s=Path(__file__).with_name('price_recursive.hpp').read_text()
    assert s.count('branching::excludes')==1
    return '#include "price_twins.hpp"\n'+s.replace('namespace recursive_price','namespace orbit_price').replace('branching::excludes','twins::excludes')

def compile_twins(tmp,credit):
    src=write_recursive(tmp,96)
    s=src.read_text()
    intro='#include "price_recursive.hpp"'
    last='return recursive_price::excludes(B,r,d,m,allow,credit,price)?28:0;'
    assert s.count(intro)==s.count(last)==1 and type(credit)==int and 0<credit<=1000000
    s=s.replace(intro,intro+'\n'+header())
    src.write_text(s.replace(last,'''if(recursive_price::excludes(B,r,d,m,allow,credit,price))return 28;
            credit='''+str(credit)+''';
            return orbit_price::excludes(B,r,d,m,allow,credit,price)?29:0;'''))
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'twins.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_twins(tmp,192).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(29,))
        print('extra',sorted(before-after))
