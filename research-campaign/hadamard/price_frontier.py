"""OpenAI Codex. Compare upper trial price to an exact degree-realization minimum."""
from price_shift import TemporaryDirectory,Path,subprocess,ctypes,replay

def build(tmp,exchange=False):
    old=Path(__file__).resolve().with_name('price_shift.cpp')
    src=Path(tmp)/'test.cpp'
    s=old.read_text()
    assert s.count('#include "price_plane.hpp"')==s.count('    return 0;')==1
    text=(s.replace('#include "price_plane.hpp"','#include "price_plane.hpp"\n#include "price_tilt.hpp"\n#include "price_frontier.hpp"')
                    .replace('    return 0;','    if(tilt(A,r,d,q,m))return 14;\n    if(cut_excludes(q,d,m,score))return 15;\n    return 0;')+
                    '\nextern "C" int direct(I*q,int*d,I budget){return frontier::Solver().possible(q,d,budget);}\n')
    if exchange:
        text=text.replace('#include "price_frontier.hpp"','#include "price_frontier.hpp"\n#include "price_exchange.hpp"')
        text=text.replace('if(cut_excludes(q,d,m,score))return 15;\n    return 0;', 'return exchange(A,r,d,m,q,score);')
        text+='extern "C" int negative(I*q,int*d,int m,I score){return cut_excludes(q,d,m,score);}'
    src.write_text(text)
    dest=Path(tmp)/'screen.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(old.parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

def main():
    assert __debug__
    with TemporaryDirectory()as t:
        test=build(t).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(15,))
        assert len(before)==2479
        from price_exchange_cross import frontier as expected
        assert before-after==expected
        print('frontier exclusions',sorted(before-after))

if __name__=='__main__':main()
