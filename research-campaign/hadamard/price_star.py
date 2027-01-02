"""OpenAI Codex. Reprice adaptive trials using local residual norms."""
from price_frontier import build,Path,TemporaryDirectory,ctypes,replay,subprocess

def compile_star(tmp):
    build(tmp,True)
    src=Path(tmp)/'test.cpp'
    parent=Path(__file__).resolve().parent
    exchange=(parent/'price_exchange.hpp').read_text()
    assert exchange.count('if(round==8)break;')==1
    exchange=exchange.replace('if(round==8)break;', '''if(star::excludes(A,r,d,m,z,score,solver.adj))return 17;
        if(round==8)break;''')
    src.write_text(src.read_text().replace('#include "price_exchange.hpp"',
                                            '#include "price_star.hpp"\n'+exchange))
    dest=Path(tmp)/'star.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

def main():
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_star(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        # An earlier star rejection may preempt a later adaptive rejection.
        from price_exchange_cross import exchange
        before,after=replay(test,14,(15,16,17))
        assert len(before)==2479 and not after&exchange
        print('extra',sorted(before-after-exchange))

if __name__=='__main__':main()
