"""OpenAI Codex. Positive remainder of the centered lower star inequality."""
from price_branch import write_branch,Path,TemporaryDirectory,ctypes,replay,subprocess

def compile_signless(tmp):
    src=write_branch(tmp)
    s=src.read_text()
    start=s.index('namespace domain')
    stop=s.index('#include "price_factor.hpp"',start)
    extra=s[start:stop].replace('namespace domain','namespace retained')
    old='diffuse::improves(test,budget) || block::excludes(test,budget)'
    assert extra.count(old)==extra.count('correction(B,d,weight)')==1
    extra=extra.replace(old,'signless::reject(test,d,m,q,dot,a,b,weight,budget)')
    extra=extra.replace('correction(B,d,weight)','jacobi(B,d,weight)')
    extra=extra.replace('256*error','128*error')
    intro='#include "price_branch.hpp"'
    last='return branching::excludes(B,r,d,m,allow,reject)?27:0;'
    assert s.count(intro)==s.count(last)==1
    s=s.replace(intro,intro+'\n#include "price_jacobi.hpp"\n#include "price_signless.hpp"\n'+extra)
    src.write_text(s.replace(last,'''if(branching::excludes(B,r,d,m,allow,reject))return 27;
            return retained::excludes(B,r,d,m,allow)?33:0;'''))
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'signless.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_signless(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(33,))
        assert len(before)==2167
        print('extra',sorted(before-after))
