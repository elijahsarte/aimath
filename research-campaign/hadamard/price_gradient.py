"""OpenAI Codex. Joint gradient penalties over coupled neighbor fields."""
from price_nearest import (nearest,write_branch,Path,TemporaryDirectory,ctypes,
                           replay,subprocess)

def compile_gradient(tmp):
    src=write_branch(tmp)
    s=src.read_text()
    intro='#include "price_branch.hpp"'
    last='return branching::excludes(B,r,d,m,allow,reject)?27:0;'
    assert s.count(intro)==s.count(last)==1
    scored=nearest()
    assert scored.count('nearest::reject')==1
    linked=scored.replace('namespace scored','namespace linked').replace(
                          'nearest::reject','gradient::reject')
    s=s.replace(intro,intro+'\n#include "price_nearest.hpp"\n#include "price_gradient.hpp"\n'+scored+linked)
    src.write_text(s.replace(last,'''if(branching::excludes(B,r,d,m,allow,reject))return 27;
            if(scored::excludes(B,r,d,m,allow))return 31;
            return linked::excludes(B,r,d,m,allow)?32:0;'''))
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'gradient.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_gradient(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(31,32))
        assert len(before)==2167
        print('extra',sorted(before-after))
