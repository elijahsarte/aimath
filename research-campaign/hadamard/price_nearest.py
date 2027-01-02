"""OpenAI Codex. Stationarity residual on active incidence domains."""
from price_branch import write_branch,Path,TemporaryDirectory,ctypes,replay,subprocess

def nearest():
    s=Path(__file__).with_name('price_resolvent.hpp').read_text()
    old='if(test.impossible(budget) || diffuse::improves(test,budget) ||'
    assert s.count(old)==1
    return s.replace('namespace resolvent','namespace scored').replace(old,
        '''if(test.impossible(budget) || nearest::reject(test,d,m,q,err,a,budget) ||''').replace(
        ' ||\n                block::excludes(test,budget))return true;',')return true;')

def compile_nearest(tmp):
    src=write_branch(tmp)
    s=src.read_text()
    intro='#include "price_branch.hpp"'
    last='return branching::excludes(B,r,d,m,allow,reject)?27:0;'
    assert s.count(intro)==s.count(last)==1
    s=s.replace(intro,intro+'\n#include "price_resolvent.hpp"\n#include "price_nearest.hpp"\n'+nearest())
    src.write_text(s.replace(last,'''if(branching::excludes(B,r,d,m,allow,reject))return 27;
            if(resolvent::excludes(B,r,d,m,allow))return 30;
            return scored::excludes(B,r,d,m,allow)?31:0;'''))
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'nearest.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_nearest(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(30,31))
        assert len(before)==2167
        print('extra',sorted(before-after))
