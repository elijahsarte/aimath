"""OpenAI Codex. Compare the upper dual at all active endpoints."""
from price_branch import write_branch,Path,TemporaryDirectory,ctypes,replay,subprocess

def compile_resolvent(tmp):
    src=write_branch(tmp)
    s=src.read_text()
    intro='#include "price_branch.hpp"'
    last='return branching::excludes(B,r,d,m,allow,reject)?27:0;'
    assert s.count(intro)==s.count(last)==1
    s=s.replace(intro,intro+'\n#include "price_resolvent.hpp"')
    src.write_text(s.replace(last,'''if(branching::excludes(B,r,d,m,allow,reject))return 27;
            return resolvent::excludes(B,r,d,m,allow)?30:0;'''))
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'resolvent.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_resolvent(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(30,))
        assert len(before)==2167
        print('extra',sorted(before-after))
