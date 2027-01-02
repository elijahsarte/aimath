"""OpenAI Codex. Retain conditioned forbidden edges in every local option."""
from price_condition import write_condition,Path,TemporaryDirectory,ctypes,replay,subprocess

def write_domains(tmp):
    write_condition(tmp)
    parent=Path(__file__).resolve().parent
    src=Path(tmp)/'test.cpp'
    s=src.read_text()
    start=s.index('namespace simultaneous')
    stop=s.index('namespace transport',start)
    domain=s[start:stop].replace('namespace simultaneous','namespace domain')
    assert domain.count('static int excludes(int* B,int*r,int*d,int m)')==1
    domain=domain.replace('static int excludes(int* B,int*r,int*d,int m)',
                          'static bool excludes(int* B,int*r,int*d,int m,bool allow[n][n])')
    domain=domain.replace('return 22;','return true;')
    last='return vector_price::excludes(d,m,q,dot,weight,256*error-m*score)?23:0;'
    assert domain.count(last)==domain.count('auto add=[&](unsigned mask){')==1
    domain=domain.replace(last,'return false;').replace('auto add=[&](unsigned mask){','''auto add=[&](unsigned mask){
                for(unsigned t=mask;t;t&=t-1)if(!allow[i][__builtin_ctz(t)])return;''')
    check=(parent/'price_condition.hpp').read_text()
    assert check.count('if(force<0)return false;')==1
    check=check.replace('static bool excludes','static int excludes').replace('return true;','return 24;')
    check=check.replace('if(force<0)return false;', '''if(force<0){
            if(!support::possible(allow,d))return 25;
            return domain::excludes(B,r,d,m,allow)?26:0;
        }''')
    assert s.count('#include "price_condition.hpp"')==s.count('condition::excludes(B,r,d)?24:0')==1
    src.write_text(s.replace('#include "price_condition.hpp"',domain+'#include "price_factor.hpp"\n'+check)
                   .replace('condition::excludes(B,r,d)?24:0','condition::excludes(B,r,d)'))
    return src

def compile_domains(tmp):
    src=write_domains(tmp)
    parent=Path(__file__).resolve().parent
    dest=Path(tmp)/'domains.so'
    subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                    '-DPRICE_PLANE','-I',str(parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
    return ctypes.CDLL(str(dest))

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_domains(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(25,26))
        assert len(before)==2216
        print('extra',sorted(before-after))
