"""OpenAI Codex. Cross-check monotone scaling coefficients on fixed assignments."""
from price_shift import TemporaryDirectory,Path,ctypes,subprocess,inputs,json,contents,options,candidates
from fractions import Fraction as Q
from math import ceil
from itertools import islice

def exact(F,d):
    v=[abs(len(row)+x-3)for row,x in zip(F,d)]
    ell=[sum(d[j]>0 for j in row)for row in F]
    scale=2**20
    t=[Q(1)]*23
    improvements=0
    def used(j):
        return 4*sum(t[k]for k in F[j]if not d[k])+Q(16,263)*v[j]*sum(x*y for x,y in zip(t,v))
    for _ in range(8):
        t=[max(1,ceil(scale*used(j)/24))/Q(scale) if not x and not ell[j]
           else Q(1) for j,x in enumerate(d)]
    D=[24*x-used(j) for j,x in enumerate(t)]
    assert all(y>=0 for y in D)
    new=[]
    for i,x in enumerate(d):
        if not x:
            new.append(4096)
            continue
        z=24-4*x-sum(ceil(16*ell[j]*scale/D[j])/Q(scale) for j in F[i])
        old=24-4*x-sum(Q(8*ell[j],11-2*(len(F[j])-ell[j]))for j in F[i])
        assert z>=old>=12
        improvements+=ceil(49152/z)<ceil(49152/old)
        new.append(ceil(49152/z))
    return new,improvements

def run(test,index):
    r,K,b,vs=list(inputs(30))[index]
    labels=tuple(i for i,(count,*_)in enumerate(K)for _ in range(count))
    vec=ctypes.c_int*23
    count=improvements=0
    for idx,L,rows in json.loads(contents(30)):
        if idx!=index or not tuple(options(r,K,vs,L,30)):continue
        for row in rows:
            for f,d,_ in islice(candidates(labels,row),1):
                B=(ctypes.c_int*529)(*(24*(i==j)-1+4*(j in f[i]) for i in range(23)for j in range(23)))
                w=vec()
                test(B,vec(*d),w)
                expected,hits=exact(f,d)
                assert list(w)==expected
                improvements+=hits
                count+=1
                if count==100:return count,improvements
    raise AssertionError

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include <algorithm>
#include <cmath>
#include <cassert>
using namespace std;
constexpr int n=23;
#include "price_jacobi.hpp"
extern "C" void test(int*B,int*d,int*weight){jacobi(B,d,weight);}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=None
        print('PASS',run(test,9),run(test,14))
