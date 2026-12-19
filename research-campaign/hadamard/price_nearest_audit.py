"""OpenAI Codex. Compare nearest-price propagation with exhaustive optima."""
from price_star_audit import Random,combinations,TemporaryDirectory,ctypes,Path,subprocess

def audit(test):
    rng=Random(2323)
    accepted=rejected=0
    for h in range(2,7):
        pairs=list(combinations(range(h),2))
        q=[rng.randrange(-100,101) for _ in range(h)]
        err=[rng.randrange(-100,101) for _ in range(h)]
        a=2+h
        best={}
        for mask in range(1,1<<len(pairs)):
            rows=[[]for _ in range(h)]
            for k,(i,j) in enumerate(pairs):
                if mask>>k&1:
                    rows[i].append(j)
                    rows[j].append(i)
            d=tuple(map(len,rows))
            if max(d)>3:continue
            m=sum(d)//2
            s=[a*m*sum(q[i]-q[j]for j in row)-err[i] for i,row in enumerate(rows)]
            field=[4*(2016//(24+4*k))*v for k,v in zip(d,s)]
            value=0
            for i,row in enumerate(rows):
                if not row:continue
                value+=(2016//(24+4*d[i]))*s[i]**2
                for j in row:
                    u=m*(q[i]-q[j])
                    value+=(2016*a-252*a*a)*u*u
                    value+=(field[i]-field[j]+2016*(4-a)*u)**2//(8*2016)
            best[d]=min(best.get(d,value),value)
        Q=(ctypes.c_longlong*23)(*q)
        E=(ctypes.c_longlong*23)(*err)
        for d,b in best.items():
            D=(ctypes.c_int*23)(*d)
            assert 0<b<2**63 and not test(D,Q,E,a,b)
            accepted+=1
            rejected+=test(D,Q,E,a,b-1)
    print('PASS',accepted,rejected)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
#include "price_diffuse.hpp"
#include "price_block.hpp"
#include "price_nearest.hpp"
extern "C" int test(int*d,I*q,I*err,int a,I budget){
    (void)star::excludes;
    int m=0;
    for(int i=0;i<n;i++)m+=d[i];
    m/=2;
    star::Search t;
    for(int i=0;i<n;i++)for(unsigned mask=0;mask<64;mask++){
        if(__builtin_popcount(mask)!=d[i] || ((mask>>i)&1))continue;
        I sum=-err[i];X cost=0;
        bool ok=true;
        for(unsigned u=mask;u;u&=u-1){
            int j=__builtin_ctz(u);
            if(!d[j])ok=false;
            I v=m*(q[i]-q[j]);sum+=a*v;
            cost+=(2016*a-252*a*a)*sq(v);
        }
        if(d[i])cost+=2016/(24+4*d[i])*sq(sum);
        if(ok)t.options[i].push_back({mask,cost});
    }
    return t.impossible(budget) || nearest::reject(t,d,m,q,err,a,budget);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_longlong),
                       ctypes.POINTER(ctypes.c_longlong),ctypes.c_int,ctypes.c_longlong]
        audit(test)
