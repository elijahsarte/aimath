"""OpenAI Codex. Exhaust signless prices and compare to rational inverse."""
from price_resolvent_audit import solve,Q
from price_star_audit import Random,combinations,TemporaryDirectory,ctypes,Path,subprocess

def audit(test):
    rng=Random(24024)
    accepted=rejected=certificate=0
    for h in range(2,7):
        pairs=list(combinations(range(h),2))
        q=[rng.randrange(-30,31) for _ in range(h)]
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
            dot=sum(x*y for x,y in zip(q,d))
            delta=[[m*(q[i]+q[j])-dot for j in row]for i,row in enumerate(rows)]
            sums=list(map(sum,delta))
            assert sum(sums)==0
            if h<=5:
                Tq=[(24-4*k)*x-sum(q)+Q(4*k*dot,m)for k,x in zip(d,q)]
                R=[[24*(i==j)-1+4*(j in rows[i])for j in range(h)]for i in range(h)]
                y=solve(R,Tq)
                budget=sum(x*(u-v)for x,u,v in zip(Tq,q,y))*m*m
            weights=[4096]*h
            for a,b in [(1,3),(2,5),(1,2),(3,5)]:
                value=0
                for i,row in enumerate(rows):
                    value+=3069*(4*a*b-2*a*a)*sum(x*x for x in delta[i])
                    value-=a*a*weights[i]*sums[i]**2
                    for j,x in zip(row,delta[i]):
                        p=12276*(b-a)*x-a*(weights[i]*sums[i]+weights[j]*sums[j])
                        value+=Q(p*p,73728)
                assert value>=0
                if h<=5:
                    assert value<=3069*b*b*budget
                    certificate+=1
                key=(d,a,b)
                best[key]=min(best.get(key,value),value)
        qbuf=(ctypes.c_longlong*23)(*q)
        for (d,a,b),v in best.items():
            D=(ctypes.c_int*23)(*d)
            limit=int(v)
            assert 0<=limit<2**63 and not test(D,qbuf,a,b,limit)
            accepted+=1
            rejected+=test(D,qbuf,a,b,limit-1)
    print('PASS',accepted,rejected,certificate)

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'test.cpp'
        src.write_text('''
#include "price30.cpp"
#include "price_star.hpp"
#include "price_diffuse.hpp"
#include "price_block.hpp"
#include "price_signless.hpp"
extern "C" int test(int*d,I*q,int a,int b,I budget){
    (void)star::excludes;
    int m=0,w[n];
    I dot=0;
    for(int i=0;i<n;i++){m+=d[i];dot+=d[i]*q[i];w[i]=4096;}
    m/=2;
    star::Search t;
    for(int i=0;i<n;i++)for(unsigned mask=0;mask<64;mask++){
        if(__builtin_popcount(mask)!=d[i] || ((mask>>i)&1))continue;
        I sum=0;X cost=0;
        bool ok=true;
        for(unsigned u=mask;u;u&=u-1){
            int j=__builtin_ctz(u);
            if(!d[j])ok=false;
            I v=m*(q[i]+q[j])-dot;sum+=v;
            cost+=3069*(4*a*b-2*a*a)*sq(v);
        }
        cost-=w[i]*a*a*sq(sum);
        if(ok)t.options[i].push_back({mask,cost});
    }
    return t.impossible(budget) || signless::reject(t,d,m,q,dot,a,b,w,budget);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-I',str(Path(__file__).resolve().parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).test
        test.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_longlong),
                       ctypes.c_int,ctypes.c_int,ctypes.c_longlong]
        audit(test)
