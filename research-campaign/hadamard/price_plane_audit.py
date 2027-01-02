"""OpenAI Codex. Independent exact checks of affine discriminants and true Gram scores."""
from price_plane import TemporaryDirectory, Path, subprocess, ctypes
from itertools import product
from random import Random

def audit():
    assert __debug__
    rng=Random(3014)
    with TemporaryDirectory() as tmp:
        src=Path(__file__).resolve().with_name('price_shift.cpp')
        source=Path(tmp)/'test.cpp'
        source.write_text(f'#define PRICE_PLANE\n#include "{src}"\n'+r'''
extern "C" int invalid(const unsigned long long* pairs,int sign){
    X coeff[3];
    for(int i=0;i<3;i++){
        coeff[i]=(X(pairs[2*i])<<64)+pairs[2*i+1];
        if(sign>>i&1)coeff[i]=-coeff[i];
    }
    return impossible_line(coeff[0],coeff[1],coeff[2]);
}
''')
        dest=Path(tmp)/'test.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-shared','-fPIC',str(source),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).invalid
        test.argtypes=[ctypes.POINTER(ctypes.c_ulonglong),ctypes.c_int]
        test.restype=ctypes.c_int
        def compare(f,p,q):
            sign=sum((x<0)<<i for i,x in enumerate((f,p,q)))
            a=[v for x in (f,p,q) for v in divmod(abs(x),1<<64)]
            assert test((ctypes.c_ulonglong*6)(*a),sign)==(f<0 or q<0 or f*q<p*p)
        n=0
        for row in product(range(-9,10),repeat=3):
            compare(*row)
            n+=1
        for _ in range(5000):
            a,b=[rng.randrange(1,1<<51) for _ in range(2)]
            for k in (-1,0,1):
                compare(a*a,a*b+k,b*b)
                n+=1
            compare(*(rng.randrange(1<<108) for _ in range(3)))
            n+=1
    count=0
    for _ in range(1000):
        m=8
        edges=[(i,j) for i in range(m-2)for j in range(i)if rng.randrange(4)==0]
        if not edges:continue
        d=[sum(i in e for e in edges)for i in range(m)]
        y=[rng.randint(-50,50)for _ in d]
        u=rng.randint(-50,50)
        v=[x-(u if deg else rng.randint(-50,50)) for x,deg in zip(y,d)]
        r=[rng.randint(-7,7)for _ in d]
        def gram(x,z):
            return sum((24+4*a)*b*c for a,b,c in zip(d,x,z))-sum(x)*sum(z)
        def dot(x):
            return sum(a*b for a,b in zip(x,r))
        L=4*sum((y[i]-y[j])**2 for i,j in edges)
        f,p,q=23-2*dot(y)+gram(y,y)-L,gram(y,v)-dot(v)-L,gram(v,v)-L
        for a,b in ((1,-2),(0,1),(3,17),(-5,-1)):
            z=[a*i+b*j for i,j in zip(y,v)]
            full=23*a*a-2*a*dot(z)+24*sum(x*x for x in z)-sum(z)**2
            full+=8*sum(z[i]*z[j]for i,j in edges)
            assert full==a*a*f+2*a*b*p+b*b*q
            count+=1
    print('PASS',n,count)

if __name__=='__main__':audit()
