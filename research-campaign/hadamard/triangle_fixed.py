"""OpenAI Codex. Screen the remaining five-triangle lists by fixed adjacency."""
from triangle_lists import inputs,options,contents,json,Counter,comb,combinations,estimate,four_lower,Q,cache,bound
from price_unique import determinant,isqrt
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import ctypes as c
from fixed30 import assignments,checkrow

def fails(m):
    old=1
    for i in range(len(m)):
        a=m[i][i]
        if a<=0:return True
        for j in range(i+1,len(m)):
            for k in range(j,len(m)):
                z=a*m[j][k]-m[i][j]*m[i][k]
                assert z%old==0
                m[j][k]=z//old
        old=a
    return False

@cache
def limit(P,F):
    lo,hi=9500,11000
    def good(u):
        return bound(178,P,Q(u,1000),F,Q(-28,100),Q(19,100))>5
    assert good(lo)
    while hi-lo>1:
        mid=(lo+hi)//2
        if good(mid):lo=mid
        else:hi=mid
    assert good(lo)
    return lo

def price(f,d,rhs):
    m=sum(d)//2
    for upper in (True,False):
        # Schur complement at the last row equals 23-r^t H^{-1}r.
        H=[[(24*(i==j)-1+4*(j in f[i]))*m+
            (4*d[i]*m*(i==j) if upper else 4*d[i]*(d[j]-m*(i==j)))
            for j in range(23)]+[rhs[i]*m] for i in range(23)]
        H.append([a*m for a in rhs]+[23*m])
        old=1
        for i in range(23):
            a=H[i][i]
            assert a>0
            for j in range(i+1,24):
                for k in range(j,24):
                    z=a*H[j][k]-H[i][j]*H[i][k]
                    assert z%old==0
                    H[j][k]=z//old
            old=a
        if (H[23][23]<0 if upper else H[23][23]>0):return True
    return False

def build(tmp):
    dest=Path(tmp)/'tri.so'
    run(['g++','-Wall','-Wextra','-Werror','-O3','-std=c++17','-shared','-fPIC',
         str(Path(__file__).with_name('triangle_search.cpp')),'-o',str(dest)],check=True)
    fn=c.CDLL(str(dest)).search
    fn.argtypes=[c.POINTER(c.c_int)]*2+[c.c_int,c.POINTER(c.c_longlong),callback]
    fn.restype=None
    return fn

callback=c.CFUNCTYPE(None,c.POINTER(c.c_int))

def scan(fn,unpruned=False):
    extra=[]
    @callback
    def save(p):
        extra.append(tuple((p[j],p[j+1]) for j in range(0,60,2)))
    vec=c.c_int*23
    counts=(c.c_longlong*3)()
    r,K,b,vs=list(inputs(30))[14]
    types=[i for i,a in enumerate(K) for _ in range(a[0])]
    stats=Counter()
    for idx,L,rows in json.loads(contents(30)):
        if idx!=14 or not tuple(options(r,K,vs,L,30)):continue
        P,t,base=estimate(K,tuple(map(tuple,L)))
        if base>5:continue
        for row in rows:
            F=four_lower(K,types,row)
            if base+Q(128,1000)*F>5:continue
            stats['lists']+=1
            for f in assignments(types,row):
                d=checkrow(types,row,f)
                stats['fixed']+=1
                z=limit(P,F)
                m=[[(24000-z+4000*d[i])*(i==j)-1000+4000*(j in f[i])
                    for j in range(23)] for i in range(23)]
                if fails(m):continue
                stats['left',P,F,z]+=1
                fixed=sum(comb(len(set(x)&set(y)),2) for x,y in combinations(f,2))//2
                if fixed>F and bound(178,P,Q(t,1000),fixed,Q(-28,100),Q(19,100))>5:continue
                if price(f,d,[4*K[i][3]-1 for i in types]):continue
                stats['after',P,F,z]+=1
                zmax={534:10459,538:10478,542:10498}[P]
                assert F==int(P==542)
                assert fails([[(24000-zmax+4000*d[i])*(i==j)-1000+4000*(j in f[i])
                              for j in range(23)] for i in range(23)])
                assert bound(178,P,Q(zmax,1000),F+1,Q(-28,100),Q(19,100))>5
                assert sum(d)%2==0 and sum(map(len,f))+sum(d)==60
                fn(vec(*(sum(1<<j for j in a) for a in f)),vec(*d),F,counts,save)
    print(stats,list(counts))
    assert stats['lists']==73 and stats['fixed']==143
    assert sum(v for k,v in stats.items() if k[0]=='left')==54
    assert sum(v for k,v in stats.items() if k[0]=='after')==32
    if unpruned:
        assert counts[0]==277818380
    else:
        assert counts[0]==4822593
    assert list(counts)[1:]==[99901,32] and len(extra)==32
    for edges in extra:
        assert len({tuple(sorted(e)) for e in edges})==30 and all(0<=i<23 and 0<=j<23 and i!=j for i,j in edges)
        z=determinant(edges)
        assert isqrt(z)**2<z, (z,edges)
    print('profile 14 requires at least six triangles')

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        scan(build(tmp))
