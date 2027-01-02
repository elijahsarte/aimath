"""OpenAI Codex. Profile 18 after the exact dual screen, symmetry and prices."""
from check_even import inputs,contents,options,spectra,json
from fixed_orbits import candidates,Counter,groups,size
from sorted30 import TemporaryDirectory,Path,subprocess,ctypes
from price30 import verify

def pick(screen,stats):
    r,K,b,vs=list(inputs(30))[18]
    kinds=[i for i,(t,*_) in enumerate(K)for _ in range(t)]
    rhs=[4*K[i][3]-1 for i in kinds]
    for idx,L,rows in json.loads(contents(30)):
        if idx!=18:continue
        allspec=[spectra(w) for w in options(r,K,vs,L,30)]
        for row in rows:
            stats['lists']+=1
            verify(kinds,row,rhs)
            seen={}
            need=[((K[j][1],K[j][3]),sum(K[k][3]for k in z))for j,z in zip(kinds,row)]
            test=any(all(a in spec[key] for key,a in need) for spec in allspec)
            stats['dual_lists']+=int(test)
            for f,d,key in candidates(kinds,row):
                count=size(groups(f,d)[0])
                stats['fixed']+=1
                stats['all']+=count
                if not test:continue
                stats['dual']+=count
                if key in seen:
                    assert count==seen[key]
                    continue
                seen[key]=count
                stats['unique']+=count
                B=(ctypes.c_int*529)(*(24*(i==j)-1+4*(j in f[i]) for i in range(23)for j in range(23)))
                if screen(B,(ctypes.c_int*23)(*rhs),(ctypes.c_int*23)(*d)):
                    continue
                stats['kept']+=1
                stats['outputs']+=count
                yield (rhs,f,d)

def prepare():
    assert __debug__
    with TemporaryDirectory()as t:
        src=Path(__file__).with_name('pair_price.cpp')
        dest=Path(t)/'pair.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        screen=ctypes.CDLL(str(dest)).deep
        screen.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        screen.restype=ctypes.c_int
        stats=Counter()
        result=list(pick(screen,stats))
        print(stats,flush=True)
        assert stats['lists']==126 and stats['dual_lists']==79
        assert stats['fixed']==309 and stats['all']==4127161250
        return result

if __name__=='__main__':prepare()
