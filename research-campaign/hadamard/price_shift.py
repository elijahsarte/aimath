"""OpenAI Codex. Compare amplified and baseline prices on the two open lists."""
from price_energy import TemporaryDirectory,Path,subprocess,ctypes,inputs,json,contents,options,verify
from fixed_orbits import candidates,Counter,size,groups

def replay(test,index,new=(11,)):
    r,K,b,vs=list(inputs(30))[index]
    labels=tuple(i for i,(t,*_)in enumerate(K)for j in range(t))
    rhs=[4*K[i][3]-1 for i in labels]
    vec=ctypes.c_int*23
    stats=Counter()
    before=set()
    after=set()
    nr=0
    for idx,L,rows in json.loads(contents(30)):
        if idx!=index or not tuple(options(r,K,vs,L,30)):continue
        for row in rows:
            nr+=1
            if nr==1:verify(labels,row,rhs)
            seen={}
            for f,d,key in candidates(labels,row):
                stats['fixed']+=1
                if key in seen:continue
                count=size(groups(f,d)[0])
                seen[key]=count
                stats['keys']+=1
                matrix=vec(*rhs)
                B=(ctypes.c_int*529)(*(24*(i==j)-1+4*(j in f[i])for i in range(23)for j in range(23)))
                code=test(B,matrix,vec(*d))
                stats[code]+=1
                if code==0 or code in new:
                    before.add(nr)
                    stats['outputs']+=count
                    if code==0:
                        after.add(nr)
                        stats['retained']+=count
            if nr%1000==0:print(index,nr,len(before),len(after),sum(stats[x]for x in new),flush=True)
    assert nr=={9:16540,14:3871}[index]
    print('PASS',index,nr,len(before),len(after),stats,flush=True)
    return before,after

def main():
    assert __debug__
    with TemporaryDirectory()as t:
        src=Path(__file__).with_name('price_shift.cpp')
        dest=Path(t)/'screen.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        for idx in (14,9):replay(test,idx)

if __name__=='__main__':main()
