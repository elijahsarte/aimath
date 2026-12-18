"""OpenAI Codex. Integer screening for residual degree-three vertices."""
from fixed30 import assignments,blocks,size,Counter,groups
from fixed30 import checkrow
from fractions import Fraction
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes,subprocess

def verify(kinds,row,r):
    d=[len(a)for a in row]
    assert len(d)==len(r)==23 and max(d)==4 and sum(d)==60
    a,b,z=[sum(Fraction(t**k,20-4*t) for t in d)for k in range(3)]
    assert a-b*b/(z+Fraction(30,4))<1
    assert all(r[i]==3 and d[i]==3 for i,t in enumerate(kinds) if t==max(kinds))

def run(screen):
    stats=Counter()
    tallies=Counter()
    prev=None
    for idx,r,kinds,row in blocks():
        if prev!=idx:
            verify(kinds,row,r)
            prev=idx
            print(idx,stats,tallies,flush=True)
        R=(ctypes.c_int*23)(*r)
        B=(ctypes.c_int*529)(*(24*(i==j)-1 for i in range(23)for j in range(23)))
        for f in assignments(kinds,row):
            d=checkrow(kinds,row,f)
            for i,adj in enumerate(f):
                for j in adj:B[i*23+j]=3
            test=screen(B,R,(ctypes.c_int*23)(*d))
            for i,adj in enumerate(f):
                for j in adj:B[i*23+j]=-1
            stats[test]+=1
            if not test:
                tallies[idx]+=size(groups(f,d)[0])
    print(stats,tallies,flush=True)

if __name__=='__main__':
    with TemporaryDirectory()as t:
        src=Path(__file__).with_suffix('.cpp')
        dest=Path(t)/'price.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        screen=ctypes.CDLL(str(dest)).screen
        screen.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        screen.restype=ctypes.c_int
        run(screen)
