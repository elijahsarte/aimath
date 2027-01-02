"""OpenAI Codex. Apply the energy screen to the extra shifted and plane exclusions."""
from price_shift import TemporaryDirectory, Path, subprocess, ctypes, replay
from price_energy import accept, records

def run():
    assert __debug__
    with TemporaryDirectory() as tmp:
        src=Path(__file__).with_name('price_shift.cpp')
        dest=Path(tmp)/'screen.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-DPRICE_PLANE','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        cases=[]
        def observe(*args):
            result=test(*args)
            cases.append(result)
            return result
        before,after=replay(observe,14,(11,12,13))
        it=iter(cases)
        middle,again=replay(lambda *_:next(it),14,(12,13))
        assert next(it,None) is None and again==after and after<=middle<=before
        assert (len(before),len(middle))==(2503,2488)
    print('candidate indices',sorted(before-after),flush=True)
    nr=0
    passed=set()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=14 or not dual:continue
        nr+=1
        if nr not in before-after:continue
        if any(accept(exc,o,w,A,leaf,h,lo,hi,False,3) for A in graphs for w in dual):
            passed.add(nr)
    assert nr==3871
    print('PASS energy survivors',sorted(passed))
    print('shifted and plane intersections',2246-len(passed-middle),2246-len(passed))

if __name__=='__main__':run()
