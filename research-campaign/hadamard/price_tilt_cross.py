"""OpenAI Codex. Reprice filtered list indices after running price_tilt.py."""
from price_energy import records,accept

def intersection(removed):
    nr=0
    passed=set()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=14 or not dual:continue
        nr+=1
        if nr not in removed:continue
        if any(accept(exc,o,w,A,leaf,h,lo,hi,False,3) for A in graphs for w in dual):
            passed.add(nr)
    assert nr==3871
    return passed

if __name__=='__main__':
    assert __debug__
    passed=intersection({170,535,1013,1330,1579,1664,1902,2280})
    print('PASS',sorted(passed),2234-len(passed))
