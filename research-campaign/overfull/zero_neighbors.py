"""Check the strengthened critical fan budget, exactly, without graph assumptions."""
from math import comb

def verify():
    n = 0
    for q in range(2, 601):
        s = q+3
        r = q*(q+2)
        k = (q+1)*r
        t = k-q
        h = t-r
        assert h >= s and 2*s+s*(q-1)+h-s == k
        assert (comb(h,2)+s*(q+1))//k >= (h+2-r)//2
        assert k+1 > (q+1)*r
        for extra in range(6):
            sat=q+2+extra
            for missing in range(10):
                allowed = q+2+missing <= sat
                assert allowed == (missing <= extra)
                for singles in range(5):
                    a=sat+singles
                    for b in range(3):
                        cost=2*a+sat*(q-1)+missing+b
                        remaining=cost-q-a-missing
                        if extra:
                            assert remaining >= r+b
                        else:
                            core=a+missing
                            cost+=missing
                            assert cost-q-core >= core+1
                        n+=1
    assert n==539100
    print(n, 'integer budget checks through q=600')

if __name__ == '__main__':
    verify()
