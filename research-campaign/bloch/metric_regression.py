"""OpenAI Codex. Compare monomial integration with the Jacobi-mode identities."""
from metric_price import (integrals, SCALE, rho, norm, basis, Q, panel)


def check():
    n = 0
    for k in basis:
        single = {k:SCALE}
        x = integrals(single)[0]
        e = norm(*k)/rho**(2*k[0]+2)
        assert x.lo() <= e/2 <= x.hi()
        for j in (0,4):
            for side in (0,1):
                t = side+1,side,j
                if k==t: continue
                # Place unit weight on the smooth mode k and on the kink t.
                # In local half coordinates the kink has the same sign on
                # both sides, while the smooth mode has its reflection parity.
                f = integrals({k:SCALE,t:SCALE})[0]
                g = integrals({k:SCALE*(-1)**(k[0]+k[1]),t:SCALE})[0]
                a = e+norm(*t)/rho**(2*t[0]+2)
                row = panel(side,8)[0][j]
                if k in row:
                    b = 2*norm(*k)/rho**(2+k[0]+t[0])
                    assert (f+g).lo()<=a+b*row[k].hi()
                    assert (f+g).hi()>=a+b*row[k].lo()
                else:
                    assert (f+g).lo()<=a<=(f+g).hi()
                n += 1
    print(len(basis),n)


if __name__=='__main__':
    assert __debug__
    check()
