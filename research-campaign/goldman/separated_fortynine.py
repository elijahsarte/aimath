"""OpenAI Codex. Independent price and coverage at slope 49/100."""
from math import isqrt
from separated_sixteen import (Q, factorial, positive, plus, norm_square, check, r,
                               beta, W, cuts as prior, rows as contours,
                               proposals, prices)

cuts = (*prior[:-1], 980)
bounds = list(map(Q, """2.32192 2.35455 2.49827 2.68648 2.96574 3.4317 4.29013 5.72109 7.94203 11.55295 18.97302 32.53901 74.45865 262.03852 1484.12793 5957.46298""".split()))
rows = [(t,R,H) for (t,R,_),H in zip(contours,bounds,strict=True)]
knots = {10*i: row for i,row in enumerate(proposals)}
knots[198] = (61882710, 14744863, 1358406, 13553)


def price():
    rate, p = Q('.9995'), 54000
    assert 0 < r < 1 < r*W and 21**2*(1-(r*W)**(-2)) > 1
    assert W/(W-1) < 8 and beta < p
    assert cuts[0] == 0 and cuts[-1] == 2*490 < 1000
    assert len(cuts) == len(rows)+1 and all(i < j for i,j in zip(cuts,cuts[1:]))
    for k,(t,R,L) in enumerate(rows):
        assert 0 < t < 1 and R > 1/t
        if t == Q('.9999'):
            assert R > 2/t
        else:
            assert R**2 > 1/t**2+2
            m = prices[k-1]
            assert m >= 0
            v = (2+3*m*R)**2+9*m*m/2
            D = 10**12
            b = Q(isqrt(int(v*D**2))+1,D)
            assert b>0 and b*b>=v
            e = R**2-1/t**2+m*(R**3-1/t**3)-b
            assert e>0
            h = (R-1/t)**2+e**2/(2+3*m*m)
            assert sum(h**i/factorial(i) for i in range(15)) > 1/(1-t*t)
        assert L**4 > 4 and 2*L > R+2
        for j in cuts[k:k+2]:
            s = Q(j,1000)
            power = (beta/4)**1000*(W*L)**490*t**j
            assert power*(1+s)**(1000+j)*(1-s)**(1000-j) < rate**1000
    assert 8064**2*p**3*rate**(2*p)<1
    assert Q(p+1,p)**3*rate**2<1


def cell(i,n):
    a = Q(2*i+1,n)
    j = max(k for k in knots if k <= 100*a)
    h = min(k for k in knots if k > 100*a)
    theta = (100*a-j)/(h-j)
    B = [1]+[Q(round(x+theta*(y-x)),10**8)
             for x,y in zip(knots[j],knots[h],strict=True)]
    M = sum(c*(-r)**k for k,c in enumerate(B))-Q(1,100000)
    assert len(B)==5 and M>Q(1,2) and sum(map(abs,B))<2
    counts = []
    for row in rows:
        k = check(B,M,a,Q(1,n),*row)
        if not k:
            break
        counts.append(k)
    else:
        g,_ = norm_square(B,0,r)
        h = positive(plus(g,[-M*M]))
        if h:
            return [counts+[h]]
    assert n < 3200,(i,n,j,len(counts))
    return cell(2*i,2*n)+cell(2*i+1,2*n)


if __name__ == '__main__':
    assert __debug__ and len(proposals) == 21
    price()
    checks = [v for i in range(100) for v in cell(i,100)]
    print('cells, leaves per contour',len(checks),list(map(sum,zip(*checks,strict=True))))
