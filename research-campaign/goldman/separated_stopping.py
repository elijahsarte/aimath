"""OpenAI Codex. Exact constants for the stopped-binomial cost argument."""
from separated_fortynine import Q, W, beta, r, price, rows, cell
from math import comb


def verify():
    p = 32600
    a = 1/beta
    rate = Q('.9995')
    assert 0 < a < 1 and r*W > 1 and W**2/(W**2-1) < 4
    assert Q(22,7)/(8*a*(1-a)) < Q('1.14')**4
    assert all((R+2)**3 < Q('5.2')*L**3 and L**4 > 4 for t,R,L in rows)
    assert Q(2*p+1,2*(p+1))*Q(p,p+1) > Q('.99')
    assert 2*(1+beta/(2*p))*Q('1.14')*2*Q('5.2') < 24*Q('.99')
    assert 24**4*p**5*rate**(4*p) < 1
    assert Q(p+1,p)**5 * rate**4 < 1
    # Hitting 2n by taking steps 1 and 2 with probabilities 1-a,a.
    hit = [Q(1),1-a]
    for n in range(2,161):
        hit.append(a*hit[-2]+(1-a)*hit[-1])
        if n%2 == 0:
            total = sum(comb(n//2+j,n//2-j)*a**(n//2-j)*(1-a)**(2*j)
                        for j in range(n//2+1))
            assert total == hit[n] <= 1
    print('stopping identities',80,'first p',p,flush=True)


if __name__ == '__main__':
    assert __debug__
    verify()
    price()
    checks = [v for i in range(100) for v in cell(i,100)]
    assert len(checks)==107 and sum(map(sum,checks))==2632
    print('cells',len(checks),'Bernstein leaves',sum(map(sum,checks)))
