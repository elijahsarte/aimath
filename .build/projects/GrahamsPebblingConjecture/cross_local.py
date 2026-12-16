"""Check the local fiber penalty on all short bounded credit words."""
from itertools import product


def penalty(n, limits):
    return sum(max(0, 4*x+8-n) for x in limits)


def check():
    count = improved = 0
    for limits in product((0, 1, 3, 7), repeat=3):
        for n in range(8, 41):
            fee = penalty(n, limits)
            best = max(sum(max(n-1+4*x, 7+8*x)-4*x-(n-1) for x in c)
                       for c in product(*(range(a+1) for a in limits)))
            assert fee == best
            count += 1
    for m in range(3, 101):
        for p in range(m+1, m+6):
            for n in range(8, 4*m+10):
                old = (n-8)*(p-m)+min(n-8, 4*(p-1)) >= 7*(m-1)
                new = (n-1)*m+4*(p-1)+penalty(n, [0]+[7]*(m-1))+1 <= n*p
                if n >= 36:
                    assert new == ((n-4)*(p-m) >= 3*(m-1))
                improved += new and not old
    assert improved > 0
    print(count, 'sharp separable penalties,', improved, 'additional diameter-three parameter triples')


if __name__ == '__main__':
    check()
