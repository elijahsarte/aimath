"""Exact projection of the two ear tests and the lateral prism test.

x,y are far ceiling masses. a is the ceiling mass of x's gateway,
u is the pair mass at x. An abstract witness need not lift to a graph.
"""


def threshold(p, n):
    return max(2*p//3, n-1)


def arm(p, n, d, x, y, a, u):
    return (0 <= a <= p and 0 <= x-u <= n and 0 <= u <= x
            and p+d < x+a <= 2*p
            and (u+a < p or x+y+a <= 3*p))


def projected(p, n, d, x, y):
    # Both tests become weaker at the least feasible a and u.
    return arm(p, n, d, x, y, max(0, p+d+1-x), max(0, x-n))


def witness(p, n, d):
    if d+1 < n:
        return (p+d+1,)*2
    return (p+d//2+1, p+(d+1)//2) if d % 2 == 0 else (p+(d+1)//2,)*2


def survivors(p, n, d):
    return sum(projected(p, n, d, x, y) and projected(p, n, d, y, x)
               for x in range(d+1, 2*p+1)
               for y in range(max(d+1, 2*p+d+1-x), 2*p+1))


def verify():
    tests = 0
    for p in range(1, 7):
        for n in range(1, p+1):
            for d in range(p+1):
                for x in range(2*p+1):
                    for y in range(2*p+1):
                        raw = any(arm(p,n,d,x,y,a,u) for a in range(p+1)
                                  for u in range(x+1))
                        if raw != projected(p,n,d,x,y):
                            raise AssertionError((p,n,d,x,y))
                        tests += 1
    cases = 0
    for p in range(1, 33):
        for n in range(1, p+1):
            for d in range(p+1):
                count = survivors(p,n,d)
                if bool(count) != (d < threshold(p,n)):
                    raise AssertionError((p,n,d,count))
                if count:
                    x, y = witness(p,n,d)
                    if not (x+y > 2*p+d and projected(p,n,d,x,y)
                            and projected(p,n,d,y,x)):
                        raise AssertionError((p,n,d,x,y))
                cases += 1
    print('Projection tests', tests, 'threshold cases', cases)


if __name__ == '__main__':
    verify()
