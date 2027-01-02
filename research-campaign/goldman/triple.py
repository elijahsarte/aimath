"""Sharp three-target bounds, exact arithmetic. No external dependencies."""
from fractions import Fraction as F
from itertools import product


def principal(nodes, h, j):
    # E x = h, E x^2 = j. Reflect nodes to reverse the endpoint.
    l = nodes[0]
    if h == l:
        assert j == h*h
        return {l: F(1)}
    s = (j-l*h)/(h-l)
    a, b = next((a, b) for a, b in zip(nodes[1:], nodes[2:])
                if min(a, b) <= s <= max(a, b))
    def weight(x, y, z):
        return (j-(y+z)*h+y*z)/((x-y)*(x-z))
    q = {l: weight(l,a,b), a: weight(a,b,l), b: weight(b,l,a)}
    assert min(q.values()) >= 0 and sum(q.values()) == 1
    assert sum(x*v for x, v in q.items()) == h
    assert sum(x*x*v for x, v in q.items()) == j
    return q


def bounds(nodes, A, B, C, u, z):
    e = (u-z+B-A)/((B-A)*(B-z))
    h, j = B-1/e, B*B-(B+u)/e
    for seq in (nodes, nodes[::-1]):
        q = principal(seq, h, j)
        w = {x: v*(B-x)*(A-x)/(C-x) for x, v in q.items()}
        yield sum(x*v for x, v in w.items())/sum(w.values()), q.keys()


def check():
    count = 0
    for p in range(3, 9):
        nodes = [k*k for k in range(1, p+1)]
        for n, m, t in [(p+1, p+2, p+3), (p+2, 2*p, 4*p)]:
            A, B, C = n*n, m*m, t*t
            for raw in product(range(3), repeat=p):
                if not any(raw):
                    continue
                support = {x for x, v in zip(nodes, raw) if v}
                def mean(D):
                    w = [F(v*(A-x), D-x) for x, v in zip(nodes, raw)]
                    return sum(x*v for x, v in zip(nodes, w))/sum(w)
                u, z, w = map(mean, (A, B, C))
                (l, ls), (r, rs) = bounds(nodes, A, B, C, u, z)
                assert l <= w <= r
                assert (w == l) == (support <= ls)
                assert (w == r) == (support <= rs)
                count += 1
    assert count == 2*sum(3**p-1 for p in range(3, 9))
    print(count, "three-target means with exact equality tests")


if __name__ == "__main__":
    check()
