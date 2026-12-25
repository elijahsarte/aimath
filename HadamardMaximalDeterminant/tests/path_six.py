"""Meet in the middle for positive-score substitution into P6."""
from functools import cache

from cographs import certify
from cycle_modules import vertices
from path_modules import direct


@cache
def labeled(n, length):
    if not length:
        return int(n == 0)
    return sum(len(vertices(i))*labeled(n-i, length-1)
               for i in range(1, n-length+2))


@cache
def triples(n):
    result = []
    for i in range(1, n-1):
        for j in range(1, n-i):
            for a, x, p in vertices(i):
                for b, y, q in vertices(j):
                    d = a*b-x*y
                    e = a*y+b*x-2*x*y
                    if d <= 0:
                        continue
                    for c, z, u in vertices(n-i-j):
                        h = d*c-a*y*z
                        if h <= 0:
                            continue
                        k = e*c+(d-2*(a-x)*y-x*y)*z
                        r, t, w = d*z, (d-(a-x)*y)*z, e*z
                        assert h*w == k*r-t*t
                        result.append(((p, q, u), h, k, r, t, w))
    return result


def check(n):
    chain = [(a, b) for a, b, _ in vertices(n)]
    counts = [0]*4
    best = ()
    excluded = 0
    for i in range(3, n//2+1):
        right = triples(n-i)
        a_count, b_count = labeled(i, 3), labeled(n-i, 3)
        invalid = a_count*b_count-len(triples(i))*len(right)
        if 2*i == n:
            invalid = (invalid+a_count-len(right))//2
        excluded += invalid
        for index, (p, a, b, r, t, w) in enumerate(triples(i)):
            for q, c, f, s, y, z in (right[index:] if 2*i == n else right):
                h = a*c-r*s
                if h <= 0:
                    counts[3] += 1
                    continue
                k = b*c+a*f-w*s-r*z-2*t*y
                assert k > 0
                counts[certify(chain, h, k)] += 1
                if n <= 10:
                    direct(p+q[::-1], h, k)
                if not best or 4*h-k > best[0]:
                    best = 4*h-k, p+q[::-1], h, k
    # A nonpositive principal half also excludes the whole path.
    palindromes = labeled(n//2, 3) if n % 2 == 0 else 0
    assert 2*(sum(counts)+excluded) == labeled(n, 6)+palindromes
    score, parts, h, k = best
    direct(parts, h, k)
    if n == 23:
        assert counts == [2747211, 9, 2580207, 2993782]
        assert excluded == 2415881 and score == 399917602539062500
    print(n, *counts, excluded, score, parts, flush=True)


if __name__ == "__main__":
    print("n below equal chord bad_cut bad_half maximum witness")
    for order in range(6, 24):
        check(order)
