"""OpenAI Codex. Minimum alternating completion rank for partial graph matrices."""
from itertools import combinations


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()-1
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def audit(n):
    edges = list(combinations(range(n),2))
    minima = {}
    for mask in range(1 << len(edges)):
        rows = [0]*n
        for k,(i,j) in enumerate(edges):
            if mask >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        full = rank(rows)
        for i in range(n+1):
            key = tuple(rows[:i])
            minima[key] = min(full,minima.get(key,n))
    strict = improves_even = 0
    for prefix,actual in minima.items():
        r = rank(prefix)
        s = rank(x & ((1 << len(prefix))-1) for x in prefix)
        assert 2*r-s == actual
        strict += actual > r
        improves_even += actual > r + r%2
    return len(minima),strict,improves_even


if __name__ == '__main__':
    for n in range(1,7):
        print(n,*audit(n),flush=True)
