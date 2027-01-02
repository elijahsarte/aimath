"""OpenAI Codex. Exact directional tests of aggregate Gram identities."""
from itertools import combinations, product
from collision import cross
from lift28 import check



def forms(n):
    for length in (2, 3, 4):
        for indices in combinations(range(n), length):
            for signs in product((-1, 1), repeat=length-1):
                yield tuple(zip(indices, (1, *signs)))


def screen(a, b):
    _, s, links = a
    options = check(a,b)
    assert options and all(options)
    gram = [[4*links[i][j]-u*v+24*u*(i==j) for j,v in enumerate(s)]
            for i,u in enumerate(s)]
    for coeff in forms(len(s)):
        target = sum(x*y*gram[i][j] for i,x in coeff for j,y in coeff)
        assert target >= 0
        domains = [{sum(v[i]*x for i,x in coeff)**2 for v in vs} for vs in options]
        # Each column in a class can take any of its options independently.
        lower = sum(min(d)*w for d,w in zip(domains,b[1]))
        upper = sum(max(d)*w for d,w in zip(domains,b[1]))
        if not lower <= target <= upper:
            return coeff,target,lower,upper
        mask = 1
        for d,w in zip(domains,b[1]):
            shifts = [x-min(d) for x in d]
            if len(d)==1:
                continue
            for _ in range(w):
                new = 0
                for shift in shifts:
                    new |= mask << shift
                mask = new
        if not (mask >> (target-lower)) & 1:
            return coeff,target,lower,upper
    return None


def witness52():
    a,b = list(cross())[52]
    assert a == b
    _,s,links = a
    c = (0,1,0,0,0,-1,1)
    target = 24*sum(x*x*n for x,n in zip(c,s)) - sum(x*n for x,n in zip(c,s))**2
    target += 4*sum(x*y*links[i][j] for i,x in enumerate(c) for j,y in enumerate(c))
    assert target == 303
    domains = [{(v[1]-v[5]+v[6])**2 for v in vs} for vs in check(a,b)]
    assert s == [3,11,1,3,3,1,1]
    assert domains == [{25,49},{1},{25,49},{1},{1},{9,25},{121}]
    totals = {0}
    for n,ds in zip(s,domains):
        for _ in range(n):
            totals = {t+d for t in totals for d in ds}
    assert totals == {247+24*i+16*j for i in range(5) for j in range(2)}
    assert target not in totals
    print(target, sorted(totals))


if __name__ == '__main__':
    witness52()
    rejected = []
    for index,(a,b) in enumerate(cross()):
        for name,x,y in [('forward',a,b),('reverse',b,a)]:
            cert = screen(x,y)
            if cert:
                print(index,name,cert,flush=True)
                rejected.append(index)
                break
    assert index == 53
    assert rejected == [52]
    print('rejected', rejected)
