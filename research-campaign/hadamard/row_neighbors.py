"""OpenAI Codex. Check individual row neighborhoods using class Gram equations."""
from collision import cross
from lift28 import check
from joint_crossgram import support_bitset_sum, bitset_values
from functools import lru_cache


@lru_cache(None)
def repeated(values,n):
    return bitset_values(support_bitset_sum(values,n))


def feasible(a,b,i,cols,w):
    _, sizes, links = a
    # w fixes the multiplicity of each sign in each column block for this row.
    terms = []
    for j,n in enumerate(b[1]):
        for sign in (-1,1):
            count = (n + sign*w[j])//2
            if count:
                # After removing this entry the remaining signs must sum to z_i-sign.
                pool = [z for z in cols[j] if abs(z[i]-sign) <= sizes[i]-1]
                if not pool:
                    return False
                terms.append((sign,count,pool))
    degree,rem = divmod(sum(links[i]),sizes[i])
    assert rem == 0
    possible = {0}
    for h,s in enumerate(sizes):
        sums = {0}
        for sign,count,pool in terms:
            support = tuple(sorted({sign*z[h] for z in pool}))
            sums = {x+y for x in sums for y in repeated(support,count)}
        cap = s-int(i==h)
        low = max(0,links[i][h]-(sizes[i]-1)*cap)
        high = min(cap,links[i][h],degree)
        choices = [d for d in range(low,high+1) if 4*d-s+24*(i==h) in sums]
        possible = {x+d for x in possible for d in choices if x+d<=degree}
        if not possible:
            return False
    return degree in possible


def solve(a,b):
    cols,rows = check(a,b),check(b,a)
    assert cols and rows
    trace = []
    while True:
        size = sum(map(len,cols+rows))
        trace.append(size)
        for x,y,left,right in [(a,b,cols,rows),(b,a,rows,cols)]:
            for i,opts in enumerate(right):
                right[i] = [w for w in opts if feasible(x,y,i,left,w)]
                if not right[i]:
                    return False,trace,i
        if sum(map(len,cols+rows)) == size:
            return True,trace,None


if __name__ == '__main__':
    rejected = []
    for k,(a,b) in enumerate(cross()):
        ok,trace,idx = solve(a,b)
        print(k,ok,trace,idx,flush=True)
        if not ok:
            rejected.append(k)
    assert k == 53
    print('rejected',rejected)
