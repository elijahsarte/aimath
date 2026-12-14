"""Independent finite checks of TREE_PRODUCT.md, using unlabeled rooted trees."""
from functools import cache
from itertools import combinations, product


@cache
def trees(n):
    def forests(rem, lower):
        if not rem:
            yield ()
            return
        for size in range(1, rem+1):
            for child in trees(size):
                if child >= lower:
                    for rest in forests(rem-size, child):
                        yield (child, *rest)
    return tuple(forests(n-1, ()))


@cache
def data(tree):
    if not tree:
        return 0, 1, ((),)
    values = list(map(data,tree))
    h = 1+max(v[0] for v in values)
    leaves = tuple((i,*path) for i,(height,_,paths) in enumerate(values)
                   if height == h-1 for path in paths)
    return h, 1+sum(r-1+2**height for height,r,_ in values), leaves


def prune(tree, paths, keep=False):
    result = []
    for i,child in enumerate(tree):
        tail = [path[1:] for path in paths if path[0] == i]
        if keep and not tail or not keep and () in tail:
            continue
        result.append(prune(child,tail,keep))
    return tuple(result)


def verify_trees():
    checked = 0
    for n,expected in enumerate((1,1,2,4,9,20,48,115,286,719,1842),1):
        rows = trees(n)
        if len(set(rows)) != expected or len(rows) != expected:
            raise ValueError(n)
        for tree in rows:
            h,r,f = data(tree)
            if not h:
                continue
            sk = prune(tree,f,True)
            _,s,g = data(sk)
            w = r-data(prune(tree,f))[1]
            if 2*w != s-1+len(f) or len(f) != len(g):
                raise ValueError((tree,w))
            for size in range(1,len(f)+1):
                for idx in combinations(range(len(f)),size):
                    j = [f[i] for i in idx]
                    k = [g[i] for i in idx]
                    if r-data(prune(tree,j))[1] != s-data(prune(sk,k))[1]:
                        raise ValueError((tree,j))
                    checked += 1
    return checked


def verify_quotas():
    count = 0
    for p,h in product((8,9),range(2,8)):
        a = 2**(h-1)
        scale = p*a
        for m in range(2,15):
            # Enumerate all possible deficits and exception counts.
            # A successful child can have any deficit in [0,scale-1].
            for t in range(m+1):
                for extra in range((m-t)*(scale-1)+1):
                    loss = t*(scale-1)+extra
                    slack = loss//scale
                    if slack < t-t//2:
                        if (t,extra) != (1,0):
                            raise ValueError((p,h,m,t,extra))
                        for q in range(1,10):
                            stock = (2*q+1)*p
                            if (stock-p+1)//2 < 4 or stock-8 < 2*q*p:
                                raise ValueError((p,h,q))
                    count += 1
    return count


if __name__ == "__main__":
    print("Checked pruning subsets and quota states",verify_trees(),verify_quotas())
