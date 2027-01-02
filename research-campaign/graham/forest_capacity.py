"""OpenAI Codex. Direct finite optimization of ceiling capacity on rooted trees."""
from functools import lru_cache
from tree_prices import rooted


@lru_cache(None)
def profile(t):
    if not t:
        return 1,1
    children = list(map(profile,t))
    top = max(s for _,s in children)
    return sum(b for b,_ in children)+top,2*top


@lru_cache(None)
def exact(t,limit):
    # Enumerate each possible total incoming flow by max-plus convolution.
    top = 2*limit+1
    values = [0]
    for child in t:
        row = exact(child,top)
        values = [max(x+row[k-i] for i,x in enumerate(values[:k+1]))
                  for k in range(top+1)]
    return tuple(max(x+(2*y+2-i)//2 for i,x in enumerate(values[:2*y+2]))
                 for y in range(limit+1))


if __name__ == '__main__':
    checked = 0
    for n in range(1,10):
        trees = rooted(n)
        for t in trees:
            b,s = profile(t)
            assert exact(t,3) == tuple(b+s*y for y in range(4))
            checked += 4
        print(n,len(trees),checked,flush=True)
