"""OpenAI Codex. Exhaustive completion minima with prescribed class parities."""
from itertools import combinations
from symmetric_prefix import rank


def audit(n, split):
    edges = list(combinations(range(n), 2))
    masks = ((1 << split)-1, (1 << n)-(1 << split))
    minima = {}
    for bits in range(1 << len(edges)):
        rows = [0]*n
        for k,(i,j) in enumerate(edges):
            if bits >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        images = tuple(sum(((x & m).bit_count() % 2) << j for j,x in enumerate(rows))
                       for m in masks)
        full = rank(rows)
        for i in range(n+1):
            key = (tuple(rows[:i]),images)
            minima[key] = min(full,minima.get(key,n))

    def floor(prefix, vectors, images):
        projected = ((x & ((1 << len(prefix))-1)) |
                     sum(((x & m).bit_count() % 2) << (n+j)
                         for j,m in enumerate(vectors)) for x in prefix+images)
        return 2*rank(prefix+images)-rank(projected)

    strict = beyond_degree = 0
    for (prefix,images), actual in minima.items():
        bare = floor(prefix,(),())
        degree = floor(prefix,((1 << n)-1,), (images[0]^images[1],))
        assert bare <= degree <= actual == floor(prefix,masks,images)
        strict += actual > bare
        beyond_degree += actual > degree
    return len(minima),strict,beyond_degree


if __name__ == '__main__':
    for n in range(2,7):
        print(n,*audit(n,n//2),flush=True)
