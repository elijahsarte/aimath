"""OpenAI Codex. Alternating rank bound after saturation of class degrees."""
from itertools import combinations
from symmetric_prefix import rank


def floor(masks, images):
    projected = (sum(((row & m).bit_count() & 1) << k
                     for k,m in enumerate(masks)) for row in images)
    return 2*rank(images) - rank(projected)


def forced_bound(prefix, masks, demands):
    """Minimum alternating rank after restricting to forced indicator images.

    demands[v][c] counts all neighbors of v in class c, including prefix.
    Return None on a degree contradiction. Prefix is symmetric on its block.
    """
    n = len(demands)
    i = len(prefix)
    tail = (1 << n) - (1 << i)
    known = list(prefix) + [sum(((r >> v) & 1) << j for j,r in enumerate(prefix))
                            for v in range(i,n)]
    free = [0]*i + [tail ^ (1 << v) for v in range(i,n)]
    changed = True
    while changed:
        changed = False
        for v in range(i,n):
            for c,mask in enumerate(masks):
                choices = free[v] & mask
                count = demands[v][c] - (known[v] & mask).bit_count()
                if not 0 <= count <= choices.bit_count():
                    return None
                if not choices or 0 < count < choices.bit_count():
                    continue
                changed = True
                free[v] ^= choices
                if count:
                    known[v] |= choices
                while choices:
                    bit = choices & -choices
                    choices ^= bit
                    u = bit.bit_length()-1
                    free[u] ^= 1 << v
                    if count:
                        known[u] |= 1 << v
    parts, images = [], []
    for c,mask in enumerate(masks):
        left = mask
        while left:
            block = left & -left
            old = 0
            while old != block:
                old = block
                for row in free:
                    if row & block:
                        block |= row & mask
            left ^= block
            image = 0
            for v,row in enumerate(free):
                degree = (known[v] & block).bit_count()
                if row & block:
                    assert (row & mask) == (row & block)
                    degree += demands[v][c] - (known[v] & mask).bit_count()
                image |= (degree & 1) << v
            parts.append(block)
            images.append(image)
    return floor(parts, images)


def audit(n):
    masks = ((1 << (n//2))-1, (1 << n)-(1 << (n//2)))
    edges = list(combinations(range(n), 2))
    minima = {}
    for bits in range(1 << len(edges)):
        rows = [0]*n
        for k,(v,u) in enumerate(edges):
            if bits >> k & 1:
                rows[v] |= 1 << u
                rows[u] |= 1 << v
        demands = tuple(tuple((row & m).bit_count() for m in masks) for row in rows)
        actual = rank(rows)
        for i in range(n+1):
            key = (tuple(rows[:i]),demands)
            minima[key] = min(actual,minima.get(key,n))
    strict = sharp = 0
    for (prefix,demands), actual in minima.items():
        images = tuple(sum((d[c]&1) << v for v,d in enumerate(demands))
                       for c in range(len(masks)))
        old = floor(tuple(1<<j for j in range(len(prefix)))+masks, prefix+images)
        new = forced_bound(prefix, masks, demands)
        assert new is not None and old <= new <= actual
        strict += new > old
        sharp += new == actual
    return len(minima),strict,sharp


if __name__ == '__main__':
    for n in range(2,7):
        print(n,*audit(n),flush=True)
