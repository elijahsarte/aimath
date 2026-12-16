"""Rational checks of growing_rows.md, including arbitrary suffix markings.

Proof reconstruction and expanded checks by OpenAI Codex."""
from fractions import Fraction as Q
from math import comb, prod

from reciprocal import goodman


def constants():
    x = Q(16, 31)
    assert (x*x+x/32)/(1-x*x)/(1-Q(1,1024)) < Q(1,2)
    assert Q(7,9)**8 < Q(1,4)
    assert Q(7,9)**80 < Q(1,2)**28
    assert 4096 == 2**12 and Q(12,64) == Q(3,16)
    assert Q(7,4096)+Q(3,16)*Q(5,64) < Q(1,40)
    z = Q(1,32)
    assert 24*z*(1+z)/(1-z)**3 < 1
    assert 2**24-1024 >= 8*1024**2


def paths(j, d):
    totals = [Q(0)]*d
    num = 0
    for pattern in range(1 << (d-1)):
        cuts = [0]+[i for i in range(1, d) if pattern & (1 << (i-1))]+[d]
        jumps = [v-u for u, v in zip(cuts, cuts[1:])]
        length = len(jumps)
        weight = prod(Q(2*(j+u), d-u) for u in cuts[:-1])

        def ratio(mask):
            order = [i for i in range(length) if not mask & (1 << i)]
            order += [i for i in reversed(range(length)) if mask & (1 << i)]
            prev, ans = 0, Q(1)
            for i in order:
                ans *= Q(j+prev, j+cuts[i])
                prev += jumps[i]
            return ans

        assert sum(ratio(1 << i) for i in range(length)) <= d
        full = [Q(0)]*d
        reduced = [Q(0)]*d
        count = [0]*d
        for mask in range(1 << length):
            w = ratio(mask)
            singles = [i for i,b in enumerate(jumps) if b==1]
            marked_singles = sum(1<<i for i in singles if mask & (1<<i))
            assert ratio(marked_singles) >= 1
            if marked_singles != mask:
                pmask = mask
                # Reverse construction order of the additional marked jumps
                for i in reversed(range(length)):
                    if jumps[i] != 1 and mask & (1<<i):
                        pmask ^= 1<<i
                        assert ratio(pmask | (1<<i)) <= d*ratio(pmask)
            assert w <= (1+Q(d,j))**d
            r = sum(b for i, b in enumerate(jumps) if mask & (1 << i))
            for h in range(r, d):
                full[h] += (-1)**(h+mask.bit_count())*w
            if not mask & (1 << (length-1)):
                assert w == ratio(mask | (1 << (length-1)))
                for h in range(r, r+jumps[-1]):
                    count[h] += 1
                    reduced[h] += (-1)**(h+mask.bit_count())*w
            num += 1
        assert full == reduced
        for h, z in enumerate(full):
            assert count[h] <= comb(d-1, h)
            if length == d:
                assert z == comb(d-1, h)
            totals[h] += weight*z
    for h, total in enumerate(totals):
        assert total == goodman(j+d-h-1, d-h-1, h+1)
    return num


if __name__ == '__main__':
    constants()
    print(sum(paths(j, d) for j in (1, 5, 100) for d in range(1, 9)),
          'suffix subsets, exact involution and Goodman checks')
