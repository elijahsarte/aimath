"""Zero-penalty Gram candidates at T=159."""
from math import isqrt
from components151 import scan, RECORD
from order159 import Q, integral, profiles


def allowed():
    root = Q(5831, 1000)
    assert root**2 > 34
    for t, v, c in profiles():
        if t:
            continue
        paths = (v-34)//2-3*c
        correction = Q(v+2*paths, 5184)/(1+root/6)/(1+Q(c, 34))**2
        inverse = (v-Q(1156, 23))*8464/((24+4*root)*159*688)
        if integral(17, c)+inverse+correction < Q(5083, 10000):
            yield v, paths


if __name__ == "__main__":
    pairs = set(allowed())
    assert len(pairs) == 172 and max(p for v, p in pairs) == 16
    n, totals = scan(pairs, 17)
    above = [z for _, _, z in totals if z > (RECORD >> 22)**2]
    assert (n, len(totals), len(above)) == (31378, 230909, 1099)
    assert all(isqrt(z)**2 < z for z in above)
    print(n, len(totals), len(above), "above record, no square")
