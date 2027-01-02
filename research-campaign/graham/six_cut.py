"""OpenAI Codex. Exit cuts and the last intermediate in a root path."""
from itertools import product

def check():
    tests=0
    for c,d,h,k in product(range(4),repeat=4):
        if c==d:
            continue
        # w reaches g2 via c and g1 via d. Group 1 reaches g2 via h.
        for m in {c,d,h,k}:
            assert ((m==h and m!=c) or (m==k and m!=d) or
                    (m in (c,d) and (m!=h or m!=k)))
            tests+=1
    prices=0
    # An outside unit costs two. No second outside unit can reach
    # an unused empty exit unless it is itself on the boundary.
    for entries,spares in product(range(4),repeat=2):
        if 2*entries+spares<=3 and entries:
            assert entries==1 and spares<=1
            prices+=1
    return tests,prices

if __name__=='__main__':
    assert __debug__
    print(check())
