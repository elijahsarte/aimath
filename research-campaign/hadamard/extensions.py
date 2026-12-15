"""One-vertex attachments of double seven cores, up to the core symmetries."""
from itertools import product, combinations_with_replacement
from seven import VALUES


def cores():
    # Rows of the two pairs can be interchanged independently.
    pairs = list(combinations_with_replacement(VALUES[:-1],2))
    for t in (-1,3):
        for (u,v),(a,b) in combinations_with_replacement(pairs,2):
            yield t, [[23,7,t,t,u],[7,23,t,t,v],[t,t,23,7,a],[t,t,7,23,b],[u,v,a,b,23]]
    # The first row is the center of a wedge.
    for x,y,z in product(VALUES[:-1], repeat=3):
        if y<=z:
            yield 0, [[23,7,7,x],[7,23,3,y],[7,3,23,z],[x,y,z,23]]


def passes_triangle(c):
    def ok(x,y):
        return -5 not in (x,y) or -1 in (x,y)
    if len(c)==3:
        return ok(c[0],c[1]) and ok(c[0],c[2])
    return ok(c[0],c[1]) and ok(c[2],c[3])


def claim(t,c):
    if -5 in c:
        return False
    if t==0:
        return c[1]<=c[0]<=c[2]
    if t==3:
        return c[0]==c[1] and c[2]==c[3]
    return c[0]==c[1]==c[2]==c[3] or c[:2]==(-1,-1)
