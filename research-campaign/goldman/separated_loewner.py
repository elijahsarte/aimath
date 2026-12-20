"""OpenAI Codex. Exact algebra for a family of nested Loewner disks."""
from separated_494 import Q, rows, alternate
from itertools import product


def identity(r, x):
    d = 1+r*r-2*r*x
    b = d*(1+r)+r*(1-r*r)
    re = 1+r*r+2*r*(2*x*x-1)-2*r*(1+r)*x
    im2 = (2*r*(2*x-1-r))**2*(1-x*x)
    return b*b-re*re-im2-4*r*(1-x*x)*(1-r)*(r*r+r+2)


def verify():
    # b=(1+r)*(1+r-2*r*x). Each side has degree at most four per variable.
    grid = [Q(j,4) for j in range(5)]
    assert all(identity(r,x) == 0 for r,x in product(grid,repeat=2))
    contours = rows+[alternate]
    assert len(set(t for t,R,L,m in contours)) == len(contours) == 19
    for t,R,L,m in contours:
        assert 0 < t < 1 and t+1/t < R
    print('interpolation grid',len(grid)**2,'improved radii',len(contours))


if __name__ == '__main__':
    assert __debug__
    verify()
