"""Exact scalar checks for the reduced Gu construction. No graph expansion."""
from fractions import Fraction as Q
from math import comb

y = 13_675
n = 911_670_129
L, D = 5*n, 10*n
r = n+y-20
small, medium = 36*y//100, 64*y//100-21
rows, cols = 63*y//100, 496*n//1000
large = 1_823_335


def check():
    assert L >= 4 and D >= 2*L
    assert n+2*y+n-40 == 2*r
    assert n+2*small <= r-1 and n+small+medium == r-1
    assert n-21+y == r-1 and (n-10)+(y-10)-1 == r-1
    assert n-10+2*small <= r-1 and n//2+3*y <= r-1
    assert rows <= medium and 3*medium >= y
    assert y % 25 == 0
    assert 2*(cols+2*large+1) <= n-21
    # The column cap is tight and n-1 fails it, so n is minimal for this y.
    prev_cols = 496*(n-1)//1000
    assert 2*(prev_cols+2*large+1) > n-1-21
    assert cols+2*large+1+3*rows+4*y <= r-1
    assert 4*rows*cols > y*n and 2*rows > y
    # Number of vertices < 2^bits (D times the family needs extra bits).
    base = 2+3*n+L*(2*n+n*y)
    bits = 2*n+y+(D+base).bit_length()
    assert 2*bits+2 <= L-1 and (8*r).bit_length() <= L
    # Dense rectangle inequalities, tested at the worst endpoints in K.
    a, b = Q(rows, y), Q(cols, n)
    assert (3*a-1)*n/10 >= 3*y and (3*b-Q(7,5))*n >= 3*y
    assert ((4*a-Q(1,2))*b-1)*7*n/5 >= 3*y
    assert (4*a*(Q(7,5)-(1-b))-b-Q(7,5))*n >= 3*y
    assert 3*rows+y <= 3*y
    # Broad rectangle. Multiblock misses dominate a single block miss
    # because successive ratios decrease.
    for j in range(6):
        assert Q(comb(26,j), comb(40,j)) >= Q(1,2)-Q(7,80)*j
    assert Q(1,2)+6*Q(7,80) >= 1
    h, rate, gamma = 60, Q(14,40), Q(397,100)
    assert rate*y+14+h <= small
    assert 4*(1-Q(y, large-1)) >= gamma
    # large is the least integer satisfying the gamma threshold.
    assert 4*(1-Q(y, large-2)) < gamma
    assert large-y >= 2*y and small+10 <= y
    # K >= 2l. At most .6y rows: take the top 60 percent or more.
    assert Q(3,5)*(2*(gamma-1)-4) >= 1
    assert Q(3,5)*(gamma-1) >= 1
    # More than .6y rows: sample the tail, restore the top h rows.
    gain = rate*(2*(gamma-1)-3)-1
    assert gain == Q(29,1000) and rate*(gamma-1) >= 1+gain
    assert gamma*14/h <= Q(93,100)
    assert gamma-2-1-Q(93,100) >= 0
    assert gain*(Q(3,5)*y-h) > 4*14+3*h
    # The gain test forces y >= 13663.22, so y=13650 is the last
    # smaller multiple of 25 that can satisfy the balance identity.
    assert gain*(Q(3,5)*13650-h) <= 4*14+3*h
    print("y, n, L, D, vertex exponent bound:", y, n, L, D, bits)


if __name__ == "__main__":
    check()
