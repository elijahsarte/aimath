"""Exact spectral certificates. Run with --lean to regenerate the Lean table."""
from math import isqrt
from pathlib import Path
import sys

from row_compression import RECORD

Q = 20
SCALE = 10000


def witness(s, t, i):
    """Return a lower bound on the scaled outlier displacement if decisive."""
    total = 23 + 8*s
    variance = 506*(Q-i)**2 + 16*Q*s*(Q+i) + 64*Q**2*t
    b = SCALE*(23*Q+i)
    x = isqrt(22*variance*SCALE**2//23)
    assert 23*x*x <= 22*variance*SCALE**2 < 23*(x+1)**2
    assert x < 22*b
    upper = (b+x)*(22*b-x)**22 * Q*total
    lower = RECORD**2 * (Q*total+529*i) * (Q*SCALE)**23 * 22**22
    return x if upper <= lower else None


def frontier(s):
    for t in range(1, (105-s)//4+2):
        for i in range(Q+1):
            x = witness(s, t, i)
            if x is not None:
                return t, i, x
    raise AssertionError(s)


def verify():
    assert witness(105, 0, 0) is None
    assert witness(106, 0, 0) == witness(46, 15, 0)
    assert all(witness(s, 15, 5) for s in range(15, 46))
    rows = [frontier(s) for s in range(15, 106)]
    assert max(t for t, _, _ in rows) == 15
    assert all(witness(s, 0, i) is None for s in range(15, 106) for i in range(Q+1))
    table = "def table : List (Prod Nat (Prod Nat Nat)) := [\n"
    table += ",\n".join(f"  ({t}, {i}, {x})" for t, i, x in rows) + "]"
    if "--lean" in sys.argv:
        print(table)
        return
    lean = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/SpectralBudget.lean"
    assert table in lean.read_text(encoding="utf-8-sig")
    assert witness(106, 0, 0) == 9178803
    assert sum(t for t, _, _ in rows) == 869
    assert [s for s, (t, _, _) in enumerate(rows, 15) if t == 15] == list(range(33, 49))
    print("869 surviving pairs, t <= 14, with t = 14 only for 33 <= s <= 48")


if __name__ == "__main__":
    verify()
